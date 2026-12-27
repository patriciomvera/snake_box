import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 9664315408) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124496039062568972) (lf 9371954895824997842998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930637) (lf 747675606690611214) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 4899282953) (lf 810727102260609040) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664260750) (lf 123155906297886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 9372026971011221946454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663541484) (lf 1071939182068629526) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175837705) (lf 107214061289518) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 1144046255204073512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606910172) (lf 9445777891021384646692) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 253979) (lf 16107462768) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 9298077843139431333934) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8781397851398063046664) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 9076689904751377694788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 9372080975723843518480) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556295) (lf 8855392030659290234956) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 130851414065166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 909820592747806859) (lf 89620801191966) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11216124826914660876304) (lf 1080958476085461032) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 135249997512726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 945853788350218387) (lf 109964249645128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 94905178124558540946620442) (lf 8264961094718503436332) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 1130533262130511942) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099197104318) (lf 118758396592166) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122058542669966) (lf 6715326490739862650896) (lf 122058542669966) (lf 122058542669966)) (node (lf 1035945575462789314) (lf 8855446057362144362542) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 8707691939896383438856) (lf 7986815079) (lf 7986815079)) (node (lf 3309873) (lf 140750776959046) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 7527055295275178770462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610181) (lf 1008922871206674510) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438094895) (lf 1062930883168043028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758472325) (lf 10940039198) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 900819985864507432) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374647496) (lf 16845471756) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975031351) (lf 6789149506826970382372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 1135019264605519939) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 8855401020266358947884) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 6124958618387998687240) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 13288128560) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274414894044227608610) (lf 7527046280379342618640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12101460469257547055112) (lf 1080962874132250676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 140746616209416) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 7896125284738862252062) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330671253) (lf 1144052852273938510) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 9445705824631253565460) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911371) (lf 1597480) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 131948912164904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 101166076067876) (lf 1040507) (lf 1040507))) (node (node (lf 466967) (lf 1135023662652096579) (lf 466967) (lf 466967)) (node (lf 2097342) (lf 98967723868206) (lf 2097342) (lf 2097342)) (node (lf 1892515) (lf 8781325793804024987656) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 1108013059601662000) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952352403462) (lf 8264952072126085890064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296242312) (lf 7896125297933001785398) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957033582820) (lf 140746884644876) (lf 131957033582820) (lf 131957033582820)) (lf 3440973)))) (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 26940786647049) (lf 116557896908816) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 9298077857433082495048) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 8560036925811680657422) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79174032212100) (lf 107212048023568) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189365777) (lf 9298239963929923944478) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804653084887) (lf 131956428636256) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913395) (lf 8781478923887937257494) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 783720898397323308) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 138004279394352) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227999) (lf 972868784883105830) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1802388) (lf 1144046259834699888) (lf 1802388) (lf 1802388)) (node (lf 8412634141899923931268) (lf 1080959575597367342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 882780298319101960) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 134153572876356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 1008893184392364062) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423038629232654) (lf 117661435084876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 9002983963562884136974) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731940491) (lf 878297595452440606) (lf 9731940491) (lf 9731940491)) (node (lf 16308936883) (lf 900815587817930792) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 1130504670667014152) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 9076770944255903072278) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 1135017065582231619) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 7896125292435443646508) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 16846258284) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 135251071254566) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6509813777) (lf 86871082516496) (lf 6509813777) (lf 6509813777)) (node (lf 1035945575395639430) (lf 131953073193006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 129756868477016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 95668115193886) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 1080981565829988430) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 107762072190996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603766799) (lf 1135014319085289502) (lf 25840603766799) (lf 25840603766799)) (node (lf 828761849185206420) (lf 918844280247222312) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761931) (lf 16845488142) (lf 761931) (lf 761931)) (node (lf 113039213249465437307715638) (lf 8707610890496253411364) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118208171532423) (lf 116553870327875) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564831) (lf 8855446056262632734764) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 9002650693891923230728) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 15570108464) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 117659824472116) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 140753863966836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 91277957880799342247591950) (lf 9298077834343338311710) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9003002018649834406036) (lf 8855446078252865290324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084186217) (lf 90170020102166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669491) (lf 1008922871206674472) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321741) (lf 1130522264732368932) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 9002902910864219226148) (lf 2056435) (lf 2056435))) (node (node (lf 5973155863) (lf 14362894422) (lf 5973155863) (lf 5973155863)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 90169080578056) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1108016358136594480) (lf 3359007) (lf 3359007))) (node (node (lf 819750800901554310) (lf 8264961079325340647440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 9298077847537477845046) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 675618012652552206) (lf 1925227) (lf 1925227)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 131954818023496) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1071934784022118414) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 109960827576454) (lf 1080971122617221136) (lf 109960827576454) (lf 109960827576454)) (node (lf 62125695688721) (lf 783720896249823272) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415255) (lf 139653010145376) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 108861718052886) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948684) (lf 98961281540148) (lf 9731948684) (lf 9731948684)) (node (lf 516157) (lf 95669054717996) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 1130531062167699512) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711704186097745982) (lf 1107976775717486630) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2080563215) (lf 17046986878) (lf 2080563215) (lf 2080563215)) (node (lf 47834058006599) (lf 8265096203806836424750) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 1062924286098276360) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 9445705851019532632132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 6641602572536254922782) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 123158993305676) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 9445804900524521013262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472331) (lf 89620801503262) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 963865983540641832) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 972852292208517128) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 9003056025554968707094) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295670933) (lf 112163272900684) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 17180917787) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002337) (lf 9002983976757023670310) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 319523) (lf 819734300642836496) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 108860778528776) (lf 6912794663) (lf 6912794663)) (node (lf 3178809) (lf 140751984918616) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303820) (lf 8264952079822667284510) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762974726248130400518164) (lf 1080987063388209230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144046262788374758) (lf 118757188632596) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81604190059559036492267526) (lf 94560953106467) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 1135017065582231592) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 16845553686) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365782) (lf 11006246948) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963857191810515078) (lf 639043) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325175) (lf 131952938975276) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 16509747248) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 7822203192758487072784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 9371954894725486215220) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040680) (lf 90169349013516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 9076843038133824847960) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 10603839518) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 13577380161132323242032) (lf 91269531746326) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1008923970718318632) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 130852890460196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825377289) (lf 1080987068958376032) (lf 3825377289) (lf 3825377289)) (node (lf 1663171) (lf 7822320302841473335342) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 118759604551736) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 109960827043856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 12214452278) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 8781325797102559870990) (lf 15906726091) (lf 15906726091)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 9298239956233342550032) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062962225558880396) (lf 1080976068271784012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 7969885230639977381902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476770955) (lf 1134986279256612880) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 94563234840616) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 9372081028500401651824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 127553416003606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 954863182198366262) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 8855247897879028072492) (lf 516147) (lf 516147)) (node (lf 6375989279) (lf 972885279906660420) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388927) (lf 8707691956389057855526) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 122608365592727) (lf 711647908646338576) (lf 122608365592727) (lf 122608365592727)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1152996279987863560) (lf 15369543845) (lf 15369543845)) (node (lf 3522863) (lf 129755660517446) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 8264916051025648255006) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 9372026965513663807564) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 91269397528596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11611021453) (lf 1008895937332641822) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593222676) (lf 954862082686615592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622493385) (lf 1130534357481406472) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 9076870023447705403414) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5838725143) (lf 1080976068271767619) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 1144008871808450604) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1130534363923857512) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067233) (lf 1044936275599491120) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368227) (lf 1080943082922639376) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 8855355988668131672116) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 129751499767816) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994343) (lf 8855256897381701435422) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510599237781) (lf 16107044942) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788341934) (lf 134150351650836) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96216999387275) (lf 112163272884264) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258023) (lf 13690830888) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 1144050110474928310) (lf 1071946878650023972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 188437) (lf 139646433083459) (lf 188437) (lf 188437)) (node (lf 17248542905) (lf 9372080991117006307372) (lf 17248542905) (lf 17248542905)) (node (lf 1876131) (lf 6124994647185017716744) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 1071975465952673840) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 9297942718657935556624) (lf 30239724216359) (lf 30239724216359)) (node (lf 972888033719779464) (lf 138550545711156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960214593576) (lf 972854491231944716) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408201))) (node (node (node (lf 1122313) (lf 878288798419763216) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 8855401012569777553438) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 8855446079352376918102) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419363561) (lf 10066722838) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140973577) (lf 810743594935025710) (lf 1140973577) (lf 1140973577)) (node (lf 135801968320663) (lf 1135030259721961512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1130512369261789222) (lf 1843421) (lf 1843421)) (node (lf 114852565098911132447113276) (lf 8560262117887677497380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729097) (lf 1135030259721961539) (lf 729097) (lf 729097)) (node (lf 97926681079912863791333380) (lf 7896125293534955274286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 140749837434936) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241189) (lf 112159850332176) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 8855401025763917086774) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 738668407435853838) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 1134986279256702992) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601153036) (lf 131953610063926) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 7305658328797149446158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79791760605864921497911300) (lf 918813493921603600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664227982) (lf 9298167906335885885470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 138552827412566) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663541480) (lf 1098960780235505686) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3288473613) (lf 954858784151855150) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 16912449576) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 138001057775664) (lf 1810637) (lf 1810637)) (node (lf 1139548161054703836) (lf 9003083054849314373668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14832279693) (lf 16107044931) (lf 14832279693) (lf 14832279693)) (node (lf 112713432342661) (lf 954858784151945262) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 9002758780282980319240) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 783713199668396062) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556239) (lf 116561923440716) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 135249460641806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 774706001822973982) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1135001672419213352) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1130493675550572552) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781667380) (lf 140747555733526) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1220629) (lf 1080973874818842696) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1130534361642156102) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 127554489745446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552427150) (lf 7526983229984559317008) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 963880284776317062) (lf 123156980039726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 8781478916191355863048) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 8560262136579375169606) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 783713201815928862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972254741) (lf 1080980466318344270) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834670) (lf 101165002326036) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758734477) (lf 10603749406) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 963870381587218472) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687688) (lf 1130533258238197772) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086116386390102) (lf 91270471270436) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532435) (lf 1135019269370642508) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 117659287601196) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 639585917098639368) (lf 827459) (lf 827459)) (node (lf 1157564759124345056) (lf 972886377069330480) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88255274378863047984037892) (lf 774698305979777040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125765) (lf 12080234548) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 140753327095916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 8265060166213724373022) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 8855401042256591503444) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202601) (lf 8707908119275567382548) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 96217938911367) (lf 138551552344104) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 639016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967398977738) (lf 11006148635) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1007723) (lf 8560118002699601379364) (lf 1007723) (lf 1007723))) (node (node (lf 729111) (lf 1135023667417153620) (lf 729111) (lf 729111)) (node (lf 2097336) (lf 9371756733043346669614) (lf 2097336) (lf 2097336)) (node (lf 1990891) (lf 9002686722688942260232) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 1153049056546455600) (lf 3277079) (lf 3277079))) (node (node (lf 100617059360903) (lf 8855247882485865283600) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 8707836057283482812428) (lf 128108541542600) (lf 128108541542600)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 9298113855443775946768) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 13422411848) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 9529851918) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900799099506311300) (lf 954842291477438480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695688749) (lf 9372026940224896368670) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 9298240000213807661152) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 107762206408726) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 11678277678) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405154423445291048) (lf 7895990184446622285868) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510338127) (lf 138004682096688) (lf 6510338127) (lf 6510338127)) (node (lf 69826975227967) (lf 1044926379994775590) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1802380) (lf 16912769148) (lf 1802380) (lf 1802380)) (node (lf 8412670170696942895236) (lf 11677581358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 9127198728) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 135253084520516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1080950779504033822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339945998) (lf 9298122895628379537484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 9076770939857856561166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743115) (lf 900806791725080606) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 918829986595848232) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 882780298318929928) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 9445705825730765193238) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 1135017070347386952) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 8265060173910305767468) (lf 2056371) (lf 2056371)) (node (lf 8657838169) (lf 16846274670) (lf 8657838169) (lf 8657838169)) (node (lf 70927023743073) (lf 140748629475366) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 794641) (lf 9297870661063897497616) (lf 794641) (lf 794641)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8707745983091911983112) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 130856380121176) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 9297942726354516951070) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 14362001486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 9076680871163843870740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789811215) (lf 1144003926154002462) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319140) (lf 109956397858856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778315) (lf 16845537300) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 9002758795676143108132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 117653516173379) (lf 118209782210711) (lf 118209782210711)) (node (lf 2089151) (lf 123156845821996) (lf 2089151) (lf 2089151)) (node (lf 843843) (lf 9076437670186895654920) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 15838576688) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 9297933711458680799248) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 9371909858729212428340) (lf 119310502125705) (lf 119310502125705)) (node (lf 57731139051561) (lf 9003056017858387312648) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293509) (lf 140753998184566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 954849988058923038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9002984002601856041108) (lf 123159530176596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 8707601875600417259542) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783713206245908618) (lf 107213927071788) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015777091751) (lf 1080980466318344232) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1130531060825522212) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 118758262374436) (lf 2056427) (lf 2056427))) (node (node (lf 172041) (lf 1135024762163740739) (lf 172041) (lf 172041)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1153052355081388080) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981531652258) (lf 8855256889685120040976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980235) (lf 954863182198456374) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 7305586271203111387150) (lf 7449976939) (lf 7449976939)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 123154966773776) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886822541) (lf 138551887888456) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1098956382188994574) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 109960827576452) (lf 10939924496) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055115281) (lf 819749693805658152) (lf 26941055115281) (lf 26941055115281)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 8560181045397803286550) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731948680) (lf 12080144436) (lf 9731948680) (lf 9731948680)) (node (lf 499755) (lf 9371729710346070769708) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 891820483057057819) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1153012772662280230) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 8855392014166615818286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 1071931485487235080) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 8707908145663846449220) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7527046288075924013086) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309199059) (lf 9298167931624653324364) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 82473304375316) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835723) (lf 107212987547678) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 1008901980485435432) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509781) (lf 1130522262853320712) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513849524) (lf 9076843001849941131286) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 954875276826345539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 963864884029276204) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 17180917883) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249067261) (lf 9445705834526858215462) (lf 17249067261) (lf 17249067261))) (node (node (lf 352291) (lf 79170072018960) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 9372080992216517935150) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 129757942218856) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3309943) (lf 1105927) (lf 1105927)) (node (lf 129753983254668) (lf 98966650126366) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311307530437) (lf 15033172046) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 127553281785876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723237347941498886) (lf 107213926793256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508531) (lf 1144024264971190312) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810635) (lf 1130533258909286422) (lf 1810635) (lf 1810635)) (node (lf 1144050111280365750) (lf 972867685371478052) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870386419851410) (lf 1597518) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 81372987424776) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 17180917808) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 8264925050528321617936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 7969732107153134878732) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 9076870059731589120088) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 1144001175227056158) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 9372026969911710318676) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577380161132323209264) (lf 8707610882799672016918) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9346855575561) (lf 1135001672419401772) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 1080981565829988392) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 1130538757407031332) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658419772) (lf 134151425392676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972860937) (lf 15033720928) (lf 5972860937) (lf 5972860937)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663461) (lf 9298059812248247402512) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1144014369366589494) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 9076473702282449567758) (lf 15906726059) (lf 15906726059)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9372026932528314974224) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1135019264605536332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 9076689875064563744782) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624254603) (lf 1135014318145765392) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 139654889193596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415221) (lf 129752439291926) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 98967589650476) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 1098986069003108379) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 9445561719338782097446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 104464276177038) (lf 6346391609265000529936) (lf 104464276177038) (lf 104464276177038)) (node (lf 118210990497927) (lf 117659421818926) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 101164197019656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 130855172161606) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 8855211861385427648542) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 138552156323916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856700463) (lf 8707610881700160389140) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758505101) (lf 1008893184392585246) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740197) (lf 1008905279020367912) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905638600) (lf 1130537656016338952) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2023543) (lf 9445804904922567524374) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 1080976073842098252) (lf 5838921751) (lf 5838921751)) (node (lf 4228309023) (lf 8265096202707324796972) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 1130534364192292972) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304224686305) (lf 1153022668266995760) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1400995) (lf 9664004112) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 112162266251316) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 130851011411976) (lf 16577847527) (lf 16577847527)) (node (lf 3473723) (lf 140753058660456) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771141) (lf 1135039055815114830) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983726) (lf 135249863294996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365063) (lf 116561319460904) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 1135019264605519912) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 90163174998043) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1098968476816900132) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675913) (lf 139651063988302) (lf 1543675913) (lf 1543675913)) (node (lf 1556664) (lf 810743595673223214) (lf 1556664) (lf 1556664)) (node (lf 1925351) (lf 675614714117668872) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 1098997064119550000) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553314) (lf 9371729694952907980816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044945627757707400) (lf 139650057355316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1098955282677366796) (lf 132506789404873) (lf 132506789404873)) (lf 3457353))) (node (node (node (lf 2751602697) (lf 878296495001272336) (lf 2751602697) (lf 2751602697)) (node (lf 855780147877691534) (lf 117658348077086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 123159664394326) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 972859988790083606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175854089) (lf 900827139535339566) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 1144037459110920232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 16845684774) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 8707836070477622345764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 729145) (lf 1144037461594194016) (lf 729145) (lf 729145)) (node (lf 97926681115941660810297348) (lf 8265060175009817395246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 7969741112153366380552) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 8560262128882793775160) (lf 3227941) (lf 3227941))) (node (node (lf 31339370061863) (lf 9298077826646756917264) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613)) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1143993478645661712) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 138550679928886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 91268994875406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110510650499207) (lf 918841536031588368) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 9371954882630858309662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 139652339056726) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663525096) (lf 1107967979624464406) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3288473609) (lf 954870335063883822) (lf 3288473609) (lf 3288473609)) (node (lf 3825655861) (lf 17046683688) (lf 3825655861) (lf 3825655861)) (node (lf 2072797) (lf 138001997414448) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 828753594659766310) (lf 2089087) (lf 2089087))) (node (node (lf 1212556) (lf 16107724912) (lf 1212556) (lf 1212556)) (node (lf 8412670172896167502018) (lf 963865983540903982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 9445480638052814864392) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 918821190502776862) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 9298113888429124780108) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 140747018862606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217707533) (lf 878296495940796446) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 1144008871808172072) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 1130494775062216712) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724904574675183108148) (lf 8560262110191096102934) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704687637) (lf 13422362691) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 7822320301741961707564) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 16846094424) (lf 14967038111) (lf 14967038111)) (node (lf 2105473) (lf 129753513033766) (lf 2105473) (lf 2105473))) (node (node (lf 253969) (lf 711647911196475408) (lf 253969) (lf 253969)) (node (lf 1035937878814244998) (lf 9298167915131978907694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 9445561702846107680776) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 9076843028238220197958) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8264925058224903012382) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327403610133) (lf 14227767374) (lf 64327403610133) (lf 64327403610133)) (node (lf 110620845065368920025317422) (lf 7969822183543728963604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 13087522846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 12214255656) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866671304) (lf 137998239137806) (lf 123159866671304) (lf 123159866671304)) (node (lf 13798732086116386390070) (lf 7969741127546529169444) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782145171) (lf 1144026463994478659) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564855) (lf 9298122878036193493036) (lf 1564855) (lf 1564855)) (node (lf 827427) (lf 78074452492296) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1107994367903711280) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 8264916043329066860560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 1144013269854961716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 9002983960264349253640) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 135255903092846) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 8855355976573503766558) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002018649834406084) (lf 117661971955796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 9076843000750429503508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6420178585566483398790) (lf 139651063988264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107957927) (lf 139646433083432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 11006861348) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 107763145932836) (lf 2072827) (lf 2072827))) (node (node (lf 3825393673) (lf 14362632278) (lf 3825393673) (lf 3825393673)) (node (lf 565315) (lf 819750794927980590) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9076473698983914684424) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1071986461069115440) (lf 3375385) (lf 3375385))) (node (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 8855355989767643299894) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582792) (lf 6051207674188580175886) (lf 131957033582792) (lf 131957033582792)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 9371900831738748370960) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 972855590743572494) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900799099506311300) (lf 1008885487811190800) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189333009) (lf 138549069316126) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 9372026976508780085344) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 8707745990788493377558) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 1135002771931029550) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 16845832248) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634747998) (lf 1062940778772693030) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14765162636) (lf 16912449603) (lf 14765162636) (lf 14765162636)) (node (lf 8412670172895966150788) (lf 1135002771931119662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 972852292208689160) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 140750642741316) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 10603528222) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 9371909871923351961676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 8781695092272004923406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787531) (lf 918821190502998046) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 95662746484776) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 891787497707888648) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 8707908120375079010326) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12147925125) (lf 1144024269602144328) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 8855355984270085161004) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695256) (lf 16846323828) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889525345) (lf 8560262118987189125158) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 158336117096464) (lf 9371657637358869921808) (lf 158336117096464) (lf 158336117096464)) (node (lf 48933166964805) (lf 9372026949020989390894) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 8781532959386884407304) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 134154915053656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3162487) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 9371729702649489375262) (lf 95119165653132) (lf 95119165653132)) (node (lf 102762974726248130400632852) (lf 1135024762163740750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 108861583835156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863553039) (lf 1144001175226966046) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098979476296319124) (lf 954873077803057192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608356753915930) (lf 1130493676490096662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 9445480653445977653284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145159) (lf 131954482479182) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 5534689829625983565832) (lf 942187) (lf 942187)) (node (lf 3449251) (lf 15972810800) (lf 3449251) (lf 3449251))) (node (node (lf 810742502000967812) (lf 9371720687753653223440) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147913) (lf 123157382692916) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 8707908156658962727000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 1008893184392675358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 9298167936022699835476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186161) (lf 9002749780780306956310) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 783713206245908614) (lf 1080971124496269356) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015777091735) (lf 14227767336) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 1130533259848810532) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 466965) (lf 1144031961552699459) (lf 466965) (lf 466965)) (node (lf 1614019) (lf 8855256906177794457646) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 8560027915313891016712) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927))) (node (node (lf 1035923583015338118) (lf 100065222246416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246155) (lf 963870381587415094) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 7969669057857863204878) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 9371954874934276915216) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097464516) (lf 139651399532616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 1152999578522746894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 9664225296) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672361) (lf 900814488306286632) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 8781541974282720559126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731932296) (lf 13087703092) (lf 9731932296) (lf 9731932296)) (node (lf 499739) (lf 7527082324569524437036) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 16845930564) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 101166210285606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014031999119) (lf 17047249022) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821732469624815622) (lf 116559910174766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1098953083654111240) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 118760544075846) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 7822194193255813709854) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 131955086458956) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 954849988058832926) (lf 9731940485) (lf 9731940485)) (node (lf 93089501971846011145191444) (lf 1080959575597105192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441764553) (lf 1130531058946473992) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 9003074039953478221846) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 963882476215304259) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1008900880974069804) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 17181925504) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304358904033) (lf 9445777892120896274470) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 417827) (lf 954842291477217296) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 109963242962996) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 118756383326216) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 130857453863016) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 7527091324072197799966) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1135030259721961550) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317913796782) (lf 129752305074196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044590043142) (lf 109955994943523) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 65425170178103) (lf 954875276826345512) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056413) (lf 1130534358420930582) (lf 2056413) (lf 2056413)) (node (lf 1144050111280234678) (lf 1044925280483147812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870385950048390) (lf 138546787237955) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 138550008840236) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7969660047360073564168) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1044953867785797680) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 8855220860888101011472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 9298239976024551850036) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 9002749775282748817420) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 9445804941206451241048) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 3342721) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 116558836432926) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 138552693194836) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 8781397859094644441110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973581) (lf 1135014320024813612) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 14362001448) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 137999849750566) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658288700) (lf 135250937036836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155861) (lf 15033172035) (lf 5973155861) (lf 5973155861)) (node (lf 46734412161093) (lf 918829986730311726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 747672308155727880) (lf 7852597349) (lf 7852597349)) (node (lf 3244321) (lf 130854232637496) (lf 3244321) (lf 3244321))) (node (node (lf 31338833174565) (lf 7822338300747308433424) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 9445408583757311688718) (lf 16040943819) (lf 16040943819)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 138548129792016) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 118756785979406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476787339) (lf 1143993478645571600) (lf 11476787339) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 963864884028997672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061472918) (lf 2056219) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300533) (lf 130851950936086) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 9297969755648862617644) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 16845946950) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 107763280150566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122056462221454) (lf 6420178585559972954128) (lf 122056462221454) (lf 122056462221454)) (node (lf 127007083520135) (lf 9298122879135705120814) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 7969822176946659196936) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 134153707094086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 94568603549726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981)) (node (lf 69826438324303) (lf 9932505108) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 1080950779504255006) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 1080962874132037672) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905638600) (lf 1130538755527983112) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260759) (lf 9445840933719586553878) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 116559775957036) (lf 8523341879) (lf 8523341879)) (node (lf 140752589652184) (lf 76974940848136) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249050865) (lf 13153894448) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 1143993478645350416) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 134149546344456) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 130857722298476) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 109961766567966) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307415701) (lf 16912449614) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 140747421515796) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 131948911853603) (lf 96216999387271) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 117653516173352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 137999715532836) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 1107975676205858852) (lf 2056315) (lf 2056315))) (node (node (lf 5972877333) (lf 14227767363) (lf 5972877333) (lf 5972877333)) (node (lf 17181425848) (lf 8264952088618760306734) (lf 17181425848) (lf 17181425848)) (node (lf 1990887) (lf 82472499068936) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1108004263508508720) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 7527082309176361648144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262138234951729288) (lf 109963377180726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 108861046964236) (lf 132506789388489) (lf 132506789388489)) (lf 3375437))) (node (node (node (lf 4899086345) (lf 783705504496336912) (lf 4899086345) (lf 4899086345)) (node (lf 1071961176664260774) (lf 9371909846634584522782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 131955757547606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731837160) (lf 1044917583901753366) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473615) (lf 918829986596020270) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925158) (lf 16107044904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 1130531060959739942) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 9002983975657512042532) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5973155849) (lf 1144037459110920259) (lf 5973155849) (lf 5973155849)) (node (lf 97926681115943859833552900) (lf 8855355985369596788782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8560036922513145774088) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 9002983986652628320312) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663433) (lf 1008885487811280912) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601153092) (lf 9371909859828724056118) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 8560027918612425900046) (lf 68726792478797) (lf 68726792478797)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 31339370061861) (lf 8265096187314162008080) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124504285601103884) (lf 112163608428616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792233005) (lf 7969741115451901263886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110510650499205) (lf 79170072240144) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189365801) (lf 131951999451166) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881991) (lf 9372081014206750490710) (lf 122610110881991) (lf 122610110881991)) (node (lf 1990771) (lf 101165136543766) (lf 1990771) (lf 1990771))) (node (node (lf 10035244958226898321416) (lf 1008901984982138926) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825655849) (lf 7527055302971760164908) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 2056240) (lf 1826911) (lf 1826911)) (node (lf 70927023792239) (lf 11140464678) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 14765162636) (lf 1135039060579942512) (lf 14765162636) (lf 14765162636)) (node (lf 7822338331541218279556) (lf 1008901980485697582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 828737101985349640) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 129755526299716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 86866653413406) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339946054) (lf 8855401037858544992332) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 8781623034677966864398) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270329483268) (lf 783715955963707422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 819750793317302312) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 137997836484616) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101521842143284) (lf 9002983967960930648086) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12147925139) (lf 13423370312) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 16846225512) (lf 17114587295) (lf 17114587295)) (node (lf 70927023841393) (lf 130853024677926) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 794655) (lf 8855148803294062952464) (lf 794655) (lf 794655)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 7305793433487435923464) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 127557845188696) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3195253) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 8855220868584682405918) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 1144030862041055310) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 8707691946493453205524) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1135007169977434152) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1130512367651176462) (lf 761939) (lf 761939)) (node (lf 13798700558169410289718) (lf 8560036937906308562980) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615985488007) (lf 1144026468625399884) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564847) (lf 9371909854331165917228) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 8559928836122088685576) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 14496235568) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 8855211853688846254096) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 116560312827956) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 9445705818034183798792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 140753461313646) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 112160789856286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117540287063797563540) (lf 9371909876321398472788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084202545) (lf 9003074038853966594068) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 711647915559436422) (lf 900827139401121836) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957911) (lf 963886874261880872) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 16845668388) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 108862657576996) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 14362001475) (lf 5972877321) (lf 5972877321)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 738665108900970504) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1099008059235991600) (lf 3424537) (lf 3424537))) (node (node (lf 127005338427527) (lf 7527091316375616405520) (lf 127005338427527) (lf 127005338427527)) (node (lf 7181295691) (lf 112162400469046) (lf 7181295691) (lf 7181295691)) (node (lf 131957033566408) (lf 6124994650483552600078) (lf 131957033566408) (lf 131957033566408)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 117657408552976) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1044913185855242254) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109960357789828) (lf 1080943082922860560) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695688745) (lf 139648580960286) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 138553498501216) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 8781532967083465801750) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 1144021519413788718) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416630964) (lf 8855220876281263800364) (lf 12416630964) (lf 12416630964)) (node (lf 6510338079) (lf 1130522266074546232) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186634616894) (lf 1098969576328527910) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1144009971320078382) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1044909887320358920) (lf 16443613413) (lf 16443613413)) (node (lf 3440941) (lf 8707836088069808390212) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 6420241643651337650206) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8855446073854818779212) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 9076842997451894620174) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988683) (lf 918841536971112478) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 954858784151683112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385289) (lf 16845438984) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 8781695096670051434518) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295408773) (lf 112155421147203) (lf 14295408773) (lf 14295408773)) (node (lf 137451705614506) (lf 112161729380396) (lf 137451705614506) (lf 137451705614506)) (node (lf 141302345490649) (lf 16846340214) (lf 141302345490649) (lf 141302345490649)) (node (lf 1729453183866994800) (lf 8781623047872106397734) (lf 1729453183866994800) (lf 1729453183866994800))) (node (node (lf 303139) (lf 774698303698042896) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3506487) (lf 135254426697816) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 7527082316872943042590) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762974708232082422267924) (lf 1144031961552699470) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773452463) (lf 9076689878363098628116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863667727) (lf 1144021518340046878) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098977826827436180) (lf 13422362664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 891795194289283094) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 828752495148138532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819742003734659206) (lf 1335374) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 9371954890327439704108) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 666607514862911496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 16375513136) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 783705505234534416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 81373255860236) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 8781695132953935151192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1080950779504345118) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834291348) (lf 9371954912317672259668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084153393) (lf 747680004737122326) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 1135023662652096552) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 1130534359360454692) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 129753378816036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 729109) (lf 1080987066810892384) (lf 729109) (lf 729109)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981061849222) (lf 9297978747454954586128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053954476615417994) (lf 1008906378532208694) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 8559964868217642598414) (lf 16040960235) (lf 16040960235)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 131951059927056) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 963882476215320652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 108861181181966) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 918828887084204072) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 139654083887216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 118757322850326) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 918834384642531382) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 8523604047) (lf 972885277557686299) (lf 8523604047) (lf 8523604047)) (node (lf 141304358887647) (lf 8560118003799113007142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 1144052856904466556) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821735768159698950) (lf 9371900848231422787630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 1107960283043069960) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 7895981169550786134046) (lf 33538393350157) (lf 33538393350157)) (node (lf 16309215443) (lf 9298239989218691383372) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574799) (lf 90169885884436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743109) (lf 963857187447791646) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 1144009971319816232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509769) (lf 1130533257969762312) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298262528114529304756) (lf 9003083047152732979222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691241495) (lf 1008918473160097859) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 11543363628) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1130538760896692312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249067249) (lf 12348489776) (lf 17249067249) (lf 17249067249))) (node (node (lf 1351843) (lf 1008885487810969616) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 127552476479496) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 134155988795496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 8264961087021922041886) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237829) (lf 1144037459110920270) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144046262788374702) (lf 130851816718356) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87420906365067) (lf 112155286634531) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 1008918473160097832) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1130537656955863062) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 1062939679261065252) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386419851398) (lf 138551552344142) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325151) (lf 139649520484396) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 1062968266563715120) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 9372026952319524274228) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960348811304) (lf 9395634188) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342663) (lf 9445840970003470270552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 711647910458277904) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 139652204838996) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 891795194289455126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175854093) (lf 1144021519279570988) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 15033172008) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 140748495257636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 466953) (lf 15033983072) (lf 466953) (lf 466953)) (node (lf 97926681115943860034904130) (lf 7822338317239982850094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 134152767569976) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 8855355968876922372112) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 8265105215404137693238) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 139647641436176) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 8265096220299510841420) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 127552879132686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624270987) (lf 1144021517400522768) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 1008900880973791272) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1130481580922486792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 134150485868566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 972886377069330459) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 108862791794726) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122058542669974) (lf 6641539514444890226704) (lf 122058542669974) (lf 122058542669974)) (node (lf 127008023044231) (lf 9371909855430677545006) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 8560117987306438590472) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 135253218738246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 9297933719155262193694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734814781461) (lf 9372081008709192351820) (lf 46734814781461) (lf 46734814781461)) (node (lf 61030076637231) (lf 972858889278455828) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11610988677) (lf 1080971123556745246) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 12080021544) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687700) (lf 1130493675819008012) (lf 123159866687700) (lf 123159866687700)) (node (lf 65428660084791) (lf 747687701318516772) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84023517546408279781031942) (lf 13691805772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 6051171642093026263048) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 1044942872669356080) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078370853) (lf 6420241635954756255760) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 1008905279020580916) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 135249057988616) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 134156257230956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 7822338308443889827870) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771093) (lf 17046683726) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 9002983966861419020308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 1335336) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 123151745400872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1153011673150652452) (lf 1024123) (lf 1024123))) (node (node (lf 188425) (lf 14228676692) (lf 188425) (lf 188425)) (node (lf 17181425848) (lf 8855247898978539700270) (lf 17181425848) (lf 17181425848)) (node (lf 1892547) (lf 7969669054559328321544) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 1062977062656868400) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120682653817520134) (lf 810727102998806544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258696) (lf 7822338321638029361206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 118756651761676) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 878297594512916496) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071952929991475342) (lf 8855446048566051340318) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103366625961301253300994070) (lf 9298239994716249522262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 1062931982679670806) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140957193) (lf 95668451000366) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 1135039055815114792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810645) (lf 1130533259983028262) (lf 1810645) (lf 1810645)) (node (lf 1153060609606975708) (lf 9445705833427346587684) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330573028832359645192) (lf 16107044899) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 117111747322053) (lf 112161863598126) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8707610875103090622472) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128487) (lf 1080943082922950672) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249052438445024641036) (lf 123157516910646) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478765) (lf 9002749776382260445198) (lf 68726792478765) (lf 68726792478765)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p28087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e241ca81dd08e2095436b85630d0e19542a785eb1de145660be8ee0a2af0d9c2d68473072945561ab91538a4e067a892d1250f154546006801d0b2a116c1c5514fa0461f428a6c7c10fad452e006801908be45261628132a28f1b5436b85bb080d45164078788a2271f5488985cea287136420a51418b761c5486985630ca544fe2b985d4a27b158c32d448b891612142715113901e20aa003c0731d8601d477385b100da37ec0018001000a001c12d911303ba063c3c587c10fae0e54238847302a644ee17a8ef4a27305e47755137820a3b4289ac25d03b944ce0d885a50a9d44c62b186aea25f0d942c0844106f544b6369864d0add422e5008a170c6e287a24ec36f078e422a24dc49b09ae1272347c0770d1d44ae221837aa253165422d908ca24f0b6c88451258f8220b42e8512387560f0c2ea85771dc94486018802d1ba1447e2d6847b072944764078756a237019c04751198b8201ac1d35117807e042486d51158b12178a884c1b12211444e0d8825b03ba03443c29111909e1d72887c48f074d4436008800d029d442e0068150a213169402f81de87430dbc1d0510787aa0242882c0710749440e27991018a3a14d2810c077204143fe24683a082af00fc04480170189054e0ab801902a543f62d085750d12173c4118857109a1b1287dc1b70092073235cc4f3097214d2359c6b90aaa1aca319c0b1031518be31985530c5d43e64318791908a1e4287bc5a30ba943d610e826aa1e7058c73c50f18d161ac2177c52103410ba617782e9065d3f9e37086371fcd43be08b8150a1db15442a98652a1d7069454350e98b22104c3194fef84d61b847f750e782f605bc72150e58f8220b2871c5a30b4a3c7a870c117026503d607a8dcd0206382a86fc1310599437604b80e8a1b7025c06250d98d161ad236ac6d50aba1b6286bcf4b1e9a197c7a450cd8252433253fc1a5035629fa867c5c303e140be0d590ce90e70d1c817453d86da13cc27a838c8a7714f4267853a8f7f21cc19087c30f7d435616f886d0f5b21543d650d38b761c5436950d186da16541c684ff08c60622867c1a51501433627f8188a1970bd424b50c98a4214d207ac0fd01ea375a219c4330d29431e3e890c590b2211a861c09701cd430638a8650a17f06ec1108028a137015c84d50bd85ae077a85dc34706b542e600d856ea16f0d9c1c950b586ce018c1ca484990722122859c2a5065d42c60dc85bf0add42be08f8485087542b62df806903d942ae229908ca153020c3bcc779214f21643aa50a5904e1e7e427879ea147174c850c1dd213f195c411509d90ae1e6a84dc3670726426604190978f9e215c3a950958032007c0735093843e09ea848c449211f21843fac8550fe942361b683d1211701141c546918ade1ba434884e2a1130f3c2ef50878b661782842c36506f1420e42b87ce838706bc0e140ff81fe04146eb499983222662840c49f09811bce36f83330de51a36374868d09c541fe2bb83b90ba941ee37385230d9a1c7a264c3350c0e1bda203c51f20f5100620084c9080d41f627886011fcd41ee373873920f30d2c39050778e4e3242380c5010e0141d637286ff0e021a2c2c7856e812706dc02185970586074a048c093001a0242839c067012141c60278386a0df17d41f7506d9fc620423b3c8550ecd41ae1aa8722a0d3162c1c2506783720bc40f750658cca167c2eb47b18af2070a3a3c45f097d1d163d887b30e8a1d1c42688290d8e15042ea50638b121782830c2ad065d417e15282fca0bb013c099505b803e054282cc11702a91c8e3738722a0af10c4271484b843e09323a4c749109541562cc80510711414e40787caa0a321643bc504f8d161b5a826c5b7207d412e08c832e8eff013416381328e971d2c3bf5049813e039a823c36f074540fe1b783a48d1f0dbc81f42bf857e165c34786b6a08b1d3c3b74fed9fda1faa821c5ef0ca1410637381f10b7e170c391503f8b8a0e9281ec5c303dd40ee0dc81f0a07304740a75037822e053a81ac4f9031540ce0978129005140c62b186b0a05f087c140502d89f6119a1d4c36f075140ae1b785c5075140a60dc85c503e11f9e43487e6a04f13d420b50258dca1c02811c8590f8d40862e281ee8ff321a43fc474f8e9e1faa3c6c85f0f19407e42e88129003206c400501d8e6e1ccc64a474d8e9a1ff23d7c80110361eba80dc50303151df63e5880f0ef93f6e2818fda9fbb153c7ee87c4a03314140c550178dce1c72004c009000215dc1bc85d5202b1f1c42c8824a027401c808c5ef0c55219e4338670a01f1e9c42a8860a01b16ec328500b843e09f22f3c5510da517962f285510bcd40262ae85630ca1401e2a885530ca119ce339886790ce21a441f48438e9e210a802cfe310b5400e37085170c6e1c32800c0e1022e038c0144fff8182062a7fec1bb037a0cba7fdc21f04a13fe607181a08f4b217c3d24ff786e20dcc2714ff5885e12027f9c603047d3fc61528799843e0cba32cc7770caf215c3c040ed8cae156c32c40eb81d6005c07647518ea21e6240ec745103a153a7f7cfeb0e213fb6422886e9fd721bc3cbc8450f2d3fa608b80289fcf19c437b884110bb217c42e476990d21da27f2c8710ee3206c3b84fe390d2219a7f0c4c908553f7e2a788231fbb215c40e4fdb8186062a7ecc3e90829) (q (ReplayFast.packedGroup 6 0x3a2249c36705b6447c8bb8461a28a1f52208c413071108de208840b09c507c6776823703e245ec0f885710b72178c2498ee120ce39a42308ee50afa3bbc2a68ee70792152a230c3cf0a950de62c08ef28537015c8ab41f18a8a14fc25d81f122f23bac2308379097607c48bc8eeb0b6e0a6c8ac43798a7e12ec0f891791dd615141bc84619d860154230437983e216dc0dc86d922fa07c62a2853f1dce015c0f885b90b663b0c778913922ce020c3ab880f0f1243640ee41f19dce07c489c80570976459c04185431d860de476845439dea015c2a1916701061d643e087d7223e45cc73441f183e23b9a1bcc5450a7e1d5c407878903ba095412e8ef10cea0b520f8d13900ae12ec2b885450a8614fc8b3909b01061d643ab87c1101e1f5c43a87890f6a1e841ca847103e23b0c0ee915f0d163bcc2c08ee506f242220f8c1b90db206e42b88ed10af63bcc2c08ee52112197433a867b22423bc477b82550c8207c439782d10d3a0c2a2bdc68b230a1b5a25dceef0afa3b941b684bb0b6e45fa25dcee71dde15f4772857b1de615c42a1853f2272015c1b69167079e116c8ad8083071641a43ac804b0f821f5c1ca8471097613d40c342379dda457411b464390b2207c2a745ad8c76325a2a6c7cb1dea16b402b83670b0e178432e86750cf63bc477b8ed10e0e084c0fe8ee11d86419c0dc81ef03da39a41688255223e11ec3ea880f1076214c321854d0d911f2e2da8ed1042607f47708ec305e645b23a4c7490f95462642b884ca30f16dc1e291818b16178a8aec4931dc245748bdcec303fa3b428bac463058a1ad28b0c16b1c6d45762dc9067225b057c734454b82ce3baa249c2131da108de776854b046e45e477585b709263bd48be8ee105363b0c0d880550b5e11862308757101e1e240ee837904aa16dc768825d05aa3bc214dcef50b0e339c0dc81ef0bc20bac33a867b053542f60d880550e3b16bc85e4493a2f23bac2db836f0e3a3b0c02a84610eaa21643e3817d1dc2124c8c0471d8b6e06e48be86d99dc218fe17981ee85a70d94019837a846f152c776823705a63b0a1bcc67521b23bc216ac5ef0ca90b4e77382d30b6206c402b83670106426c3aa87590eae21643e0880f103e1f5c3c4839522ee077412a82d51dea1afc2a785e90c7e3bc433a85b30ca90b562d881b103ba09541b3915c85a7459c89c42379dda16e40dc854b0b0e339c11b8ee103de178417982eb0cea19ec77a829b8e3a3bc477b8707160908de8bd8eed0b7206e42a58ee700ae0d9c2c385fb19ca338c8b380830eaa1d643ab88590f82203c3e387d70f421b6416881f104aa3b4489090891dca0dec1bc83f109da44b477a85ad05a60b5484d839507ca144423c84cd1016200c40d88690f7a1f74201829b046308dc1188320a25b09541688ce722ea1b5c369916109120d5439085ef225945d62b1912d8c5a08b414d51218cba0a7a36ccee700ae459c04187590f821f5c3aa88590f8e0d9c8ba91670b7206e42c38ce7230a07c448e8bdd079e3b941bd843d0db23bcc2238e3702ca448473446d98d161b6436b86d3225a12241aa8720a30b0be40b28e68a2b70db48ad515d8b6a457c2b186870a9e18fc77886750ca9448624890588db31a2c37d86ae8a973bb477786d922f23bac8ae8ec300aa45f477084610eaa21643e3854b209a0f14772836500660dec1bc912f0886124c21e83fb1de638dc77a8dd1058a0b6c02390e11cd1436612e8ed089270d9486c44618b6e0dbc673808302ce05cc0158033224239a471b8ee5078a162c1c58389074e10c4230840b0926138a2a5c05503621d543ab8859101e1f1c3c481df0a9616bc77a904d078a3b9486cc03306f644bc22190d91de60b1471b515da2f23bac2db917d1dc2419c8ae5183844e0cba8c0cee522ff0f141d250a7a14e1f1a8bed17922f705f477550d980660dec897843d1de6162486c51798b6e0dbc1e483a48db33bbc7768ee70db244e28adc04f22b545de0d885b103bd45a62dc90668db3015c8b380830eb21f043eb83670db23b0c8b491759dea447c73485b922e7419c8b25171887a11741bd8ee4a2d3015c8b380830eae203c3ac87c1107a1e8436c8ec322d239a48b782f302ca3b828b7c5b922db06e40f751698b7206e417c849103e21b5412a87051da245a477b87151de217ac33085a90c8545a6336829e8db3015c8b380830eae203c3c487590f821f5c1b381b10b621b6477a911f03be39a41689168a2cf00ac019802f22cd45a677a85b103620d9c67387550eb21d5c42c87c1101e207c3eb8789072a077c0ee84710d7e09540a9854f0bd217ac77885b30caa196c33c83570a4e1c7a36cc5b10362015c8b48e6922d61d5c36c880f05a21e240ef516b8106056c015803322cf38dc772845d06da162c8adc3cf07151b662da85b103620d9c3ac875722b61f04407865d1da21f5c43a8789072a457c0ee84710d16097436c8ef31de21c148b351698b6a16c40d8805706ce12448b282f502aa413c36c86d7022e3bcc38286871c6e00bc04187550eb2456c42c87c10cba207c43a854f0bd63bc48b3c6791dee1bbc397516582ee3b828b1c25b03b945861b386d721a611c477885a90729457e1b381b10b62077c1ca82d108e21b5a8aec1671cd1456e2d881b106ce1d543ac875710b21f04407881f0fae) (ReplayFast.packedGroup 6 0x22c08b8029017644b628183eb083544ae0f790a185ca0cba1bcc29f000615c42bb8378a0cb07fc0d8906504ba42823afc1ff0ebd434e0d881dd04aa097477885bb0e2a44f486951119bf6096c0ee878b0f8220b42e8866b1dde16442088110907b16ec41e50a38362097433290a2a13f427c2e947d383fe3b4206ac255053e054c0aa818f0022022407880df1bf6463421287d322220352860c03b20fe40548605123840615ec84f85d4a1ff022400780e8a07b06e417c903c8c67140c319463f837218fa872c5c121fd433e40987f390be1fca860c3650aee44aa3acc7591dc9413e2e182f3209d40ae38286c488771a34271811f0875408603b902a853f0a7c7684eed86ca0dea6b4c5750ba9292e0d881de8e3b012c38e483d8e2a1b4241bc07303720be4867471d86da000c2d190f7227e15c438e8eee853f35a40bc829e8f9706e43e5475f8cde175a322c1b122690a7e14f8eeb1ad21d7c6b480030c8a0ef477283ab1dd6458422e84c08c8b35a432291608ffb13343fe8855100d191614f8eeb1ad219143afc48f22591916775875f1dc20a7c6b48003042e057c7348075022e055416882f105ea3b0c77a81b10b4a01540ef878b0f8220b45678003042e19123e5c2f120411e8604d84e28f0b01c41d447538aee167c33285d2853f0a7c775472f8202020a14fcd691dce015c00183b70b460d9c10b829f1d861d7c770872f08e20e543ea87cf101e215c3c4882b0ea645dc168830f0ec63bcc1628e37005e1c62397cd690e5e45823b1c57521ed1cbe3978e690ebe3b8414f8ec31dce35a402b8003076e168c10b85c9022e1d8c1ed845d009e04cc1628ef30aea43dc41188570f0245dc8b182d11bf601b40aa476380060edc10b8ace8eb31a2c2ca9174853f3b9c6b4805700060edc2d18367042e06e43af8ee10eb211c41ca87d5101e1e843978e6900e60bc40f781e90b7e09540828ef10cca0a7a31fc5c30c7d1d663af8ee11ad21cbc3ac8e688ebf05dc6b4475d8bde43023acc2f100e6055408b91608e5f057c6b44719820a020a37ec6ef1929191600185a12245150e3ac90e50ba512263c5854f0f82208222ac0750a850e9622a84e281a316dc005c36f0749000e0058eed0b6e000c1d5836f01a20e9603583a481a335a400580d100ea44b2068c00b00060eac8268eec8017456c0298ee706ce3bb43e58d6900ce01a40328e691d8637ec0d885b1001616cc2da8ef11dea098c212847b05b64652005ced10f9635a477680031dce1cbc77283ad1dd6441c07883ab0bc6161c77791151de615542f2915b00ca37ec0348ec300ce39a40298ce704b6191477886791dee1bbc00586fd01a20b6c77a40d185a21b5c36984890e32192c0d181371495002e12d80f10b6206c40f087850f0e213c41c875d0ec6064400580d08c8b096c2d881b106ce10943228837107a213c3e087d30f0a1d7c1cb81e1027a0352322c4250bd6198432247cb9dce000c1d88ee5076a3bac3e58eec90672164419519583c211841cb51918b02111c352515b9dce000c1d5915b1dd60ed41d68d6923033b948b5c045011d456e00183ab2302456a2a6c2390afa0fec2a6515b9ad23bb400183b11dca1f2e0f891608f6b1ed414e47b783621f2a3abc041011d07c62c581f08e6b1cd42d7c51f0a71152e0b68ee0827f0584734400b81aa002c1c8813e83e311748ad400790d21edc19040039dda07c400180711bf601ac6b480751cd201dc7618053003a152c76883c90b6e07f407d916b0eae203c3c491630b5e43fc77a400383e23bb4773800700d23b0c03280671cd2014c8b98ed11bf603f4734819104b616c40d883d50bca056471b800303c20b4416d8ef50b6a178c2aa86d322cf0d2c8b2c73706c1000e1b387830f161e1442c87c1109e1f1c3eb875d072a0344238800322e213021bcc379211a3b92003ceed03e245946b491911d863b9c2d891951da201b46fd805303fa03ec8b1878110ae1d4c0419167000e3baa8b1c1b103fa458a8cad12d1ad1464e09d8394a32335a4039912ca2cb45940338e6902c23b828b2d1651ad1463e2c385ef0cea18b28b8c37922e146362d48425216d462e2b18654a1b3010404541f183e235a477690d922bf0dbc2db83cd074944de0dc902088df0104044446b88d61344237469d80c61a7286ccee703e235a477690d922be39a48b48ec323020f541e98eeb1dca44dc0448041227705bc71b51378b62018c1b3808702de38dc08b913b072a1f4442c87c7226e374401c912f1de60b14099914d89fe062a89bc06302123b446fd825b226e45340a7518582de3baa8c0c08f22ff00fc8bec041030945ee2389179898613042798186a2bf457c1ea917382c63baa8afc08f008245760ac8e36a27711c4239913b02a945662c48679210d45360aa91458a4a44e61a481a0a26f16c40d882d105ea078477a878b229a455a890c36d0715436677090d9011e0104887c16d1c6d43661ea909d82f63baa069c0d322221f4a84dc4ff030d42262a986549fbb162443ac5b50bc1214e194827a907700fc04747cb83ba0a7c3dad09d0f011cbe1e9918083e344dc0f8471d88260e32208c36d009610421bcc45d08be0de477246d9858a117c35a46c9857a0cba34ed15708c215ee0d8871c8a9b17ac30545458bd63f722a1c5b706de0f2488744bb84aa))) (q (q (ReplayFast.packedGroup 6 0x17e63748694845706ec115454b8dce1c6a249c6e70e3d115e373872083db06e40f641eb837207aa1f7c37107dd07560db81d483a706dc0e941cf836e073a0e8c1b703a107a60dc81e8870f0db41c3438d86da0e32208c6eb0bf10e9e37286fe87470dbc1d342af837a0aba0e6c1b703990e263728702870b0db41c442f986da0e1214fc073207909d6039916881ab0d4483d403580ee40a2001c36d20a900066738003053e035403380011dce00d402e80631bf63b0c0dc82f907463b4410a827487470a7c06a8067061745fc04442f980023b9c01a80631d8606e402e8dfb053e03540338ce707460be413acee105e207a406f827504de40e419742f987460004773803500c63b0c0dc805d1bf60a7c06a8067221e045c17c82d103d2037c0a742f981aa443c08b829f00023b9c01a83a300c63b0c208847105f2021c1d58067207a3bd400185a30e8a0c2c158817b026612d4775441180023b9c01a805d1bf60a7c1d182f9010e018c76181b901aa019c20882f11dc205b471b811721de035c06f80290abe07b2208c1b902a6037c0f443a3853e03540338089007e3744768810313750be60008ee7006a01746fd829f01aa019c83982d9811e04248be425988621252000c29f01aa00043e58ee108220962000c0031d861f4c001829f07460f1c77283cb1dd60eac76185a50362035403390c120fe38dc412882310b2215c3e3878108ae3b8416c8001007207746e882551da2096c6fd810905f203a222bc29f08230f2c84e43a386de0a7c06a80670746123c775875722750e5e06b802887270ee4860438b89fe04ca16cc0d5022e0a7c02080030aee0d9416c437b822e452206ac393053e0dec77580d500d239a4030838b1dcd0e4e14f837b1dd603540348035071717141e5903e86f7058c73440d59cd23b0c06a917285f30a7c02080030aee0d9400f80971ba200e416cc37b225e10f48a48ef2835b197c2e7413f899a0c8409f880a81ab0a7c02f80350006169406a8ef505b63b440ff91090f161f04416829f2332000c2e88665035a3bc212cc5c500160a7a118c0fd1331077e0ff90a2835b0f2c035815d8b7a40fa06ac3cb06de123488c40a78bde18a201ac0351dd644ec14f80d500063b440ff80a71cd2019c77385a3006a3bac1d990651de2010408b916310ae208c3af85d50bae44fc83f87631dee15c432e8eef1dca3bcc37d85ef06da118c315871d05f1029e0018ee7006a3bac1d980d502ba05a41c984931c6e3b842ba85771dea1d647794035853e000c77381ad075e3b94022836d0756466406a85a319ce3b440ff81df1c6e466c01a85d10cde19ac77b8eef0b2242ac1c5838908ae1024271848b0a5e130a01aced103be38dc0d683ab053e000c77383af1dca01148cd80670116168c06a9199082204246e88035018e03c40ff91291de60db40d8836719ca338c412882310b2215c40f875b0f021f3c426917703ba095412c825d1de2152c1cb917909223bd434482d922661b0c2f483e70e0a145c215865b0fd6154442283890f760fc411880a68a970eac8bd441180063b440ff81b1222107be2c8841083bf03540018ed103fe0a7c77381ad075e3b94022836d075646640d885a30b9211741c583870ab215442a985911dde44d43358e690ba2208c42b8781224e077477a825504ba434c77886850ca906b6768829f0a9639a40018ee70b460d9c8cc80d503fe43dc41188570f9e0e5423881b10f02077412d8dfb03de38dc0339163003e095407480f103be0b440a9818f104e213c3ba91970a5206b22a5c1ef22b90e4e0d885a306ce43dc41188570f021f3c8c981de86f30d347f841ef9da2466406a81b100063b9c2d18367053e07fc87b882310ae1e043e7917703ba0e54168825b08e204ec6fd8e6900ca416206ac0031dce0a7c761806901aa0eac1d79180827f206c3de40d59d8607bc71b813f01aa0a7c0348757000617241eb836d008202248b991611cd1035606a87d5101e20ac14f80031dce168c67383790b9e09dc77886651da109de03481b9215a16fc1388277225504fe770813f21390be685f824c827f3b847688e3706f20a7c03480031dce168c1b3821521ee208c42b87cf072a11c417c813f1de90be60018ee70b460d9c1bc821521ee208c42b87cf07260e54238882910721ecc426882510b2211c3e3881f053e01040348ce7223e39a408b90ef02aa0d3c16882f705f23bdc337830b056204cc22f91711de6001434490fd0a9e1c1438385e91de20cbc2df82710cb50be614f8069022e05541688003042a0de4020830b056204cc21e845d08be45c47728ef3000a0ddc344854f0d8a1a842f4863d0bfa1c147788eef0b7e19dc328413f827e045c17c41ef9d86000c77385a30a9603543ea880f1056461476180032332173c768829f00d206e400186651de216fc0f782f12337056473440d5853e465477a80690372000c77385a306ce0e5488f84711cd20bc40f781e90b7e03547785199853e000c2ba85771de644a4772519780063b9c2d18367053e43dc412882310b2215c3e387cf072a11c425f84c3087a0f44772803b06f5434e001910905a2434a8cac0690c7d45d63e0878aa2c706c41b387810f9e077c1ca82d108e205528b0c1b905e2045c82c903703d200a429280d722b70d4c0d042f985f2055289ac04100ce) (ReplayFast.packedGroup 6 0x2dcc5ee8c0b181a2ed419a821d0c821efa915c1a7181d27ce2fd86030c0a40944f980bb181148a62c981ce84cb076413251ab89e646aa265c403099614b2913c1cf0b2e164c1c452258176406a911c0a3043a0a2c11f52218c0e13c437c521f89e213223c7c23f056e1e9c3c7521d87ca100a90dc51d0a71486631b851710cd485e29c853b0a3a117c26052158fea1132307c6190c1e15ba8f7c51723dd484e199869f0de947368e68a5ca4232004240520f89ea14d2904c0b72411483628c834323dd482e31c8710a41302ac01452078b224482902c63710cd480e26e841aa40302f408a51ff87ca0ff2398c51f0e6214da8fec2a323f70ccc80786f4a3e313dc8f851f98b2a0e128fbc5bf03d547d6325835504fa01bc14051f383ee3c2a8f8c73b23a947be31b8710a3db14640678192a3d709348f4c59303a5479e1a5873306c147962188496a3c702e480c51e187ca10aa8efc06f0051477631c8866a3b7019407751d58c3a4092432c8650faa14b28e6c1a723aa47328ecc0652159475e30f80bd04a1475660791d389f2468a8e8c2c50d65473e03a903690cf219c38851cd834a27c28e5ccbb02be335a822d04508551efe37086c105461efa8d8c353236147267f68426a38f145c1f291c0a38b190438851c38d8231f2807d00f056d47063888fed085546fe0988188a37b1f3c43847bf8f7e1c4a8ddc34706c146e61a38280a36f13e40c451b58d821c3a8d9c4d708c946ae28e91aaa363037c17751af8e7246b61a58360a35712cc29b47ef8b7207aa3a8c7510fdd20064008870a3531f3c43251a787de138a8d2c8630f82100a8d1c0b903154686126919f844618a28cec58f0d62158c314519b868a4666186835aa32f01340e65193819e2ad28c6c075208d462e2c691858086074281ec117008e40f27f4c06d1fd146062d881dc827f10bc09f42af82320aba8bec07102b921a62238868a2f710ac3a7878a88b301bc22c51798b4a17528bbc55d2315150e2cc8542a2e7123c1d451718f120eac88e8082a257013489551698b320144839506780e6419a8b1c04d0b2e0b1c0e9516180960e1a42fc3c310bd457e2bc8036a2bb1664028838ca293026c380513f84560cba2fbc5f7045544ee2b185530d6944d608b82c10265150e0289120890f150c0414483890e120c27144638b32118c163838d017a0752899c45d0d8919162d58644a2571634894c2c103a5448e03a904ca23f16148425119875641ea888c58b079e178a887c5b90bc544262e281eca20b421480a85d2a20704240454037806e08cc0e150d38fea1eca860c59703a5429614e90a50a7d12662678498a15f154481f50ad8086023a855c0bd0831428e032808ea0f3010c0349078a13b16340e8507fa0a220942e9507d89ae14d283dc58503861df477650798b721634839d16d03da074c1bc81d0a0e316640e9506f86b641a61928250a0cb16640e8505580860732820c06b22bd40f622f813299c7169410281dc883f1eac16f44198832134c20f48198e2a206225dc65709761c7c00f8ce2897716c4031865709760772814c61f0cfd0e5e08b839721dd116613c8804874b11641d24fff865e092612485f31dcd1d661a2835c81a701743ac825f01a53fe608b905c9fe7170c0f64ff18952283a77bc2270add3bd641285ce9de700fc0444ef188c60e32777c55b0c513bae2fb8ee7813208aa772c34906c13b8e0fd869c903716ec40d4ee188ca04ca768d007210d3b3e2d985870cea1782763c5870bc13b0e27a85329d830d441974e6980ce43ba71bc2e702a937ee2de83a89ba313cc2334ce786ae149c0d04ce589ea1052671c2d102a9266601f811090d31604776485f88ba448242cc25b03b9215e2c5838490ab01a404748518b6a178a427c349033521361538120908f2e1409e8b64900f201c7718ec103fe3b3a2ecc4f5082e175e26c85348a7f176429f85d6908b14840ce483d80d6411a417c82f0aee00ec41290231dd920e602d825b0b4a0772417c5770ba520b62de83a288c3118438f48298b220e12410c6790bc9207e0548028903740243684819a01220f2407c25b0f6d20363a0836290170d3c177480989f2061a403c8071daa07ec76348078406085475f48058b7e07b221dcff70875200e36f907c83bf16940ef47ed8b4a41923f5c5a522451f960dc90408fc70cd47f9454d8cc215323efc367223d1ec60d787b089931b7c26447db8a063ffa37cc6df0df107060d781c0838b06bc0e2437786ca0dda1bec36506f9064e0c0819283c306c40f0439586ce0e520eec1b103b9076e0d881da8f870d4c7fc47138dc21c4a387c6e10e1d1c36370870c8deb1b7c37a46f78dbe1bda388c6e10e211dce3e187728eeb206c3ba47d5903620623e9c81b0fd91f3e40d87e48f8f203c3ea47c1908a1f8a3dec8450fb51d8642287608f4f21543d3475f90be1d7a190c85f06411eee42f87de8f0321a43c047a990d21ea23dcc83910a117b641785ec8a9f20842a744cd901a13323d9c80709991e2e40484cc8f03200c2664775901613323afc80509990c863dc83208eb716f41d0475980ba46323a2c4f921911c8625991028e3f018c8bb429b876a0a6a38ec36f22091c6e0dc90ac88671ba4219470386e642ba380c37120dd1bfe37287008d8b0db483846c38dce41e234ac36d20d1)) (q (ReplayFast.packedGroup 6 0x4c7609680bf03094c6e42d8fe3236932a66818ca9042a32d2681cca71a060864684531980ce053a98bd0870bc216d4391531586520932989c5b50da54c4603290dc9beb04e46fa530f8b6a1b5c986c5550bc14c2e3208c50a61318ec62b50ff80ca43fa983c06702a94c160088154a607079413e4ff380d23fca980c06922d94bfe1d585d4a5fb3f9438852cf86aa4b3a97dc51324154be6160824c9feb129c7fa52f7826e0b7a97acc0f095e31aa94fc4ff253d4bce09d86c105c14bc63668722a59f193c32692ce8dff186c37f51c58a2e4712977c1bd25a14bb63758223065d4b2e06192caa5d7012486d52d7854e1e6294dc0e325ad46a690f91a92535090e0968242a5d31a243a452e78342025c95952e598f6129c63552e3813a4aca970c6af05994b7e093812d00514aa627d92a8a53713c4303929aa5bb0b1c0cf52db8bde093a844c55121114b661948ef6a5af03840144bf797ee04e452b52d5855217e23a4c74910d125c602681d092df25bc4b8856ea5a7180c59552d1854e00a2967c7991ffa0aa42b752cd89f60dfc94a8464a50f01a494352cb8a060632964c5030fb606243e18633258f049c01452c584fa4afc14052bd83124af40c54ef79ffa3bdc19752c380924272960c06f0c7d4afe037916ca57b011c06252bb8316062402390daa5730aa419752b786da0dbc1eb52b5865e3ff4111856ea567067c0d0806d01d14ac604483daa55f012c1c652ad803e05520e0d05103814aae03481e8a5530dfc20a52a7813a08aa952c24f25470aec19752a18a4e0d5c391529f8262063294ec64f0add4a3627f928ca537029490e52998186094294bc34f065d2c9e16682cb025a2c9a94ac4dd082948be300922ea4bf1a6432146478c8e19242b752178682485a902c72b24090a6e1da829aa4170d0490541ad8b3e06b2920c57524bd1136199844ca0f7145c9204463808e118a71bc03d20f5216608e8e368dc7016c42c45ed8dc617b2944c51b251146d619e91b4a23f00f488f52738b7649ca8c0c0632301493e2cb924ea42713bc9094869807621a2910c335244146fe27f91be8e6313dc398485f809e217a41cc1ff107143961b790e48fbf01843ef529386920bba778c5951de141960289064a52314141d352058a1a4812947c18b24920312946c1890316025c819528b825e0632944c3430e1d46d628991b4a50f019413f52858e7a0d828efc5210e8214e26f6c1a113e11e2e13e8281012e477a18cc61f04a10c5e2398dec85c7102420784e285c30b8c18c82e0862b0c5c18a878aa4871444217924308fd338e02a8ce29de3013c77841ad8ae606b2700c03d0b0a3bb26a3c06720b135066a08d47042e08147004d479c1e07f47044d419a82350c0ff8d469a7f35040f98d3e9bf337e470081f71a854a0e09c813b14b54a06006903ea13f427c0ee527f80da03ba56ec47315b91df62c2877ca4fb02f4314477d807a1df293dc587213149e601e8585038542e600e90b88efb42143be81c2a4ef03ec0415275824a0712939c5ef0e2a19dc329501fa03e1bda933c04924e546462c3926698ef31dc622863718e10436023810c8e931d248c852738b26092c0e8484784c610944238a42a4e3111c5c1526f8cb2070a854c585007a42a40e1526d80e60bc40f4526b801a03ba884c0772211077e2d281dea4af499492b829c8f6b09743da8644a4d3199449152678cf61782226c1250899457e126862ea13316e42f05031a06218aa0eac04d03a90a6e02b90990535077e928915e81a7018c0ef4095812a03dc21280d28ebb19dc2dd875ca4cb082c8af526380ae0e52930c5ef2161497e2d085d4a4bb071c126525b893e11ec4b452598ab618c2829c3ab0a7d121e02b866b0ae6085c1db85a3090d20d641a90532109495e828879ca4ab16e40f6525383e6000283fc20b20fe1ec2928d051104a1742927c2c3039d493630686170add492e27f80970315492680c80470d6d0b1e0a181490051075616381d4a48f0db41b884148d5713a490e46a98d521aac2b75241843a0334920414b869e14940a5819ea48b15742a886b4a48710a43ffc74f0ffd490614483410c823fba91fc34f028e066a121c0c1031908f612183130479423e7c28db707623e5a226c4ef0d3e1be4847844ca47b117420b523b8be20fba226c42f094e11328d2c4f1234a4882606c343181948e628290248d6f14140c442838ac61ada0eac59703a909fe141832504fd13262748865099110fe0c0851907ca1e0421f8404a46f186c20a44578c960d5422b523581764062919c0bb030d302627b8c08a463170c0f55215814606128e6c72506c5305639f83609823146c1a186c11821302e03781e8980f485443047118686146c3884bdd8a3e14da5b9c34b0e660d7a593c59303a127ce067875184d61d4421549f194ba47345b981a5034e303c4f88b2709f240d491291af031227cc6038c1517ba304c19a84f10e4e1bdc42d8fe3241a302a604c73f204927ce27c86030c0a27cc39f8c08a45f13c437b522d83c60c3a117c22f056948ae1788073206d485e14591dc8d271a4c1574c11827a1c4c606cfe503252dce8e68a5d245613e40c48b7317bb1cfc90b83a696e72dcc6084bb58e7216ba5b9c4f903121d048dd83610a761cd429c8337068a141c28e84c10262305459381811826) (ReplayFast.packedGroup 6 0x1ff29fbc32706b54c4e37486e72625217e2cc885ea7eb123c8c653f39a3a0ebc68a53f18aea34b29f7ccfb00c634729f6c5bd0cb54fae2a886d0a7d31bac37481b706da16642b746598b6207cc371865924f10236034808c838708d40e1509f80b607fc12d909e9ba708d46e953e7a7ce286430389f6a7cf181430189faa1ef15dc1d790f6a7cb11042c086a4a13f169484f410d8082043299dc6410ee24cea9bbc32926ed40061a9819f20020682967c6e7259d4f8e2908349033d4d961619364a7c3019c3ab53df80aa07f404150b58b6242d241ac3fb007220d42a653dd80d207b2551c60515454b761a492dca7b71cfc1d350d5854643529ecc843102d4f5e39e86fea7ab16dc1d040d58e660352603d2130d3e301a9ddc06f24a947161a18192827b0cec09e4f5986824712797c031000110fe276843e897701b425d478ba6921e2a3dfc33d0f7d0e5e03683969b1b082c0f98f229ad735ac6c64e2786de06e49dd4e0d89522d0a703cf2f1c0e389c12e8e0c9e5f3cbc7ac8f088deb0cd437a53d3842a084c1038d6ca7a3362c0fb8f06a79f116c16653cd9b7e03e471140f781e603ec07b8d3ca79717142b752af88264aba14fc29f0929104610881f71e4508a61148410874715441d153c9803e004406253c783e608246bc53bf836e4efa681c505071132a66548d02a78b02741974d11877a3e0a654cca90426085c68853c386e615a42af86d3092935de96f8188843335dc10c47b784ba1eda9e0c3730ad2157c369849ea77f06ec12753bd8b2618c29ddc5c524994ee62829019012e4a3a9dbcd8b04023c1a898c58f226218c2165c5890b1a0b2a3dbc5ab0f6d4ed62c591208d531aa41c4532785ae2b126c6ced31e1207dc6c64d77a64e4ed40ff82151aed4ed69938d7d03f6367a6bdd2ef059a0b2c0db92de9ad74ed46bd81f31ad54ed610481fd1d894ece2818414906f20dc24a53af8582000c9d753b18b26461292cc55124b14ebe161846ca75b3e547d383b71b694eae2c882f8a55f1644957532186460b3a785c2a7059d3b0637382a51d8135d619482ce84334c847828f0b043235d2990d3211b1e080c6c35321840a080479c52d180da01bc99052b99ffa4b4419752a780d6044a797c25f04b63cba7acc2631eb115762ae85510d5d37662568a749193376411d8ed2915f158c95392b8914b22bc452921f11914cf627584e909ce3092970d33d25c14ea625484ad18c94ab600b92aca34b181c19a91a4a74f13fc8d1413d8a2a04f40c94267850e099a8f4c251009a47a2133c21d04cd48a6832922921f610629d2d20b200a48ba9d1d0050ded2fde87d9197030929de53b8bf6a737165c3585339a71a4e6c2b740e581ca4ce26e7cd3d1bbe05cc6e740ff81fe34f40818d8aa743003c00680e6a73f4da4983539d80860222072c01f003203929cdd0b9004603929c7c517019a4e3a9ccc34506c13fae3c687e284d33fac13453979dca40ba96ec52525b94a2e27f80bf25154e560fc8db68e270cf4389539384c63c4a807c04d04991be680786f88d2317043485391843a0cc419052f785460c1497b538f8c82478237cc3330df144f62ae913ca5a7003c00f8132a0231adc9248132991740442f79382985f30bc6198b4d0c0a322a617cc2f0c024b4a617cc2f16914e36010801b01c94e2e00f801901d10b7e18282de8de721843795389869a402a94ed29d17fd47ee34f84ef024a47ea9c3c74323751c4e2898712a70b0ccc917537f8d36190a985d30b26fe2e9a985d30b17422e1e31b8b86a61718e498553838aa2194a86ac13b21a94bc61a892f0a70316dc2b7537fa6123232215c63b08554df634592450da54dee1a492848bef09cc2fb50d5867a1b0486a91b4a063163c81853798b2609b29bbc2f704f54dd602493738b1a074a9b8c2111e7109b602181d284d309b418d8268a6df16242f0855d0d614afe2dc92bea6db0cf48f7507180a241c29b5c34706b94da6008801901114d9e128824f26cb0124860536386e60db423242c98092011c164435f9daa0d7a9b0cbff19224a763608c7a8d4f0d1c94246a38d4e1504351464d8c9a4a72982d357260a03129afc5ef0b7e19429aecb2707114d6e166804d05954d66140827d00de430a9abc017001a031227ec6ad09fa0e229aac3530616038c033819aa6a70eac88f4c2f8c0e30ba9a8c39907bd29de09d813714ed4d3e2b1855b0dad4d362c7862aa69701cc13f5349837606e413e47238a461c8a389c6c10e25460e3759182a68f161c2f093458ab618aa9a1c147028200a29a0d34100e609ea95cc6e925714d06140827b20af16fc8b644fb89f6415a76aced5252117de04e85f681e7362c70580f31bad090e2818242a58f140c3ed8633258e062299fc5130d8246d4253842f0276484299ec2c90b2e0b3294bc2a5252d4cee4388712a67301b40a7533780ca0222135c3410c7209aa99ac20f1e1547ce26f84d508cd3b5616286b69d7f141435b82c50711359e6b38ed523e6363a6b3cd67040a084475f51c18a2e4702999c06500d209ea998cd991e2607dc76f532f8576091a6b3cd6703f235d2996c55f0aca1942995c34906bd4ca61838bfe9b2701ec6c9530d8b6a4c3436953278426085c0fe8f16a64b419c95f819aa6470ebc6d85321854a0bea123c247065d4c7e0cf806d0341)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe48f9939b1a1a084c0fd8caf19f60f54887409580a62da42c6823110a234ac68392671982025466486eb0dca18a433d838f0dd2136c26f81b7054216e42b786bd258209d4697925b19a11af6193835c854334b45b4858d0462214469586eb0dca18a433d8d351a0e17ec68a817100a60cb419384d50dce137c67d827d04ba07ec686912b199611b42238b9716e2241438382a08463163468a817116d2014c375832d0dd20c9c26a84df036e34a43778d2b0b5217ac46a856f0b6a16e46978cfb0d7a3304683827d04ba07f40fd8caf1a1a08c4049912b199234b4665846d084a49c235ec1b10afa0d9c37383fb104e1f14841881d216a1af461e48d5802a42743778d1502e20cb426a84df04a22354686912b26ca332c2368d2d088e257a46acd07003a0cb4193821303f632bc67d823105024952377cd290b1a1bac19686e9064e06dc2d9856f002a427446a867904a234d41ae8d1509aa1b9426f912b26ca332c2368d2d088e1bbc4b148d58dd616cc373865090a31bac37286750c5120be375832d064e1b9c32880ed0b7e09ea118c06504611d8e0848ef28e5f0ac4974423182124e720b8cd150ec61634397857d046200ec0918b6900a606dc41793f9087a47cc776939b0f8a34348418171195e010c1ea911b10a25012417c1230dd61ba426a86e509be11b46968acf088e2b6457788db0c0215bc2ed8aea8ec71cbc118812316d2014c26a86e509be1d8c2cb846d1a4e168c696844715de2b54300882e8ec7349c2d1872f0462014c37486e51a0e19ac3b1472f84622da402986eb0dd21b940db8d290b2618a432e872f1a4e168c3b1c82f087a111c3578d2c8e5f1bac37482d395922b3a150c6eb0dd21b940db858d0ade16d42ed86291f8108c666591630e5e013419582311a4e44ac86f93728463332c3978b691a0e10f41508d290b46458c6968581009a014c26a866b0ba6209481182d3195e4fdc11882c12346465a150d1631a5a014c1508caf202a1d8a397cccb16d2014c67b8caf00ae00cc46a8cc1159a349c87b882b223a1cbc6834acda2562b3465e8d28959b163437586e51a6e18a246ad1631a5a16045b4805324ce34a468388d522564fda564c5db1a1d23561c783670dca349c1ed85a30cd62b3446a8ad11592174c34c85fd1fbd33de665804d27ee0b0467b423189b60c9c044806500ce33240d0823119a1209e01c93fa8543458c69685810dd60c9c3728593276218a45b28d07045a197469b8d27054234ac33b835c8543168c02985d3104e1e7c0698cfb00d24e7407882a09a6f0c9c33d835c9a1f23842b74cf789aa465c09991a326d118f631e863711ba497c5754cc588421e0265ec3fb15b132ee37486e70b860bcc3694cb9a6d204ca3efd1130fbd32ce03187ea96cb013489447678ece05fa4bfc82512fe190a02dc25d1551014e1d5805b16ca000c0298ca1995e0ec468a405380a634725b2c05b00a60eac5b4854316ca11746578c9f82d6332a5b4c4e109aa105c933841496cb347465783b51a490c6627084d50632419420b4319865a0c62423ccaf076e347202dc05b20e2010c9b980530b974fcc693405b80a634745b28c9f01e2014c5b493f3050a019c0348065003a0eac37586e909b6135426f81b71a4e462c2c6822d0ade016c423865d19424ebc2e54ca18aa2214484045cba7e6172a64fc3ab01212da65b28053075641942cc93e900060244423c22d065a0194034806701e2475c68e805b864e0cb413d86e701da0eac02d8cd109b60c9c196827b0dce03b40d1832b09be2da46848cc519ea342c2da8301093e211a5b4ccfb09b60c9c0d18cc90dce03b4695825b09b6137c2128a4302722e146938851093d016e6838cc919f6016c6954b6580860eac04745cb9a4e341c6868cfb27de16cc0fd87b51a550a1668a8d25075a34720f0c32d039a074c2c9825080a70eac0299381195d014ea05805307560efc0f08285042e08142e5868f19ed172e0db8599279633d2142c1b71a2a16649f493cb0b7a33ec69593e90b3a0a142e884898cca341a142c0551046195c142445b8bd6197c3054285871e4ffa0f0c05306de0eac37584e109b613540db85710b964f2c3488cfb1a2a0c9c19590710a864fc4161845b05fa343c9938d3680a70dbc375832d09c21ba426d832709aa1b9c19581b706ca502c2bb83bd19664f2c348856f0b3a16f465d805300ea01c4035839f19420c041428c9f194a32f465c82db04c606c45b48b6516de078431e86bd091132eea0583bd075642b4657405b8cca07fc02d87b49967502c1dc83bd0756165c2c985510aee0d9438e90af00a601d403b806b194232946598cb71976327c2d293fd197217ac131854f280e32f22a7c1b10d120b6c2a7917503c1503612f8b0ea81745cc693538180d642b28b9c1b70b1a4e02770c4d509be045c8b98ee0a7971bac374836f2795501666887df1a5d405680a9404a26b013489a54078dd21b9ca035409875e21a2a03c5c1091b123436854058aee0ef416954038cca1742a00c05527ff341c41c86451a5634748be8cc8a7db1bac37393eca7371ba437282c327354ff6375832d064e1b9c2de917d04f6196a606c51b18194e0637586e906de4e029fcc6e90dca1aba892c5990dd21b949fc50bda24a42f29e7d3cf0a854fee1fd9084a7f3116c35747fd89da) (ReplayFast.packedGroup 6 0x10f48ae8d07027e349c10a81ad0b8a42c42e18d1d1a5640a469784950cca02520d6c1ad093a05f465741ad99f6085468e93ef0d3a1fb469785bb1a5504fe0028d0702e234340048d2527d2014c8b985b50b7234746978ee319f5034e0b88d0d0012349400293e909b60c9c19584df01a6349c8b985b50b72125417e816902ea33440be8ccb1a8e32ba069c1711a1a002469280d322c605d466540d382e2343400293e90b3a014c69680d30d7a35a2069c053000a4fa483882b1001234946968575027e34ac41290c50d4a1a2469785c10b86347467d80d31a0d05c60048d25000a41c415893e90b32419402984d509be0b0c5b28d2d08d2332c8ae844502e2349c2ba813f205206b4683413f8b7a16fc2dd8d1d27de04fc69741ad98e22bb433281ff1a5616fc67d4171801234940029071058634b42cc8b651996111426a84df08d2150c9f486e70b66176c63b8d2a805f19a437e4009801200bc693400980120014838832b079e07c49e7402f82e234b42ba802e82e34494002402f8b920024686800527d21674838859920ca014c37286e706561a5c166885f08ba34748ae908d06ce32bc6548d0700ae17544128823210642dc0178d2b0b7e16ec67d8cb31a5d00be2e486350cca40a457f863d1601002600293e90b3a41c42cc836d00a61bac37482c3001242c40b88d2d1a5615d401784890b9d00be0029071058634b40b893e90012170c69785750d12171468e859916ca332c1588053104a20ac862911d0d4a10f48468caf1a0e085c01780570e3105c600293e9001216e46934009800a4fa48328053065a136c19381711a4e16cc1e7827d0006179418c91d7001105c60b880051a5e41c41618d2d0d1233ec2cc8b651996341c9f4859d0562014c2ba81ff22f22094411882b218a195c841911d0d4a20e4893843d199233442a1908d078632bc68e93ef005e498c041847101e212ea0b8c00520e20b0c00293e90b7616d42e080531a0e34746968cfb1a4e34ac2ba80d2827f1a248ab90c70d4902ce3608b04801302cc004409588e62bca02cc7410985002695989f0800b025402986eb065a138437484db064e135437286e7036e2da468e8d1506de45cc69381e1000a34a42c986290c1e4f2c3488d070b3a16f467d827d1a5e34ac0ff825d0ea62adc55488230732195c55886c103b500160f0822d1a2a025468e91731a4e15dc1b2836f00a61bac27084db09aa06dc2fd82031a5a016468680051a5617ac32f859f035a209441188330c12341c33f821511ba2074344869b1a5e2af40e48690800b025468e91731a4e15140f081b70dd21bac04a8d1d06de16f42b781cb039245cc69380591a1a1af4101822d00a614fc41288231a0e00142d28cfb2212116412a8cc901fa4292002cd2d1a2a408c4348ccb1a4e15dc1b284d50dca137c00482311a4a11948978441000a0ddc5778ab90bfa4dfa004cd0d1a4e34b468a857706ca1b946978689027e44dc67d81b10fd60b5c40e80090bfa2b1a09fc32706560bf417f80771dc1016604a8d1d22e6349c1018d2d03c208b468a8577193a014c36e817119f644dc03b87cb05a20bcc6688d2f0d12168409f8d2b08b2341c664866b00b2173c411882b23124474363847108ee20b469283cb195e00cc10b9276827f1684344857706ca17ac32f81ad21fa2094411870b0e1220cc81186432312116c30481b3000a06d436383f307ee1bc409f8eec82e3025468e91731a4e080c69685fb03c208b468a857706ca014c26a84df0362169415081cb072605c469585eb0cbe06b441288330c86182434486991a5e501c33f846518e105c611691731a4e15dc1b7805309b606dc0b888252046209c6608d070cd607fc84f8cc900e2025c9f680292002095484a80f1214905c62d281708a8b19ac6834393854245cc69385a50aee014c3738ccb10d2408c41285cf035a19748038d2a854345cc69385a5036215dc1b2836f00a61bac27086e909b613540db869116ca15bc6978ccb0b7a1a2443485451a55080e04a8d1d22e6349c1b78d1500a61bac27086e909b613540db859722c64f2c348856f199616742de8d2b0cbe4e6c6978cfb0aee0c9c1958d0d05fa080c16b90bd15820e4c65783cb1a4907865b481e1198215241508d288a931bac37293bc854334541fd8b2f0472341a0f0c0951a3a45cc6938d1516d2014c933804921f634a40e882b10b2e34b415082c11996111c43481e10f922124351848d8c02180c59742a1812a34748b98d27009207442cb8d2d0aa2499c6948d150aee0d945b480530dca1bbc1508b030dd21b9c2a4848d1a5d152692086890b42208c2a48a9711a217f440e45498bfe181c46b881c854334b468a84d50dca137c692846508822b5454d860715dd08c637486e7091907862bb88690e92408c2a48ef482e3341c33585ce812b05c468a80951a4e08c469681e105411bbe68686bd842a341a0f0c05324ce164c6838217042a07fc6578d0d19f6010c8ca8b6503c234bc3978cca854334a404a8d27054234ac32f85eb02e234541188d2d0aee168c1b380531a0e19fc10b821503fe32bc6868cfb232a34bc344897f03590a8669481711a2a025469385770b46014c6838217042a07fc3358caf1a1a33ec8ca85bf1a5e419c3ef8cd08463341c10b8215195e024c686409582e21634683809522c6)) (q (ReplayFast.packedGroup 6 0x8c17f91bb0cf6341c69385cb117d151637285650aae18c434c8d29002a008c062800506da000468a854519811a662b286e50aae18c4694863d0d3223a434dc005000208d4683469981e20014139836f06da00046958d151a3a341c21283fb046a33246608109194232bc1048057215118f64ab89310c0e23aa222c5650dca155c31883f71a510b4e2b285570d320b4c3a0873f0a6214bc31e862b088a0fdc6948ff68c7b1a64169852f0a621cfc3a085650aae18f47ed86288c7b233c7fb42d389f20b4a2ffcfb90cc63f122fec0bd082d0b4e2b2855703120b4c2fe85ff0c7a18a22ffc6990aae15a400486d906c517f68dd8c090d360b4c1398407003a008c07492930bfa26244a689090bfe190471045fd80460074074929304e6101c36d889f121e256c2fe863b11111b6e00e802301d24a4c36d87eb111221e443f80cb115122261398e2090f3033c06688788fd71b6c011801d01d209cc4ab8901111222cc39380c91c611b6e31c863712011a6e169922523a615942ab862d18120fdc13984070abe15a41b08327068a3fdc28e86db0ada3f02169c2730aca155c39782d323a61c1c318868085a71a648dd818904e61a0c1b18361220e44ac1a282d28adb24744ca86c112d10b4e2b685650abe155c2b485e307560b4c00e855f20760dce0008319a78e4f42139c5650abe0dcc139897706321d04468464389de10bc0928c068b9f08240f9820b1af9130e78281f91e7112ee077811284e70dcc8b385650abe196c1b984c3069212ec34d8027002a008c772835b0cee173c06292bd030a133c26a84ff034204cc13986c88b9f0d242ab8015119e087c12792a503a5130e2e784bb86e612ec8b38905098512ee1b991670aca157c32d83730d362414470850d22ce18d42ab8347237619e433b88dd0976037c3f544bb8eb20dbc1b686430a5a238c25d47eba1760d1c2ab8027003a1c5c0cd9145099e05540c4919b16ca1faa482c72f06e512ee29684bb13e11fae3f5800091eb459c39784c291c712841eb48e186e6459c4ca48db8a16256a416cedf1e0207fc766469b8d3620b246cc92b0e5224b2468d1bb0cb520b61f883730cba0dbc1b8836d105a140c9d984170cee3e347d08f531f7623442d188bf24ce000246ac01d002a023a45fc577007a082c88248a581be456a38bc0df03411a6e34d83728d4b4e8c388469b8d3617ce8b384c3932a1ca44c743f78be6261c47a860512850dce996831907ee0dcc26283190dce13fc7fb852309850dce99686e70aca157c1b984ff1fee1c5c8dd865486e74cb41b783190aae0d2c45283f7097e148c00a86a503a2000445f8027003a0dcc1b08715093e053c8cd87ea91a7234c46c84c911c5231646a88db130d1a96996834b0dce1a9427f8ff70e2e0d82352c8c5265a159418c83f70aae12fc29186a5265a0fdc18c834b098a155c46e88a4912f06ac44b48dd817206141298b6506b5236e396898491af4a4422f86b6917f4cb42b2855f117d2356396898e914b157c2ab836f003a00541b688a491a30dbc1b68f8d1f420ebc7dd48a58bc24ac2188c311245d190e40888131fc6217445287110c86265a467c005065a093a352c6a50c5123161b8836d0a06030c20b489189fe4d8a2ffc5ff112122fe32a886981be339a428c36f06da214484783af10bf0edc6d4485186de0db47bf83931f2d20b61b8836d0cea4eca413c7c1102d1fb60df80008c971eec35541ad86aa192a0b8c1ad02e11fae4708915037e23c23efc30f06c51d6627584e912851d2625489688e5f1cf49428363068a3b5418746af8aae15a435891bf0d5d1c6600290728e1702e4088469b8a021a6a384c61d251d1a8e1b8836d0c3e1a8a37ec027002a1bf2383c37106da140c05d84168dfb02e49d3813303091bc639e91d48c97192c14046ef861a1d6236ec50324651b1e917860110c61f0420046bd9db63b2c0fe8d728d4b1b942828ff685f70a94186834505f51a8e28180c308391a76836852c8d370dc41b692368d3314ec3a083f683b7076c4f846919e4e1094702431989f20c62321c947243e23da31ecfdb0c550fde1fb860b8aae157c2f046098a3a12522ffc8bf019224222fec8cf0192243a2f9c5f31276181c47645f38c02180c47443f78a7e0fda2efc20b03e63cb2175c2eb1e85175628e84968b9f23140d488968b930d1c849453f8a7e12ee1b784bb0b920eb41dc8f968a6f13e429b41c38afe070a2e4c36f06da3dfc1d98f848b8308d493c4597846a19622a2c23b0a891526212894c8a7f0dbc7ca83ab0abe155c2f1836d0a7d151e1198de28a8b0fec474453f9f060ebc7d344bb8756157c2ab85e28913148c271445b88b61cac394898688b726243968996888b13d492343f7a56e249a1f9c55f0aae177a1c9c3bd26450df61ab916486ef142c4a943198dce147c7fb42ffa17203a217ec44706f90bae7ae847b1cf50b3617590a0854317bc2f98280846315442ad862c84071b8c2a3860a83c301a43ab41db8a4214da0e5c3350c0613ac37b41b3836628b20dac46723f211a20d6c20b035906ce2e68a86836313cc29a41ad82e2083c79b41719ee6081c7a4413f8bde4e0c31440d395ee32242e68c0e812b0a3c8ee4053807a3bb2004c4f727b5001626f84db0dd21bac029800506da41942cc93e9001234940b88d0d01a6) (ReplayFast.packedGroup 6 0x1ba402d81b90b7215bc2f29191222a162c33c824f00b2341c68a801509aa138420a86e90dd606e42b78571197634a46968d2f0d1234ac0028001035e0d942f585a7103a20c43bb854d0b8233041049117195d017e11c8cbe80b3005402d85b91a6a1794347865f0dd21bac0dc856f0b16016419384db050a37b202dcd350dd60cb419386e70cfa016c2db917d0cf209ec329405b8b6e017c8c891151a0e461c068832d064e09f4002824f1a2a34ac02d8d25077632ba02dc2db08aa08d43ac805b19fd115626f84d508ca001466c86db04ba2dc216dc4df09aa119454a8b250eb21b6a02fd40706560c9c22a83010b6e00141969187232244542f192c5049e15c468382db19de33646768cf3199a337c678825d0b5617ac02f83650a9d0b6e1958327060233ec0f986a30d5e0b6c69746af83e633543578cd28d472a9c549825d0e2d19f669a86c30cfa179432e86790cf61bf488380f10d32341c3518d2b19f6018c3da82351a511bf600286fd0e921d6466c81fd19451d660f9820919491d260028cf519ba07dc65346fd800a0cb4127832704fa1b9c65786fd15a62aa45658a950c821c5c68546fd994207c464f467d9a6a19f437e86c28e0f1c1c3a48b990c6e2e7a3a4c6410c763202383cc4f170a18e462446fd89be136c24a8005065a0c9c2f286790cf609f41278d0719f61bf4383871704ba2aa4556839115611c5e0028cef046a34ea383c00524a51bf600286d303e633a46778cf308e6097458546d395322a541c88a9c8d8733e40028ce1065a0c9c2f28d050cf219ec0f9827d1a46093c69086af84ba08d4548467d89b6137c989867d05ea125c68e931305a216d43578cfb0e3e1e0c82891912222341c34c8d150b8234a2357cd070d321a8e0f98cfa8d330014000467d8dd21b9c2da86d08cbf136c26f82751976127a029c03d20464144029869f0389040e12e81030be518f621884b308c918761a587228c173fec83245f3841608cc92b45cb837e08f22b6c015016a207a2b4c56915d212a45734569895a129c5784565802a164c930455f8022442a2abcfa91bbe0fec7c1454b8fea1f822a4c5130dc210bc273852d10223f8c3fc870f0e1a11f418e8cc48a8b149445242ff8a3e152a00ec4d509b614e200ac01505fe00742b28557017248948f181850c5241bc5b282528a7f149c26143f7899e4aca1b8c291068247721b7c30d20bd0b4e286920a84e738549c98f6a804f0d1c80540238172093200ec2ff05a625dc8b380150abe0dbc2b480b903161bf48cd84cf0da60fdc00e93c30ada3eba00ec2d312ee459c00a86fd233602e40c584cf07ee061409193a704e61a8c3ac837106de009c00e84bf278204540118135029e01e41a4835b060614b43b3881487ef0dbc25083f684e70054139861d0e7a1a02261c7330d85116e394921e87ef4f0c3a443f38e863b921bbc859065d07d640381f5040e082c0f98f1683eb130c0fa933486e317cc462436d8696405a18cc8650395005600a82ff85a6225c4bb4015a44a0052011c50d11b5005600a855f0aae178c2b2855700460dc4316402380460054139836f06da3e647de8f871f660ebc1b892691e95008e17f801504e617ec18c83770046235442843778e7a19f218cc2ff06e20fda17fc5fb002a0b4c4bb827305fe1a04392873d0d3214fc250837685ff00541f9402391ce247c3028922802b155c00a802303a20002011c5650aae008c31682ff24720bfc18c802304e61ccc22d85451f6a152447688f70c6e23aa2a4c2351e91151622d802304e615147a682350cd623b22a2c45b06de0db418c83db0046197c476823b046a375c7a091170a92382a22dc2ff0e6615942ab80230c5a09cc7de8985132a18dc4a942ff86da0dbc18c83d70942008c169897705fe1c941bbc98f127e23c41bb84c885ff15942ab862d05fe25da222c605242d0c66011860a85ff0fdc4628fc280470b4c4bb9167075609cc2b2855706de00541b680230e5e18c417f80c506320f6425081d10002111422d85451b76362c69e8da91b7215f441a4545802a008c06285650aae18c41048f4b01fe1c1a222c2d311ea25da18cc01505fe007404442ff85a61cbc4bb916707560dc435782ff07aa224418c84ad12bd0c662b285570c6209cc1b7836d1f063e547d48f471f5615f441a863d084a377c88b8e1c85ff00542ab81d100020b4c4bb844505fe157c1b7801d06da0f6408984a108b60c640f6916d217609bc166445b91a6143447244458e4a09cc2b285570c621a0422d437184e615942ab86830cfe1cf431842ff8a8a0b4c4bb84450b9614fc26d832709aa1b94373837106da10542fd887911ce24ac49688d912420cd427586f710b63f8c7ac88fb05fe1c5c4f842ff84e60b4c4bb84450b9614fc19384d506da0dc420a88790dce24b437288d9124224ac27585fb11ce0cd437b885b1fc63d6447d832d05fe0a0243cd2b70cf60d82222c4d50dca15942ab862b248e11123f5c74306c11c1e442889b0c0e21ea36dc00519d2337c2208cf08d33247c47386071255172e25084d50dca1b9c169897704e60dbc1b8836d0a8a10542fd8d2b1a3a172c664842512b6255c475850d0e5213ac19a901f0a59172e2a2870705ff0dbc68e82731a5616a41b68d15000a000437285650aae13541b884150c5619741f8855f0ad2))) (q (q (ReplayFast.packedGroup 6 0x15640dd81b7049a49f49df4653837220b43298f1303f23d8a329c1f304163cd2062c0c523c6017a062c89301e20084062873d27ae14148ea92bc818b031446988a9035603c41a3938d0ace15841a586530ab215ac48388b912de25ec06482910c72384216fc3471ff9031639f9291115203c437285590ad640640628ee505be0d8c1a3834b1daa1ad48d588cb129e227c48d88c112ca242c0668c109197069446548d38dca234a062c73b0189239e067863b1c4123969df919100b5238e0dc8027068e4efc7fe8ecf00b5238631d875091bb13d486441b1836213cc8d948db854647ea46cc26304be3c1a0d1c5050319017e02f834503460d1c1a4801b004a053c46c81b911be230448581d9026e39ba46cc90b11de0a1c46f48d18a76262c46889728347017c1a2891a827f19040678c1080bf3ff437283610ace04fc02f81a2827f3ff409f88ee91a31ca44c841a391be016e0dc81b700b6342466e81f919e9016e0dc81b700b6068c675423b91a208ec11c8eda91a3375411a8dda8d7b1af44688f0f03ee365246acec503fe3be2416c1b9036e20b2469c3491ff9234610481f31b052316462816f02f205ec6a848c5918a36740b68d54918b05dc0b58e44917f22fc462815f02d638d2462c8bf1aaa05646af48bf82de05e40b18d4c9167159c2ac8fdb0c524efa458c6c102010316009802123e21bfc06248a98dca3ff2453c8a9114e032c47f48a981920334458489f929e18dc4c042df868a3ff2080c2a305bd03de3158ce681e703cc07b8d450202373244dd3e71382271c30089ca912f0a042d5827a91230a049a4862a9113001419688cf049a19dc2e048858692305243fc6df09de1d7a2a6c35301be066a177c35305dd124e2a6849290f7035c00a484789f240d4423818890f3068498f85d090a3007c00c86c2908f4f8c3c592928acb087c13d8ffb0aca093241ac51f0e720d2c24942ef8a420bbc00a819e906313e45ee482f84ea1f2c1eb481f85e24aaa403c03103ee01549378a4a8f6b16c4931909727bd1ec628f80ec8f3f07f4322478b812e011c00a454d8b7640942f7854c8f0701c4823477d86861c9c8f7477b885e142423f42598a3a09623a9c4f50a711c5e02592af071a16541c446fd8be2026e04d83ee802b00547f446db802a4b72369c0151aed1b0e00a8d7a8d5f005495a46a9802a1aa2351c01525dd1a6e00a92b88d33005496f467d802a4d0a326c0150c99197e00a92c68c8f0054964462b802a4a6a307c015259d17ce00a8ef68bd7005496c45d1802a4a322e0c0150f1516ae00a92608b4f005430745a1802a191a163c015058d167e00a924c8afb0054819456f802a48221cbc015072d153e00a90be8a9b005483a44e1802a15ba014c0150051137e22e8ff888ab117482e4415885e13bc603438f808a0e1a195cfe31eb10b6e802928883bf077c16d8b150c022c6216dc6070c062ee20efcbbd163a18145ea4103809e4ed2029c05327ed017e2c3805e811b16e4980405f8cf618aa02dc005041607fc66c4059800a3372029cd0700b234d437586e500a6016c046804500be16440f7862b0cba19dc42a8cc1000a077c0008d27020633ea0efc0051a7233bc680820b0af2077a0d1c20b03e633f202fc05900a6023402d832d09b60c9c16d806900ce019467d81a304f6017c664825b027e2c244df80cb145d017e34c806b00d233ec0f9832d064e019413d84db00ce016c26f805f027e125c54886d304b6331a02fc32d00d20c9c032827b00ce011402d80050dd61b9c195915100be196c2a885bb22420c0422e82cf061d0b6e029916b0119017e19683270cfe09f4693838f05b6042402f438f8cfe0b6c09f8d2b281a332216dc66b1a51017e02f8b0f04ba34aa142c06b011d0236029805b00b2001404682850002349c423820b15290a16002813f03de00041198cc081a300146518235196d023669a805900a60234068813f8d3634a2068c08d071e001469380011a5232bc1058579006219ac06887b080bf001409f805f19d904fe11a8233198503463bb90510cae2094a0082db0b421742046c05b000a1bac37486e50b2207bc31586310cba19dc7138d27000232bc6608d2b19f6040412e85f280b70014196824d03de233a029c0591a4e016c69a80050dd61b940008d150b0a082c0688d2b0b3e1994046813f0ea622fc41283f10c62163c0298d2c827f0014000820b01a234ac332859f1a2a4fcc1de8caf00d604fc9328284827f0014000858524a1023633280050002082c68a803d065a08b412687b10ef641443cf88250ea64fcc1de8caf007e01ac046808b19f603c412e829c81a3345400280010dd61b94373867701a232bc1de813f045a18bc645934d07e20954696911f0f8a408c32b882519c6105209fc3bd0cee0014000803d0dd61b94373877d0f620fc43bb9051027e18a432b882504aa163c6718d2d082b490416d40d181a2001419684e109aa1b9420b915e81a30344417803f22050346032882e811b005401f832b09be06e40f08069011a446c090920880b7345469480d100b616842d282db9a5e32ec67d40d180b2349a02dc4d509c21054002832d049e016c9f983bd000232bc105806b01a20fec142c83b1981034634d8a9680b70014000866b0afa00f411a907e80a7014c6094059802a34d400286eb065a) (ReplayFast.packedGroup 6 0xda428884270ffe11f2444c31512ce16843ec895d0362222437089250956230c0c0813911c613c449e81a50f79222681a81b106ca22244c6873f1812235c0f78f91095627c2444c98d0e4a235c29d47d9862a144c28d85a1116d1b1e370851311c50f068b388bc862b1f641e086c7096612841b2836b06d213e481a81890146048c18a888b0a9713b41ff854b08950c5681a80a303620fc436384b3125a16841b291af23a62224392873f0e8218bc7c38983062a1814479488989f2486a3ecc93d07821ef6912889488032504912889887831ef449e88e50d8e12cc250836506d222241e087d90f7640d405183ff080213c42fd8c0912c1222636384a106ca0dac27688930fee2222449c8e50d8e128449d47bd8d8e12cc4ae889309ea062409186c709420d943de844f0d2e00244c647bd8d8e12840d887f70f7a253439f83c11251253627a921a911f1464447489389ea062409185a10d8e12841b2836b09de112c3fb87bd078206c44f846c78a3a006a18ac36906ca13c41ff87c106d61b1c18a88931185251e39c853a9287147490748e386d60d9c471493f8dba02ec91e493b8f7a0f02498c3a1208e15440068384925b1b148b0880885df40d40578189017e0bba493c36506d6484c34f909087830d941b3807d07812486869844a91f70114035808a91cb06c449248e38d6a1fec23f48df90c61f0420248d18ff61fcc22548798b422332398c74106c106c60d885a1118506c60d888790e6223444c948d58c6e4702468c8790a7606c439d872512a2260c28d836706d2483431b91c8836306c443c853a90ff14540c0836b06d2129c43f88e28363263446f889311be264c43c87410dbe1c940c0895111a2260c90681b110d6235449e48e38ff6211a46fc51f10f2006a46ac4f10d6906c67ed920f09b246fc1bf92a9206206c2468c72503020dac1b4895d12a21d0439c85191306264c43f886b2419224e28c851b12b1223e1b38369084e10a431a80cb080e223c31b889c90f3128443c889311a21fcc43dc36500121a5c43d844e91a312e44ae4893896e12e443c896709421454449895d03020dac1b4887f09da250491281a51131224e28a87f303020d941b586b50dbe2584444c44b10f7048c8db4879896e21e428c8515129521e63fd84a112ce211e1b58367027211fa228c52523c9113e22784c708a11e2e3c580cd019229ba3c5cb890196291a2efc5df11a91c8e122889e8db71a5c37a46d3843e0aac1278ffb009200a235ac36906d61d7a308c611036d1aa605c8ffa8d3315b40c5467d979a31ac34f8c8e8ceb018c1d69157229e3802100cd9904023c4a339d2a106a21c8c2af465f844a0282329c029026602bc8a6464da3c648d411892388c8f037c13f44338ce647ba20dc5f90866134426e841b22b9124e10581c48027004c249462b802621ea2e8c0130f150bbe00982ee81ef004c07b45a7802621e22d0c013108d15b6009856c802b004c00a459f80261b6a2bec0130da515be00986a88ad7004c34c4567802619f22b0c0130c991566009865e89c3004c32344bb802618aa1cbc0130ba10b7e00985a6858f004c2d0427380260b1a0fac0130b3d06f6009857c8377004c2b741b980260e5a0dbc01309c100a60098028818b091c0e8405b80a223ea009c05b0025017e73781f91cf9004e2b085590372237c0db81f50026178433d81bb036e093c02f405b8026237c2b0805f11ca004c1ac8ffc804b133c0cf401b89f214d2009c0c50026017c46f89210ace15842ac81b9003615ac0db88e301723b9418593391126008669f81fd041237da009c05f11be06f42b385610372004c00d81b70042359c02d808905be249c35a40218ac215642f0805f11be4efc2b385610ab206e42b581b70cea009c01287491ffa0d240109339112637e2010c8df037200943a48ffd0692017c9df8675004e006c01084ba804b00940de80130036023c1ea88d0804b017c9df822d1242237c0dc8013003606dc44486532662022435a8109004a19d413948a786823fba449c8a7112524ae05d8114924f196c341492389e61302490c1bb036e093402f426b843a09aa1c5c38b0309247e7998eff03ee371a48ec4f3097214ca48dc4eb10ca484a48ac70309c5243e0678a00853f44dc14f490b8d0617bc3424905896e44020e3c1c70d450396036890501c924262cc8b64920f01141e88854920b03a40ca93c4899b13c41f284cc9203067447fc4cf031523ee16190c091ef117495748f5802200340aa48f185e20b94090417182e200023bdc4a30ef5091e002824685fb00ec17e48ef86464dda476c30521a90b4e39582d28f3f01543cf425989660962428c01110a10dbe1a2836e8c7b13cc31e48eb8b1243c2474c51b23890cb6192832c91a7001483c46fd881a1bf2136c58d04d9232e0028cd89183001465141cb8e5a072a45cc58d213122ce95693048f7f144c3df48a9800a4cba450d3e922d1227e00292a28bd70cec97b432d865a17aa261c3452509124e291834b0e66124c261487ba2a621ec6734435886a119a444c0c5113e23bc45080258026009448591bb068e222416f48a1916623ba44fc8ef037606dc9df889f0046224c14688a90692069445048a983723ff41b086771a56097467d489f818a22ca0dec1bb037a1b9c1a5832e905b0d5419746b58ace)) (q (ReplayFast.packedGroup 6 0xc9c2f040c18162030401443278b12161c6814025804a0dac27f84a1031212c4254892512ce0c9c25a436b895a25721b4c3570c550d9602590d0864f04a40978327249609cc014839b08a10c9e292843109fe06740d0818b04e60c9c3d0432b843a229a0a4d01b0ba20622012c025029210a427e89670e52069c28681ab06ca21dc2928349228a10b40cf888b028611fc4408369024604b41b584bb0fe2221c195887c86d314941a4931f085a222c23f88810ab2220c27583fe86cb13ac1b28369244a0f040c280a3017202d422d43c1a44a13ac1b283690782028c02380b908b702a42cf88ad1146181c46f845a8783062c27f850d0a1e0f0445a450f89fe133c091872906d2052c1a491450a8a4c7c06380d70ad6143c48c894912060cf432091c08a1f11fc1b5891111f20cac3f844fd804a259c214898d0b5e12d60d388c288db209c296444b886213fc25a86ad09fa04c494f81ef08d90dae1b2836b09de112a0a4c0250292143c4c689930027141400945af8a4a45141a490190d6e152e2e8819e896b141421886ad026212d4234450f804a259a0a4c14912cd113e28584c88293264c21484eb0dbe05240c0850f0d6a204c296872d22ce260a0a4c4290a96230c44a86ed0dbe0d948aa81490286339c2b680d7094a11244ae89510a160614091804f025a113c48986b30d3e346a2a5c1ab0851145621c8143024e21321ffc36506d214b440987bb242a0ffa25ec901094b036c06b8028893b0d4c25d819a88ff13bc493444f86ca0dac1b484e7124110161b3834f09fe066c1c4c1410d310d9e06d923e83b7036c1cb4025871210a40ed8139026a00940c484ff07fa22d2012c13502721014284836506d20094227922506ce22d445684ff09d2062c051847f0a590d9e09a8139004a04ec4278367072e2572012c12f008e22d40c583490049113e09a81390276113c42781ab10ed11fe41383fe889f0d9c1cb81ab11150d9e09a801900e201bc032836702660bec48c436782be0d941b38da708ba36ca1c4c429034e0e24202c7251dca230a200c7251dc90e260ed8429034e0d9c1b5850908fe1d3440a81ab08021ef41b3836b0a1211fc3a6886d071224cc456888320321adc05481bd062a036c91f844e8713406405192490d6e14141b3836b0a1211fc3fd87bb08e206c41b2836909d210142fd838921a21d1c68c8d1711c51006284852d09d213ac200447d9a8e044a227c945236a245a224c1bd213510b61a485a683b7076c21441a38a0a1c5c0d1804f1de20e342c88d028747159c6a341db83b610f423881b106ca0d9c21683a31a2e344c25e83cb089e32aa1d1c1db085a10f423881b106ce112425e8d1f0746113c658444983b610b41b38449089f139c1b2836b06ce057c0b588d10ef511262248d1f07a232b2224c3c3078e32c21d1c06b07461272216c4e70a261b841b2836b0f02238c3f8842c87fb0d2401281888783139c1b2836b2032061446381230e52112c867852c83b7076c0d8836506d2113c45d88cd035614242738877244a22b422483ff07fa028c80c88c70c020f02224c36506d60d9c3ee87e10ff21fd4224444f9dca10a4392836506d60d9c28484e70a5a204440987f90fe6112623f842d82b2112a214c1b112e90b860ec82e0862b455480c86b70ba2339a0edc515108e21fc3fd87f303b606c41b281a712fa25e435b873302464a4434b844e83b721fc09c818103621b1c0d381a509da25e44469235126d06c62d7843d062a06c40ed84c10851076e3ec81db0b5e0d9c1b4842d10f213e481a81890146048c2248945244a256444e80cb0272490a224c36506d60da42a5442d8fb211f2214c1db0ffe0c54418896c83b710b427a84290dfe16bc0d8836506d616840c492250246076c4558877094a112c49d87f683b710b427a818902461ffc21486ff0b5e06c41b2836b03021e043f881db089510b621486ff0b5e10b422487510b4221fc456475188521bfc2d781b106ca0dac3d981810ea21f843fa84f90b4206244558123094a112a3a8c36506d21d423d9c4290dfe0d941b487810fba1d461ff80a3206911261b28369128240d42d080a3118e0ffc0c087810fb910b637f87ff0b5e06c427b842d03b7128425281da885b002434b8c090bf6144c2d7836506d60d9c1b484490fe21fdc3fc87810f8211fc0c083fd026a4f8c45644298dfe1f642d784ef09da144c3ff836706d210a43d98751128216848dd887b115a23f43f880cf0c821f9c21647518b5e13b427784290f66139437f85130ffe0da49eb91df1fb648948dd88c711e62264486834301960a24320821d0ea11ece4aa93d7125d10a64a885af09da1bfc289836706d21ecc3f887e70852109c0638637252622f449c9225111d1ece3d987d98ffe22223d9c5af09de13941b2898d00121a5c227812303111bfe37087ff0b5e0c541b287d909f216840c488b702461ecc27684ef126a25ac91a86ff0012252c29d888f0d2e12843f487f3089d1ece18a85a1116e060427c818902461ffc2d7836506d60da43d987f508962226250853a8fff1ce427c85a10312048c4c987ff0fb216bc44484ef0dbe06c41b2836b06d2249446184a503022482444c73f13191ffe18a89668f030dac1b486e10a261e022d7c88912ba264c39c84f30b5d11f641a86bb080e18d44a8836b06ce) (ReplayFast.packedGroup 6 0x36046b88beb0f9f076471b4445888a261a265c4e90faa1f3c2654987834e2a3a222c1a70e5e11144adc72b150d111628681ab034e1cbc4ad8653110611144cd49838d6e1b941a28959209640424adc50d034e13a44ad82d30c7221bc43888430faa253c2968a3d274e37624adc72f034e2a1a397c72f12b626060d589d692b724a40d38a490e5f1cbc4ad496d86c63b544b6495b92b6260c772495b834e2a3c0d388871302256a4c1c725130206ac4c18525085a44e44948625130e28844e68989889e28124c3c0c70a9628024c1c1a713022a3c0d3872512b72a340d38a3d243e256c42d498193063b940d388871301261611080ee9307194c4c18929897a24a24c1c7251303069c32993a71bb229c4274850b0a5a20447f18f59151d1c36286869d0e1925fe529887914e125f6394872b175525ee3038c9892f3325c3968c9a92ef0d8405c832506c64be40c249758e561ca464a475790621d5a4b9c0b9004647a40c2496f850e43d2170c30705c125b61b083450fbd25ae870818492d31b241ad49679766487c589495b9fc6256a4b2c4b114b9256e7ac8a7091b3256c46c8e0b04ba38124b1c6010c0a28fa4b0c4ad18e5257e2ed868292bb290c31b8a4c92b73d34793825b1c41252639393a491e723cc4a4454b8682152a266c6df099903162c980c4804300846fc426b851609aa249c579092525661a290b28c87129c32148b1867a22c247dc3c711f51d8e032876285fb160417e4937a176087c1a389368a93128c2a4409586820252458c13b116122461a9889092af300c62d8bc1109a310a4aace251e56096c7a949538c76253e302894e92370cd414588028a2b12b448d44bd8a4a145425e80b501521294139819c897b149428a812d097a09cc25285f892a31a747ac412d825a06124a7c28b0ce125365a9860116b1252e4ff89cf0c7228122fcc1a1064a17e40c5422987da08a2156c21f055925264ed89ad019e2812487c9a911fb243c4eb420184023cec78d81fd1b490806100821311f9251650f872b142d250649d8000906f01141c64035806a20da111c2230ca924f662c8ba90c82325a472c8e51716032c524424d8a9e093249dcd8d1e0e07e47a4422384464b6a315cbaf0e5a2ea2156c1e3065e0ab40f2862a927303345134937913e0932244c6e7091105960b28e96926b133c8a14933865204842a7492f8a464bc2496c3df07b2162c84349298692052c493c30f06b5179e2aa85e688cf43343fb408b8862119c493808a88cf01140208466924f019c03591e4924b094447c86289207069c54645df8bbe3b4c78481f91ea923ce48180c911e5240e53980cd1499234646893b70426240a490c729186d24661a48525033e167c04f848a922f087c8f58ffa922715447774911a1ae24447d986651f792446330866b1f6924368d0825292171a0c485865a920707ec6bc49019b1635e40ff8db691fb07ec6c2449989a212648e7849491f309442c9824c91e7032c5c748e5819a032453848e3877e0ee46d448df87ae01141ef456f89a24a52280c5010add224e4498a8c91b70114414482d8dce087c41648d78d1e3c82456c8ad102523466cd8f1503fa3cda466c06d206d1b1636291610309231e89d8d02918717d404f83ee917b3d6450048bb8c82275a45bc4ad141922d63fb818a8933134424c48ad90ba22ae50e89e52426282242fca09143a1a7c4f24625895a282230ac6250c2a06da1c9d08f0726217c7bf48a3815e228a44ec89d1789228e05f82728bf3134c0504437886e17e221cc01f0872469a3fbc0af0fed22765f98c47109a318244cc52506a606840cf8143097522568fb92310c39194e329887d0ca614a4817489394ea223e34f8a52911b28743968a1691172a343968a869113287c3948a1c910f2a3c3948a8c9107069c4d34881834e267243fc1a7134521f60d389a890f7069c4cf48798a16246a329c5250ca60d4c10f81a1033e038413980bf201e061243bc24d04a6161c8cf46538a4a0d240cf8143228a194c43b87bc8ca70d2498f80e925ce003c329818490ef14941a4819f02864c7c98e854f25ce062c0c284d50d91213618288da88db11b435542698c8209a47ac4847a7320c3a13ec2cd0f420b1c13e4831803200340994827808232e240ec4ad18c5205600f8119227d1ffe9d48c7a8ff70b1c34047f986fe12e41ec47f7817e00a23fac7f5153a0a5c57947f585320a4c5a047f3a33a4d9a3f8cf5918951fa627784f118391f8639291ba8fb31f645e447dd8182406a3edd00524251f6634f8c6488af1cdc22b47bd86920d6a3d9c6010c062ca23d0c6e920c11e065fd813714f50bbe27c82ee804b009440e477b941e1dec0d28a7a86374864338831b1fd62102188c60109e21c9c90e87dd0f823f8c431831123dd1dee2d086b48ea3142c6254101867204021bcd2d706f2055235ac6b518f51c5e9c78fed1eb11bfe07183968de313fc866928b0312194c25d922d0b911b1e80d87db219a02c42b3849c8d6b06ac50741e9981607a4039884e8d5b1adc2e890188c570b7c369454b8c82471a287c5050de113f639e84b59daa0d8a23fc4f523bd0bde17b811d00e6055222dc7412375114639f91ba88531cfc1af43ff8e4a0d821e0c5dd0d090e6e1128566836312940d04025836200944ba436b869214942a59144864f))))) (q (q (q (ReplayFast.packedGroup 6 0xe22353c4e912a1113e009844f0eea1a9c329488d951e4a0c52d86c11d511a9e3ba86a7034e2a34254891b111d1dd606f88a50a9a133c1c4847d88fa0622329c1a714f5113e0d38899126e4dec3298775089e326c329888c889f4dec227895b237e31746028c750d8215224adc44f26f630144768bd8889f194c4ab91bf09521424227813b236a1b04435886d10ba1d3490f8ff51679113e591844f17e1255e1a489268eeb466c1b38bf7113a1dd464d888d89521424274886511191dd628484e910f21b8462e8baf16aa31d45ec8b0307ca3d6421781bf050e21c466d877490f312a44ab844f167a21e458d49579786190c6224937926e261c28484a909d2069c22bc69d08ad24de1a29285233612a428481a712522a349d384c9147924a65468a750c86294a44cca7b26f6194c64287f189d214341a9886b10e221743ea852d1c1a487c64147b59666487c62646ab81be4d042a6438986ce0e22329c3490172468c0c284cf2272067c06b80150c4b010408a4491a43e2d0a22bd1b514b50d4e3f88b9a84f306fc14a86031dad00d63958c34802700d400981ab04f215144fc4279834e004c533402b8d56317a009c02b0e4a3b94009402b926e004c18a8013006a2264015893719ce0d4c292819f263e06ac22b89290a52194c238862f113610b43128fa9098a124424783ab20d63e6413c8f4b1e4a1ed41858db888af24dc22b8034926f004c01a88990a4a06ac4948653249210b431289c9126e262451049378a1a132450e492980261494452803492070a540df8ed68027004c44048b792b62a3a3e7c97512f11c0651d860715111b3e2648a8c88db19244af440381723fec20186288897079c13f4403843e02e447c412f8c0a0cc4151833d09d20f949b6920510d61e943dd82b50466100a094c12f025209f606c80dd005103565ec921f1635004e01a834706c21c941ad827d034e004c06a90190146112c6ec86cf1d7e17ec2748a710a1611b2367c1a7006a09f448d801301aa112c6ec901901461adc924834706c21c94099811923061b3a225c34706b6112c18740d584fa069c01a834706c214a43a180d51bb20d1c1b0891b0e4a223c48140d5a37e1c02009c03512360d1c1b087252336035480c80a3002637644c19011044e1b3e28286e509d210e42838a870a5a204c3dd8a3d14e218143554013806a0d1c1b0919b01aa004c44e81e3029a037413f827b0652089c367830081ab1c9429487430e0a24bc3e78dd914ea25fc06a46cf8d9e1942380c34706b610c427f914d113a1224054922d01ba1c0413f4895a336087c4b9427d806a459c0d38a8f0d4e2a34286834706c21c94274827d0a2a376444a88b70a59246e10f888312e522de1a383610e4a204c42e8a53243e220c51e489584fa0d1c1ad82b1061d223e51e844f14e109f68cd8a53068e0d6c13e919b06060d843928333112a22746ec88b710f2484c447812510c21e9c15c8b37037e289a470ca2d037e28f245bcdd90e4a28d42278a6a913b4534866856c912b1c9427481e3029a037413d827f065218d418081130d7602144b2870c911b487c5ab4883817224da28ac34706b646fc187427d817209f206aca8d01aa2a3a22bc52308ad09f610f884b11f2001413e4035806a1d3c49484b1006b14544c080350a2a004c329888306fa4514063814b0356272410e888d143227bc14583391406142c1f288e0911b00d428a86530026220c1be8523085a06ac4e48625111a113c50048838a2a22060d381ab13511456494851490ff4f6429645158a2a20fe0d38a488a2b00d400981a7151a00d40d3916711160d2c37385290a2a20fc8df8dd9112a21fc3008a2d051e22043178a5b03b23c32440d1bf01724c741ad81850d920b0409388770a9e0a3c2ef8d67010a131243fd167150d099e19c8266907f459c543860114b6294c199884d245e29d443193a7229a1e449118a3c8a2b466c4978635034e459c44585148f9f10c427f914d2292122228aca8714a60ccc401828f145900d601a85150e9f06ac4fc472f8516229a2a5c1ab10fd1456494851484cf07641334515806a12c60d38a66806b1cbc01a84b1175a069c0d58a4d13b616bc25e852502962ecc5b1842d16de1cb44268b96896300d439784b10a2a1494329850d035627544df85af085a1cac4ec89d1095a132228ac1ab110112c601a872f0962152c8a280c702961494395850d085a12f43a785af0a291d3e395850d09d218dc8f0874f10de205c9b6852d095a2d9a28acb8d170614545ad454b834e00d452444b1834e291c29285af029610b425e897d17562db45c9884d16bd1116145821d067e0f9431d89f2812b14a453f8882806b1cbc22285af012a25e43978445012a149421685af035600d43298a21143622dc4e6891b089e252a01ad145018e0d24292819f028610b40a5931f0b5e13a425e856d094a03b444e81850316142c82e8041009a13442a5863b23c21d3c3f38817107e14b44a784a102f212c425680351b5a36046b887cf17e9152e64c896118e621e45eb4095880214348a280c70b5e06ac2a589570ca6226c4ff8095242e26ba4abd145018e152c28683490a4a067c0a1842d02964c7c2d784e9097a15b425280ed12ae06140c58041009a013c169863909a221bc43887970faa09ac29684a102f212c425680351b5a) (q (ReplayFast.packedGroup 6 0x4c2a58a610a1229548da88ed02761b044368a4f0e9a46fc7fa8a5e8a1329a45328529071228cc0e5885b1fc60b4c9c38a4089d30e240d08b0689631cac4904457a36a04ec22b42e185ce0b840158729034e12c49bd82ac89631c947728a6885c300ac61e82e109fa004c01581a709624dec0d3802b149e23b4942834514a912c69bd8a6085c300ac1708c3c85cf00ac61e42e185ce00ac0098c29002600ac0d5850d055a27e48cd91bf0eea2f9c8da813b0d8221b43d6874d1fea2ddc1708ad485cf00ac1738bbb0356069c01588ed14ce27e45f3802b06f230ec1bbc64318450b9e0098c28855b12c4015c377055a0b9c01587251102132e1a5835f04450b9e173802b0993069c445418d8ad60632173d16705cd12469ad88510d8615b4252818b099e17e2202c13b0d823fd21bcc367072e1012173c02b0e4a3b94156c01300560ab439292910a52069c29586b70e8e0d841a281530daa223453d42ad8e4a3b94156419d81720b9c0ce412f869e087c0974377880200aa156c1a7110d040605c84ca81cb149c1ab92e319cd025609d8100805706ac1bb80950056149c009852901ca0ab4254837d085a18bc25f837911363ea21bcc5290a4e10b425f80e506ae4c7c67386e710d2035c1bc856b030a02d418e869b06da3b9a1bcc527085a3b94254850906f2132480e86051f510de643c8b54855b004c0158527141e0ab421693a8855b00ac434801301ca0df427482ad0ea214b2156c813102e217442184910f6a0ab45a2895318fd0dde04a81a70056004c1a5865309520de41bb85090d9e28f21bcc0130056194c254852906f21ccc35b92910e8e3ec21bcc0130056194c28484a9034e459c1bc84a90a12069c367437989d228fc51885cb14750dde399835e86db17dc1f942e9827604e44d04223a2ce0d2c373873324721adc80c91bb16e6193416a824906da0cbc174869281cb149c1ab931f22aa339c373853f16e617dc1bb4095834e00ac37380130a520d2c8b38223012a46fc98e91e7275212fc07289a90a4e455498f92ad06f21a6c3f2856b030a09149cf81eb9ad626ea072c883113202e41ad81850582243443b855103d6177c5164095a2ce0d2c0d386e723ce142c5078509095202542938ce722aa4c7c0aa811d105a0392285d1e71132142a111d19b0056459c1a581a709d2004c8f38223141e142425480950a4e169c456852c812b13a404a887b1356172e4329384844700ac8f391670696004c44a80b906b64e9c0c2850b22aa0da417a91350ce6088c2a8890c8a1729ec9d389288997455467388f508fb06e40c241ad8dce0d5496b821f035a47d406c81bb24ba1a6a1f9d34f25410e6e05c9155274e23d44b5431d8ace45520ced31d234606142678127094a0672173c0b9263a062c0c2836709aa049c2a7929685bf0e6c94b42ad903a2c2a097c12f0f42186416f82c7260504be10f834f1ff6233c05782ad065e09ec07186d2805700ac097823d8356287a097c02b035604bc28286e500261dec0d384a907e640649dc92bd01320b9c11e8349109e0cbc95688ef063908f6009877b034e0b9c80c8505257a026405186e50952269c4cd8605099621c43c991b51342256411e887a85cf406428292bd01324f249ab93b90d6e1b94009877b0a521cf4948874708fa0d24427932b065e0b9c956447d8e7a12a40a884c31d5604ec4d044798462410a1f9c6e500261dec28786b707e60d2418e821f2176412c36486f120210c7628684e90a5a20443f38fe310262804353831d13a90fce28684e9134e14b440888131fc61f9c18e89a4825f0fcc009877b095206ac28684e9025e14b222bc6c124210fce0d588810a1a004c3bd84a909d214b44088fe3236a0fcc227d19b13d90fce409885d06920d6c1f986f111550fce4088fe3117a275a097c81310ba287490f89c88057113c0978013130e11e444c84570a1212a42748c970a5a204c3dd83f32032028c5ab860500550fce29483f288af226423e8c81168e18146278b9f08ae254c8a688410146192a23cc52907120d9c0d0889d08ae14242548c970ebe11e2256c249118d11e6274852d102e210c409885d12ce11e44a984c918c111e659c8aa5129a18ec147867088af13a46408c4f0e0e2d1c5cf8c670a16253c256887e884f0a542e5412f8a1a113c2748013084e11e409784a90a5a20444098fe30fce0c748da8bf0825f004c213844f034e115c097847d81be22942a68353899e11f2097c89908f2143427483530fe21ffc43886b7237e1f54091852d02f638345fd8c4b025e2f2244cc3490172468c447c185099e4c7c82c819e88f314342748c0318fa12a434e91b488af143427484790952115a23cc01314f5109e0d3850d089e13a4009842706ce068444e8479111e12a4296881110263f8c3f382d3063a2e2a447c013089e069c21381a106ce22743ff481da43e2e723ffc50d09d214a43ff852d10223f8c1a9447988f22ea4254850d0d4e3162213c529071214342748a8714f612a4296881110263f8c3c682d3149246ec8cd8743203228f405184268ebf406435b8983015208ac124856b118d11e62868c49103a1a9c5cc41a181be0682213c60514a608f64708a2d052a08f21c4c34523c61faa18ec6e107ca18dc80191ef084e11e418e875e833b06746a3810a83430d3c0d0819b099e) (ReplayFast.packedGroup 6 0x2a2a1abca730c7229ba18ac50d12a1099610e828704c908f608a8223a14604420edc11123b60452015c83f0027004c0ed802b244a00d418a862b0335076e1be840100572604009c357002612f411e802b062a088a015c02b0e5a076a015c02b177108f6912823c897b459c1ab43a3843a1cba06ac0d517750d5e200823d802606ac4f2419d866a2c6a096c3a301cb4c444274013847a004c0ce84bd062a339c06b83570a4e4c7c0964013847a149c1ab8ce722aa4c7c072855927163b0400981548a5b1f543e98fe10a5908f611e8401a44a00d211ec401047914ae2668012847b0d24294819b047a46fc7ed85590a0606240c584cd275212fc98f877b09b614ac36a854b0c8206ac2be84fd1fa515f677589688a9706ac500452b86920c34968923e89fb1b044f644cd8a0606241b5818a844700ac5de412d825a15ac2938357263e455447a86a319ce46fc457822325c1132e2d68c5e84471b9c42c8223065d107e15183392722107a261c0bb022111e619f91ec880b0ddc6da43dd9b4205ac723437791c60b221b7c06d20b649fa19bcdb7275a0ecc6d84327947214ac5284323801e49aa190c087010a00a2141c58f050618c2165c1a310021c4a15bc34306ed01d68f180748347144c2024075834613f403a42718662087426641cb839640fa0d1cb4b034601d439e937b22ce0d84282818923764a441b1833702461a5c1818c91179a0cc415182b70f462e8c370821d000e060454041a383462ffa124c21b04f508be19887a5045e0c820d1c4c300eb322423c82cb0692479c03a90bb0a8a15348cd86d511ea1aac0d18af719224a745a58c53052a18dc7b08f69200e09c40e88f1103f23b720d1ced104ea191a03ac2cb23ce152c07684790692141491a85af237e1adc12482e1024e068c25f80db109e01d4983832307ba0c9c1ad82311d7d0c8e06985e525ea3f3a165c2cb068e11e48cd91e72176141491291bf0d6e0b840d18ebf0582037411882a1064e32445a58a8117fe2bdc6188c6b052a04dc19180850ca2314c6b3863724563a02191c9f101a60dd479f42cb88f21b9435b901905963b5475f8359057a3ffa165c479237e1adc093850505c20da41b7836306b60c8c9ae84cb0efe170404280ed0a9615f435682ca8b83034c2f284c525ea3f3477c8f7b1eaa08d49948a9e859703b42a582cb26523dd22bec57d02ee05846b0457d9b46057c744436fa33611e2165ca291566239c56f42a5861a0a9416585e1213216d41b74479a44a2d2c2e090bb061e09242e091e708f215f4648447989d246ec39291e7192211e45288bb715760d0c28d8605052a219a23cd1e71862181457b8295037e3b6423c8ed68b83170412489570b832a045a58ba318620db46294489886212222a5c54b26122e9a2d3cba71802076457d457d8c6e314a2a5c639170d14fe113900c8a5706fc514450b865e09c418045018c421402284c853060113a6282922683db07b418044e786460aa619482a9112d133632087be89971bec59341c9843e093c7fd83550dce4b5c0e4860f0b8112c69229062892318dc35244818a2245ea222c4f70e7e14e21f9c4f10d490e6e98d921e86ef18e41f2837686f3031c0894377819e47021b6c51908890da639984ca863313cc23442e78ee61332170c189024e1a62169c87326b24e8448b419d897a0672164cf851f4e0eec6db42ada07e1c7495341cb8b7a1a3c13f419b820200ac3a74101834e076c0cd80350056004c1a58a670a4e04048aa88a5263e4ab447a86a30ad6072a111c36d0455076e11181db006a00ac18a854a83b7004c111877b006a00ac1568527085a076a111c19b006a004c15683570a4e0e6c8aa88a5263e4ab447a815506d2047401a801303970d5c3738185065e08ac77583f2833700d4373819b19ce088c1529297013a0c7418681ca844700d40cd83150356149c01580130a52088c35a89dd13f6190c21689f48447066c01a801300560c541bc8c2903b730ec1bb8bba825b45541b38ce7028215b409684a483970b24096419b806a066c1a89198833700d40158013034e152c5308a4f0446459c5128a6914ca190c52f93a7229a28cc0518603039643e4213403585ce0b840158013055a0b4c61481ab069212a4286802b006a142c18c886d0e9a124426384e7033612043608be6833704d409d819b03b62f7a248c02b063221c43ea84a90a1a14b218cd1b517cd0b4e15682d3005606ac4fc82498a0a40648f1837906ce0684054898304923b9c2be88c685a706ac01582e109621434009850905a6124427484a90a160c6460d8be911da1b042a48bbd237e3092285c9e7236a23b409d86c110da27743a691bf1fea27d218cc4eb0a1a226429591b506322c7a274c77b18562f8444c833d182e2ca48f79005039512466138be5236a23b409d86c110da2ee43a691bf1fea3082169c509035600ac17084b10a1a004c1698c2b13f612a41bc81a118364cf44a88b8085a7124401582e10a1206ac258850b095227e4275850d0a52068429582d309d22aac5ba83350c060a547f3452b89d61a72285c4b10a1a004c294877b0712068459487b3242e2de2248c01300560b8428481ab096214a46138c3713ee13ac1bc838906ce068460c8c21165a2df43218f59177221ac18682a50922217436d4509834e00ac17084b10a1a))) (q (q (ReplayFast.packedGroup 6 0x1d7e6b584a887ef03c4057834907ee062208ec3490ebe44e40cf811d002a0cbc26a81888ebf0d2426784db2096062204ec09d252d1a6e09c875e838f0cbc34d81c7016e4c52375c6e90c021baa440c3d3008a4482009c0132615169e00985a680eb004c03a467d802619f2069c01301a521fe0098a7690fb004c617487b80264ca243cc01313d121a600989d290cf004c58648658026291242cc0131749214e0098a1090a3004c6194843802630c2420c01316d520fe0098be2905b004c600481d8026281a40bc013183d20560098b909027004c6364811802631ba400c01318f11ffe0098a628ff7004c52b47f1802629423f3c013162d1f960098bb68fbf004c4f047db80262f3a3eac01317a11f3e00989c48f87004c59047bf80262d323ddc01314711ed60098b348f47004c59547a180262d223ccc01316751e4e0098af08eff004c55d477580262aca3b9c013153d1d7e0098a288ea3004c57c474f80262bea3a3c01315d11cce0098ad68e5f004c4db472d80263152395c01318a11ca60098c408e3b004c5f7470d80262b7a378c01313f91bae0098b7a8dd3004c5d046db802631a2369c01319111b3e0098a6c8d97004c5df46c98026314a363c01315051b0e0098a848d6b004c64646ab8026324a353c01314291a8e0098ba68d3b004c5a7438b801a00641c5818a8d331a641058211194d1a6665a82091a1119ce8db87428ce3147c29d89230a7119367ea881b1fad185e25b89428bfb0b1c196c32d050113ae37486eb036d06ae00981ab16d50dde27583768a93004c59f8b0d25f62d3a296c0711bf514ae27a85fc88cb0dfc95486fb08c914a60098b17169a484c59d44059d4e064471443779b2a03e470942c9880a0ddc68882c88353004c0d4432780260c9a286c013181d13ae08280fd1a9113a63ed9288898f3d6c0828dc4895b004c5ff44a980262bda200c01316950da60098a80862b004c5e641ab802630045f7871717c506a69cb8a12834f004c5d1419b80264d82080c01318d5038e0098a1281c3004c62b40b18026323a01acc91002702c408081a90336100401a81ab1fb6004c4f28101006a140c0c481230356069c20081a901c614ac3bd80e10c2e23b433989ec84d701cc2e4419b816210040d580e30a561dec254861713ae100427581a9062a2802071c401110102c60d580b10ce206a49eb819a8163185c33881a906d21a64295877b01621a7400980e313c623b44f540e3895206a44f686c111da115c4ef84c701c502c61b4852b0ef60d2492486b7203204040d485291fe21a7400984e904d64d5401a80b10d8e159c8088983097e213c08c826f060235ac35d89b50a9226ca135c1a90d3a004c29583691fe2406408084ad219a1a8c060923f018e275c1a0864d117a21bc438879704d626e44b789c684d714340d4826b0a5a270a351c1a903351a760d48fdb03351a661b4887c895b0d1435b90190dca40444c184ad10291a4e50b863913ad185e0d584010c2d19ce4d486c7141119c62008a1c8ca71b0452d464fa09a19fa326c6411295192e31d8ae48c2f040450f4149823604ca080c1a9020222040d4819b19ce140c0a4915485a7087c1694401835204021bec8e5121d0b9e0c082e683531c94200861706fa0d841a481a9116d100630b837d0802251230bc1ab06fa100430b88888c93086c8dc44fd89fa287a264c06702a10df63928ee523ce13241be81a7035610044d446238e4a1f7a0c3d0fb232e061a30bd3d70069151e0f98af485730cc40df8309057110062008369a44a0da401a440188021f3c39291ac8803459c20044c38176130c032811489cf21641ad435786ae151c52341c98dce0d541af92d7039209f431184e70f31115e28984568713474c1c443398e5a41da132c33904c90f0630b83c08c8f4ea4972437789420dda1afc0b706bd00ae0158b5c8933133c24c463192324512219c637086518ae87d9055022915f630289028a8f0d5c4ae42398a8e232411c8dd28a8f3bec2a38f568a03082c1048db689c3180c61f44a386862352225c351060106ce0d98a5c882b39e47a384751e810b7e7508faf08ea3e7a121c04b022907ae4a586410c6e2752071c6370e190386251841480270ac4009857d01c215143ba40e18562004c2be80e30a4e339c8aa87c301c214ac270856b030a466c45940e38afa0ac400983470a5246fc29593550ef607ac85d93a9097e18ac0d5819b0ab2140c121801901c6112c0c4849d264a0b042fc8d6b0c6a26f44d882cb136907ae2be852b0562004c9aa91bf0a524ea425f81eb0e864cac6e381ab033605ac0af85591cc23aac03982c1123e26ea0f5d1bf0a5614a425f93a90562004c9aa86e50d6e492480c8127093a0b7c0aa88b300e614044b881ab03d518ae18690ba8c332534598460f88a60b8a2fcc06d26950aa614a89c881b31b9c1aa92d7105a087c05e80ad06be094447c82a9005102b611280d907d602b405042a981ba0aa22fbc64f0d961872280c5510aa614022e5cfd90ca11706300921c88db134490141f588da07d41e087fa844f089c14045ad9d2e11ec7ca444b8c92112a2a5c06901110d7e10f925c8027004c1af42e785ce11e21afc35f0a9600d21afd1670696069c2be872506be222a2bec19b0a9748944404101a44a040225ec6030d490d5e1ab86410c76) (ReplayFast.packedGroup 6 0x2a8c56d44338c06180454b442d986a2a843038afe825b12a40968000884f0d3428444118bde496432d43fd80ea038a1fbc6210c210fb614a828b0ee90f760c7811c8747004c7e341679d0e366c0b38f7086e32b848c98a2a86d7000420893951af10cde19b93ad077e0ed47cb43678c72192a1a9cab515c21904580434189a241f219fc721120a4482195c3cf0bc90c7623984751d650c4e28d894885ff0cfc28c80cf0326190497e42ab971618dc5d84291a1ca1d6c17f426b894a2112134c0cf208a11e2055c4d30bad028611080ab01420fb449241ed8e7e1bba0f4c075016106ae0768fc683430a3c1458772833718e426541978a421ae20aac4f91209051e3df80750f9d050e3938642825f14743a08752825b10040df8314823b00541b441078aa24d1207bd0430b95039630c80e50c0a1382072c97b1871036e4b18a330c0629a2066c70114c9030e09c813b14b10276301842680570c14151869f0df1005600a83490a4a067c0a1931f228a00ac252856d22fe0452015c02b0b42038a04ace4102d63642015c0f106920054292931f06160054015836b01fd00ae1a480150a4a067c078802b0f7a02747728725012a13348a2842d263e16bc0a585a1030a436c02580c3080212a403d82931a9e111c6c440c3818615748b683730951030e254807b0d7a36546b982750416372a04ec349002a14940cf842d228a133489a92eb0309025600a8525085a16bc26685a10f32205c40991a90e5100ae00a83490a4a067c45180fe802b030c04e80150ef61684066802b10f221a437886c10c821c4c165886d103a1eb48df80950fbd00ae0668349018600543bd809d01ca4ab49598507026a1684772872501ee036c015884081ef03341a480c3002a1dec04e80e5255a4acc28381350b421c7436088ed236a1b2c43691bf0e9a3fd439440db9dca1c9406680db013a00543bd85a10c8241ec3e188ed05961f9c8df812c81c30b040c340cd81ca0d240618015013a4ab4959819701b6168429386a70d3a1a8c14480e1019a382a072c0c3013a00543bd83490b42213c0cf9155099e062c86e80e500de03dc08e882d0276041a08ec5a10186036c07b8ee50e4a027408e871d108241ec3e1411d823a00543bd813b01ee0d240cf850701b6168436088ed236a21b43a68ff5025a46fc365907b0fcd04b63cc907b0e51047600a877b02760d240cf850722aa030c2d086a300571b0447691b5005621b48df874d1fea2052083c5a70e9e01ec6ac40f78692455404e80150b4221e41ff80f681b702741a480db11ea02fc47f819e81b700543bd8fdb018602741a485a101b6041c8aa80e506c2066c36a8725034206ac09d80f7020a3592083c349013a036c05780150ef6030c2d081070ba201b41fb87f708ce047440e8245094e07a4185872f097e35aa083c349013a036c05780151fb6030c2d0913919ce133c0c4812d1dca1c940d580f70336221a07bc0c3013a00543bd85a10de221a408386a70c8246fc09740c3813a0d24061821f01b602fc057811d093a1fdc25d826a818702741a480c301b7223c0c540c3813a00543bd85a10186011c06d91bf024e127407b8155255a17e42cf863510f21a9c097c2cb1039041e43c87df11da1a9a06dc7bd013a0c3a061c09d002a06241fe85031165027600a83490b42027442783fd033e133c0c58047012e041c9bd80c3025e1bfc25d9355097e047409390fb04de19f435986bd0ad2036a061c015013a0d240cf84cf031645542d080e3028e030c1b08725006a210c3648717034d06866cb815f1d09051e2d08015013a45541a483610e4a00d40718401034e41ec3644107869202748aa80150b42051c7ed81a106c21c9408386b50e561ba43d0907b10a5041e1a4809d033e45542d081a10026051c7ed8507109e031c00a8725020e1a9c3e783a310d1041e39285a1002a02748aa884f018e0d240cf8507028e3f6c0d08013099e062c04b80e900de0bec05183fd02460b440f687e70d3a1ed4433854905220d04453826910d621bc1b8843306260c7c3d287610ae616940838177100e0ad20f6c7250b4202748aa8035052e02744278349033e06848aa85a10026141c063832b034d06860a38fdb013a213c1a4819f099e062c04b83fd008e00542d086ff09764d5408e812704de43ec25f86470ebd051e04e884f0692067c267818b012e0ff4023801525764cdc0a384bb043e04720a3c5a122aa03b400980d79b76057c74e409d8692051c04e9139099e136c0c58189008e159c04c84e7065d02760a081470fba16843568397013a06143fb911701ad037e1ee817702da355a06bc4bf0c8e2314186867d0d6637140b58e5e813b051c1cb86ad0b4217440c584d501be035c04e856a81bf0c3425f86470cfa1acc7d640d78c8e12fc870867d0d66010406b40db898e1cba06bcdc502ee3df200ac1a101ae005442740d7802a0d4c89c4015802a226406f80b50152129408e8eeb0456036c1cb85a1097e191c9a792a1110500561a481850316133c89c819f01ae23d400a41a1869206840c2818b099e44e40cf8625037106861b381a1069202d42b680b90152159c18e811d055608ac2b1855b0da207b2441c5a103361b547d741ab835621e22cfc59f0ace351c44185270b42066c267818b0ba2221e36a93cc91070d2489c8015033d)) (q (ReplayFast.packedGroup 6 0x68c0d291b701b727940988a08819b036c06642ab86da1cb2126c67f1222285a125c53d067d01de2e280770a3a0ea20f5c24b0c5906ee0f5894b0c76276a0a8c06705c9043603393071016054205bc06d0a9d013602680b7021900460088019011d066e0dd824c82fb24f40cd82aa82cb0f740be8164888f17142dc835e886f0d5c09c87068867007c00c80ee864701d439f8362816f02dc4258322886301d41f0c73f0a750b2616483e1053d108e1ea85e487e736ec0b58e5687bf362c0b58e3c87bb36d40b48d5c86ab01d41aa43db891a1cfc5aa419387b619bc0c943db9d02198c73e42798e4a46b413c439187220a7a13cc65d0e4a4e5c071807504f202c21cbc15d0c9d0e4e27e8a0e831f063c23f811c86eb12b418283148103020414f433787be0cdc14f435f87b60e4c14f435587ba40bc071433986ea0a7a18fc42f09010c0630f8684853f00544f842758a3e1ce43a94273827204dc56140ad85e201cc056916c844f0fbc2fa8226815b02b4180827505e201cc9a885c50b860cdc00a814f023e125428e850c815b0c041788073015a0a7c2678525206e0622056c2f100e60c0440f811f029e0c7c1788073023e053c180843120ce154440f87cb04ea237c41782730a9602b41c6431f8a8a0242180c2f105cf00540a9427b8112024403583d683bf3d6438641c9a112421a0d6c6eb10b104665e181c90e4a04645e38bd90cfa13e400a91bb0a72486c4498b610a0e1f6421781ad02720b9c5dd41c982322f6433e8741002a224c8db903509f246ec41892d3008e486c5e18b6101de43843ec80cf1be9046608c89e5002a071e0d28892823300544498bd317b219f48d791d3244a2f6c08c872703bd06b633e847f11260694912885e81b32f4c64a869f18e102861af86e706aa4b5c13e821f039203640d680a104f6071a144c1d903d3068c3d792f2814b1b4c18080b103d21b4c03a80e3096a143c8dd93d71dca1eec3f887fb0ffe219410e8289014a0cc491c92910d6e0a8c18285fb0d2e048c3c741e983d20c7a193c13709590c7e0d280e286031cf405842f382c639fa16dc0d10a290ae664b91c3180509ee999811284df3f0411dcfc50cc23d420cec19d1605064e3338eae82672a3c3938a8c81a30d1c1ff826f235e0342094c55527d503965158b0115d613a457f40d584f614fc13f40d184de40d405191b702460d1c1ad83031236489422d8c15233603440948c9481a3246c1a3826f182a116c912862f23362fdc06a91b101a21aec11d813301ca0b6c0c940d584de0d1c60a91b101a21aec8cd87e105722f4c529922512362fdc8d780d505b6039215cc45b04dd0ad627585f284df09bc0f480d10d760d1c9128361123600d408e8725251221ac42e88430567487c20042838fce487c3f2427986721b4a137d1bb01a21b340f4807523361cdc38a90bb05e6009c13f80dd244a0a0c1cb887d17a6200422686da84831b4c254829508010166465805903fa2302068c24100ea03440584241868e3054068824108b63252120c0d1068e30548cd823b96062f6432e922512362fdc61d862f0afa2d520dfcbd3145606fc51d419d95da1a7c55f40d1847646ec3a08725106a46c437684470606466c48d9035244a2fdc339862f0146048c08c8129026603440724193a70a2b6413c8b2e81cb18bc5ed8b0501ca240c5ab413394a628b451e80db120504a608c8bd3186a2bf45a88607243e10cc43088630f4e1e4415a831f04810466199819c81a30d0c28d8447069a466c11d883523761c943a09225206a02d4376891b0c5e19cc0ef8133018e04a413e91170ba20c9c08c885b06021da47f1826f03264834166815f166e03446534133a33608ec41a91bb0e4a1d0481a80b50dda19cc48d8bf7244a044c099889d00ce1272099c1df024620d41a690e10266109c08c81e52306000432886490565077e3768bc303be2eec31b83f285670d0c0c086df064e216c4308fe3000e1e9c90682b315c60ae459b4327a70a484c61142e58abe023a11dd1bb233608ec141c65d0dda246c9128bf710fa18bc2008315120612a211dc6d30e4a1bb48cd8283026a1274172891b17ee227433e86b308020c5425481bf1bfe057c0ac8d7305721d8c3d3823b0de50b962238135018e109c17281e5093a15348cd834d12362fdc44e867d0d66119c21b85fd064e058c2114327818e13142ee811307960f442cd867703220c9c3678ee9084a3c0a233c6b30cfa191c25f842383220c9c77e4283888e1bb48cd80150506031c2118467093a227433e86b30c8e12fc75344679236466c5fb82f104fe19e408980671cd2227433e86b30c8e12fc2ef8e5f0efe04943a34423818e108c0a681450ada0442211c4471236466c5fb9225018e1bb41a6849d084e22740f282e50cfa1acc66b8e6d086e3a0c28585fd1d6e119c3b9870d0e6608cc21191a488cf08241058d631d6245fc2ee808e8507459c8cd8467093a1bb448d922517ee227401a867d05051276223919b245a037421342838dda127420082830fca06fc399449d9bca39b406e83970d650a0e37686072442216c3b488e9064e39ac6f28e6d01ba0e5c1414467a2ce00d448d87252336047491286ed11d21dac3b8885d10e21c4431a85f9113a19f429486f5243e13bc40b4447869a0d6a219cbd3037e2d42216c42d0866) (ReplayFast.packedGroup 6 0x21cc9af85c8889f02ec31981da87cb068c6c542398472155c59741af80c606ba175c5050c361c22172c4a7141109a62ff8fca8377038c8d78a1f1402113c2468137037627e41f282e504d2275a172c0e3206a028c22d8347142e0b941758a1c891b00544d441bb8376280407191af1176287a0ddc0e3235e116c845413d837604f2185c20908590196032830a89030d7c47b833683d7164c0f5425784ae3ea2179c2f31ead01560fe805522e21e7a23fc67f12221b4a23dc0310412020a23ccf871f660c1c7cc441d8da6100430180b0813f13d4036809f012e10721b6d0c32092107218ec31d1f0636a419f8f7e863b0db414f831d1f290db66d883051b690a2e1458f86866336446a18d5b03220332191c55105590a2e7cc831d1b7101d674d815f1b7100ae27c91a3235e11e432e922503160054051828b064600ac8df919b190a320c19a87b30e4e1fa453d80cf00e90c8e5a38b33165228dc5a282eb85d646f43be428b89f206248d1873f18120024191858f0c5a158c36c853a805711e4912865d235e13e48d1862f005603b43838c830f663d941458b9a805713e48d18479244a00ac0c48123002a0b6c85d91bb01a20c0c3928c83066a2f243d987e90fb247f453d807589222fb2015c4f90312048c23c8015244a46bc6168c4f179629f4302836d06622e7c16d807501a2319c6438bfd09da00aa23ccc7d235e13e4642874123be0d8453d8345019e2fea23bcf6d1b360ebc7b9446782be3ab2230c4f905c111361d78dbc88770ebc6dc40b381662bd2215d161071e0452214c4cf09a2432c24a441f9fca3d62207c34b06b5100e7b98f6d060e3dba193c015064e0da2157c563055e4bb21f3c36f0225016602c87590e910f7636e84c3037903ee6df80fb1ea10f6e44981a510bd0efe1cd83911b650b7e16f85ad08ee11cc7484317877e0c5c23b847b1c310c5e18b8dea877f386c71584751be503960728bd2816702cc562437f88c20e52112c1171ace01cc178926d2456415c0148225112101b607580e900da4f8a16bc1010672210a16ac00d2241098e41e87830225096e13182d504be096c73a42d59bce09746f842639cde3a041318de8857f05e40b18d6484f709ec16442aba0ca3394933902684f3069408e42579f320c147c3419983321a72123c85105561b1a0eed1090fde4aac1af41999eb21ed2012cfa703ba237c1eb8f951f4e168c19b865d004a3c842df80691e8e19ac7d485910b561a1c0cc824711420002123c5910af24bfc4129051218a00dc6ef8413255e029c21e86ed0df61a847d6419984161c6400040259f4e00940ff8f46804b0f5c7ca8fa7004a06640eecfb10cde3d1a0ccc0631f4e168c12a81dd0f121f1c1ca84710cae208c692865d1e8e19ac7d485910bde1d747d7847b1d2e4bfc2bc857500023eb437d934d014e0dfc204840f057e10ec1238199069a054a012cf9500c63e9c2d18257004a000212bc8df07ae19742cc82571f6209e43d8853d0a65095e1eb8f951f4e19747a3866b1f5249cc12b907120ca0d6445442579f5e018c7d385a31ee215ec16b87870cae1ee441192ff0a8240ac07640258af2009441192fe835f11841d94025a106195c0d7865d0b620e541d98511077e3eac16a8fa703f215e438f918104aa03b47a3866f0cd6096c12b8fb10e2a3ebc35f802507ce17b43e9842a85ab0efc7d590830b620e541ed85b308e216c432b81af0cba1c7c8c082d104aa45dc32a82d50bd23ea42bf80250d7e1b5c7d743bf877e0f6e0f98f46877f018c2d486572106460431d83b2877b147428f864d1f5620647d743bb98fa0ec457a41b589e606d213ec27d0cbd0eae77e8f3103e63d6a041c3ab01050ee61d585d2876f0eac77643b5875642121cac3ab07290ece1d590b6853f0eec14f43b18b9a0a7a1d7c3bd053d0eb61dc829e80ff01fc14f439b89560a7a1aac3b7053d0cfe1da829e86770ecc14f431d87620a7a183c3af053d0c161d6829e83470efc14f4131834604c2134c51904d10bfe8f1840285d713c42e042e588520d5214ec58b110101d62288074852b13ac3574167907a4f54164416582ca059a144c4af053d03e670f80f91b6d09966068710845f09e436942038a2e1b3a0ddc2eb08ea11cc74241a3863a3a9423d8fd0827f08d42bf825b053a1e743cd88330cae080a09ece7705d611dc7a241319d263e8c23b8fa4819706ec50b40c9819224e451140c98192032c55640cf819e04f43bd40cfa35e13e48db91a3052a1c948dd922505a21b5428d86e1002a054c19d81370302048c0678265027e2dfc5888b8b07ca08bc0988b95034610bc3fe422f867604dc0c08b61054617ac18287ab045e3a1209fc6e1026e060409f8b3705122f0c182841e851304c46228ae3060e0a22132c51b1736312c99d8478819f1b045a18b9b189611e4067876f0f2e099457a4295a35e0b4436a801502a604dc14a91bb1d7a1b045cd82ff18950a5691284f923460b4400a8153026e1cfc3a082e50e821cfc91284f9234646bc14a42e5992a2d4461a839b18f90a5631782d10daa0b943608b4315ea30a414a86051cfd0b963178fc11d0a0f6c14a842c827b069423891b7027a46d4476886d0e9a068c06d413d8fc204f40d288fc827b04f4172407d80fa0a7a172c1a5235e287a09ec77b027a1db43a687ad1162)))) (q (q (q (ReplayFast.packedGroup 6 0x4c13c80e303b602a413c80b901c5004e05080a9000e005413c80e3001e005c00f8221033600144ac814f016203b40098007045e09e41fe8743064e3aea058c27901c6005c00f80a9001e066c110834b113e0d6a050c0a904f2038c050812c815309e41fe80b104f2038c0cc8127000e00541fe80d1244a18bc0548153028d02a613c83fd000e049c8dd874304f2038c9128127068e042c05480b5113a13fc24480dd044d02d613c80e3021602d405181270bee0ff400392250c5e0d1c1ad81990da610040c080d309ca060c0d68e41012a218c0ac81090f2239fc3f190670491034e0cc811d04f2038c1fe8007244a18bc7af8127068e0d6c00a818923a23d9c33e82e10582034c25480dd0002021411282110661042e13c80e3024e46ec9128185229a062c27281ad0d9213940cc810b039106b60cc8007045e06b437b41c990c61f048ff88428217042c16b41ad866a1002085c00709a6148c13c83fd0c5e049c07180d1023a042c0d6871508fd06b6268801504f2038c24c849f07960452085c01504f2038c88688cd022e09f4190810a8333001c13c83fd0839051e00a887f1d3504b61a383fd000e1faa093c401024e001c1f686d2824f069c13c80e3244a100400386d3002a0ff4123827901c6489420086c9066a001c11786d30c76200c421411d84f2038c08e812704f2038c08e85b901a24f740524127811a4afc089411d824e0474003801504f2038c096800504da010c2c6919b028e0d2c1ad88750bca421c98b82bb2256187404284d702a624cc197414784f204b42c68007045e0ff43f58347210e1d0c1d1412d824e001c13c80e307fa02e47ed8876824f049c08e918b000e005413c80e307fa1794042814702a640e481b8181025a1d0c1a58523262e162416789268303001c1204147823a0604093918b028e06640d0c279244a038a0ccc00704f20ff443e83271ce639ac0f984a8828f047400385e507aa0f4c1e68181024e09e41fe812d0e86051c43e82f2828f0d2c00385e5002a24d42b79317092e162443f92cd0c8e39ea096c007045e3d4a093c11d2316049c17d812c824f09e40718007273203441fe8743023a462c36980150bca0a9404383d307aa069c9b781a1024e39a4235867d0c8e0eac0f54127800e0724497411d895209e407181270332047400386d3051e051c6dc8147000e09e41fe80e310fa1aa4003827907fa06b20ccc127000e1b4c109820903fa06640ec86610002001c2c690871e4d07660a38f191d9244ac0b58e3a833309e4071811d823a0dca0c0c00704f20ff49a34127824e0dca0a3c00704f20ff44898ec6824f001c117827907fa049c100840f0e85049e89583de823b045405e92c2814b4eec089403583f63c7a011cf411ede081c1098215000236c44698f96800f001c392827901c600d44bb84a9000e051c2008725095a008c43d80a526d6069c8fb81d9050e3c12052c0070cba051c05284010e4a09e407184ad004618d408e91bb034e099c3ca885d24424894421411d800e10043928035023a0b040c2926725861a1208ec697028e001c256801506d21c9413c80e3006a04dc011818106c246ec99081a723ee049c0ec811d1cde4c640894181800e1c9414391bb034d04066b781fd1d9100d60a38623000d008e2548147000e12b400a8369026e09e407187250d061a04311803506c246ec19281a70fde0404088811304b6499c033814f206e008c78541018e4a0d841928623023a0404161802384f20ff40719225237e008c898411d895a188c392827901c646ec0d381d906c20c9400a8369026e0b044668e6f050e008c2004101a642499c0c24035a39a001e8b3801506d2051c32e80a5006a001c256813704f2038c9128843243e100448d870b034e031c364841f11d1001e0a384ad006a051c00391bf10c61f043c8885b1fc61da413c80e3244a197405286df023a210c0808711026e18d447480c70e1604440898401014602a419a86070302069c13f86c900d244dc212843f0ad639320c0c21d04be08fa003c85b0f523f8c3b48035028e197405286df06ea0474256831503020d0c388813706660a8c31a88e905ba001c0638261043646e40d34147a3360d141ff916704f2038c06881a706ca48945fb8315028e216c7f181df0fda06620efc1df0e9d051e0a3828305661e8c3f68732828f09e41fe87db0ea21fb40a34365a33609e407180d104f2038c00a80b90e1625cc1c5898485d74ed4121c04504850756007800d007e112207cc0f10ef60e6c8db81d5002a03c404885e50366370c260845d01f21e0c1af426982c2366a099c133150d07ae3bf85690e8e43840928e3e838f071c1bb41d580f606a600a81a51459064e24880f10352406424892390dfa00540788361068e03ac1a283631daa479c0f58505074e1adc0ea858f06ca117c81e86d911ee4df4969868d227a0bac28e82690ef6064c07880eb279a069415c928306ae0a5c7404365892214ea0f5c491247214141d3858f01e2005411693970a1e189c3099035236e46bc228836503d602bc1b18c151daa0d1403686fd07c209a6078845f207a1b648a592450d1a40ec28e80010ef60ea424e41938846064c0d283568327064c13480c31d71064e15c928303263aea24ec0ed034a4a0c1ab8e8f1d2a37c473a86591d01124639f8278891b) (ReplayFast.packedGroup 6 0x3e402281db070a054401582f903be087419881b51cd206640ec883d02520b7a0edc0bb01f2002c022822283af06f40d0415181f2002c1038227075103e608a800b0486010411883370176215a020c1df029e4582005c1510bca002c12782c8801703e4164800b02a23d1c70e8fa7021245f40d083411f56000c33285571869002e0ed823900823e0c1bc80f90016075c06383a70cae208c7a38fa703fe16942bb85bd28063eaa020c0c70226010412b816f1c91095e020824f060a05bc8208e4c849f01040b7825680830104127828501f1093e820816327c23a2c1828e908473031c11c824f04e23c741d683051e46410478f42719e3a0a7c6bc424f849e044a12bce49075a394a127c99910a908e646b80f903b717940a8c1db034219ec0c0801b0462081c18e802b073605420edc0f903b608c60cc820704c5076e0d082c901f201ac0a78003072d054605593b3034219e4820815104724764088415182a2091c8c54151821200fc1c58257011e01a413f8e07000208d40a881f31e4105461238a90821b121408f810c8293093c015824f034207ac0ed814914e2052412781a103d60cbc09c8c5f27321b545f886c1049e06840f581db02a23a820a4c24f034207ac0ed815104c60e440a481391d2105260d081eb0722093c0ed815123760cbc13191bf06c20d145478a490292294c9418a5b199e09c20a8d1bb06de054408941db839206840cd81df0981055622f913b0d664b4c37281552472080c92483ef016906c608684a5099106267348d47008205061a781410361059e1ed8e52800706f400140539b9611346d740179e820c1c79e400f9f3e3ee41838f8a80071794001820302ce005c0c1872500a602441af93ab1052114c00783a282cf091c0d6862e802f000c10181830e4a014c0ed83a1208e156c00b83ef02ce0e940c441db8e4a014c001818303b6005c91d848283b7000c10181830e4a014c81f855b046210e445a41678982000e0b385e503b6000c0f7c0910591059e0ed809102cd076e00181ef0cf6076c07c82ad048e49620f7c003028e0e1c15680f88007000c2c881ef11b6059c0d6890d0c5d059e33d816687bf05b47284167866e0b240b393aa86cf0d9c1a943db9c9a0c1c72443a79f4e3d1c70e88391e410e1e33d85e485f31a5417c838f070e154494083368117081c0ef808a81f30e9c07c438b87163d1a0c2c14f0832105c33d84d90309059e113893102cd0ef60be8e2c8757081c0cc833107ae08842f3849487530b741c742538f16285a11cc25304710e9e1d38f85060a3e5a1d3c0f906760eb47bf4101820208240f98d7e80430df401043a3a476138a1c5cf41060a3cf207ccf831f2a0c1c7d3400781f2001a04fc09f000d00ae0158006871311840034377877a001a155c2ab000d0dd62ea8006836b06d400343699ba2001a036c06d000d01de03b800686cb185c00340cf819e001a097c12f000d0436086800686330c64003427584ea001a1a8c885000d0a4614880068697486c003401b8036001a135c26b000d0d062ec80068497092c00343318682001a055c0ab000d065e0cb800683db07b4003432f8ce2001a194c947000d0c9e46e8006862b14ac0034313888a001a17fc537000d0bce398800685df116c00342dda41e001a16bc905000d0b3e48e8006856f20d4003425984b2001a159c7b1000d0abe3a98006854718f40034287a7c6001a004c009000d0a0e60a800684fb4a4c00342799d86001a133cc09000d09865da800684bf1cd4003425ba06a001a127d1ab000d09268d78006848f474c0034241901a001a11fc809000d08be3a28006844f1c840034225a28e001a110c53d000d0876864800684371ae40034215880e001a109d027000d081e28e8006840714bc00342018966001a0f5c4b9000d078e25b800683bf13cc00341db8e76001a0ecc51f000d07262908006837b1d0400341ad8e7e001a0d3c739000d068629d8006833714e400341998a6a001a0c2c533000d060e2988006830313e4003415589ee001a0a7c4f5000d052600391d31479051e11891e3122504b62968112824f4d4c853847a823b183c903410ba1de393207bd27b04fd038e00384f50b6603da069c609000d02fe1aa8dbe8173001c2e8811702aa043205ac4e3074a052200ec00700a61c9400e40b19d163a441838e98815f01ac6fd40a9a36e001a053c03d2231028601e8585076d01363fc8006803f001c10f91b7068e46bc22d90bb1fb63054009801f2712401c0538b65049d007e003845b068e30547ed821f00261fcc81a80bf015e42ec8e991b705de152c0f182cd245606f41ed91ca80270c3c85d400784f2001c00f812c800f069c00f8007045e1b4c00a827907fa004c36386ab0342214415b872c8027068400f80a9000e08bc369827901c601341c493a700260ccc0508313105a213440840a1800e08bc41f884d102d004e00f80070026013411786d30fca1f5415b86ca809b007c00a8013000e1b4c36187f10ffe0ccc1018948803f007c1a880130152005413c80e307fa02e4068835b030a069c4b9838b274e474419480a10d9a24bc402844b009a4382050c27907fa004c33e80070da6005487784bf0c8e3d6c753828f0d361e4a00fc013069602a4003801504f2038c05c9225030a4e9c15792d305fe076a009c0a1002a)) (q (ReplayFast.packedGroup 6 0x2ac03b8219055601ac1e3831527390036347805901ce4e0410c80e72702016400c81cd00920454006815d0316072c9d0828727ea01fa0e5c15d042a1a3c13e81cb1a8223cc12980810762363c6e482990d2507367ed81cc847b06f418041cd81ce07340f7c2c10151039e91280590d1e02441b5407f801607ba02cc5b70bc61634820868f06e500668c382570d1e053c00c800b00b2099c20581148033095c3478019081201fc2a18011047a097c131407f8d1e095c02c814f1ace173c133825f010235b200cc2570d1e0064126807f120100663478257003216641b5401982ba003400c875b040e1a3c12b80592242039c27d42678022120c26042639e4607f4480425f847a085c480423d847a3d2212bc06b04ad097634c800084af0f1c8b5420d84ae4f4c000820d041e363a12bc00104ae367c1058d8684af08249b840c181823b1c9008106847f030c11f424f87b20c72032c0650483042412d423f8daa0ae46b2423d87ca3d1a11cc221043908c67a48f4d0cc63d4a111c37d062d084682a81f9937607de3f689e483e30df470841e984820c0c0de815b1dca09248dd8c4b14e20d8462f8b8b027206941a28a0117e21b540a981490d823a1462281e904ba0b2a0efc0f9034a194a0edc32506b907561c7808b8402022a0e1c3d505b906e6260800a833f02a42e88112820b4a0c3c040c99aba01ec08280c91bd1062e0de868282b706040de834a829b14046c582111e91051e0b084768187030c5fc813714f10516015877a8233056c08c4141869e05040cf412b8692054a073c3e907d606dc1cf8028819f077c095843481833b1c4899245001101be0a385e0809f054c174839301963ae2025c06f01cd010600880cf00820404103814d028a013c0c0801d0d8a012c11f404fa266137c027856b0182062a025c04b081644842aa89148317481c8964041820201040bfc1810695010602081830315040600884c081ff03fc1264041819e0044020804b22c2102c89085550e06007424582370392054a067c1db22fe446a03ecd5d1d320ebc7454011838607ac008809100fa0d7c003820103d6069c148407d800e07ac0ef825f0bc9001e10081eb00fa06948df8101000d01f60ea8015037208040088a0f0a2601f425089bb135204e41a191bf019e02a44f289ed02460c241a2817f0eca3f8c1ff870e837300440f581b883b74fd41af41d58022287a03ec1eb0022080403e81d5141e13f44dd8a1f237e00541008011141e12844d489e502720c2405483450246117c0bf80090eca28747f182f3002200544d48a170e4e483450041d5802208043bd81db040207ac3608015034a075452d41db8022005407c41d5868a0bcc00341c388ba02a20dcc081137501f6040807d137506d6076881b084d061e21b8fb4802306d4008409b8402098a008c20103d6098c008401782260444035883a802307ac0a480030402077c04d81b90bca005c23c835f0022075411e808f22360424034826b0162070c7c28f971c3e3c8c2cb91bf048e061c00041c3877604e40d941b9837a052204dc1eb048608f400e81df0206114c1c285530136138a0dac1df127e0fac1ee41a3848644820b9c1810335056e334866d1e9104667a5866f1f6501d625081eb03c601d4066808707aa0f440ad82670d6604647db866b1e9d0466488863500f2067408c8309002a092444981730e4a068c30086030d3e308c8558b3c8347326c6418c750e2204e4092876710d905ce488865d23761c6c87681d31281056e06683d502b606f4342415b97a6056c1848afc82b707ac0f1826701b21acc7bb830f068a0d842508725034e04fa0aac03100010336080807503c6045408981550152011c0dc81810056091c05d8015030e056c13380cd027239e20adc00104ce0c2a0aac0a902260454080807503c607ac02381b9030200ac12380bb002a056c0aa8d0301b2033409c8d6282b7362c657866d0cc237046dd8203118602d2018c03103861de423d4101837a211c120409582d605dc7214075812a01d206fd1bb07cd025613381eb07aa3d2c7d986b31f7e06741058001048e18aa03ac26703d61acc08a81131b7205cc03a80df012a04040ad8217033901d608a804721c201d20b9c16b02be399c75a804721c104060f58db904ce1acc0808fbe82b7119c2e8816b1cc50406089811503d6099c9ba819d061e03449dd81011e1a07dc000413f98fa31c464a8c97085e190c22b8bd32336300a05fc15b1b720cfc7d480bf051604fc0f8816b1ca9056e05f8f98827f02fc6dc8fb306aa3e6207cca1f034a2a3a05fc0f9017e10ec7d940f9a24601d205fc0f91f6602fc9ea904d001a089c9da40bf81f23e4c89180be81f336e47c3813f02e603e422e8e5502b64fd474d4173891e01d209fc1a31f5103e682383a10aa20b5205fce8d02be36aa007c00f01f23ebc05f804502e6481c7e0838f07e2150c7dc8001027e428c711413f920e3ca40fc8f5101fa19ac09f417388ba396c05f8159008a446c75040bf9f7202fc7cf41038406052207cc0f902063ee419d8f9e820703e408180f90942002c03588fb21b205bc73283ad1c95040e7dc81a31b7d03e608181b501f1040e0da8dbf0942002c1cd807d067e05cc14f8a0f1c9e3e0412c8102836b12840a8c00b012103e689182be802f005c7a4400b8016) (ReplayFast.packedGroup 6 0x78c024838100220164034806d015201cc11282b7028a18cc7ed804b20ca0834941804f061e0af41a382b503ce1562027c0ed0192013a039c3452336053c22a825b02360d84205820309c501b60a9807305ee0bc4877820d20e207b4970406980220724143827d0e061164171823701fd016600c8009007e0e041b5821920ca2d949654005800a0972024c019125501160e48140807f002400880190a86009e0a680008013002402c812f020100262f281e30656009c00c8009054a089415b8ed1008a0dcc22381dd22de4afc76385f904fa1dec941803f072601ec6ae403f84de00fc6b2404580120a9401380190226010e95f83728013179400880190962002402180c100e9010e00884b100123f6c9a3832b004e00240088019029e0054054883106da071c0fb89c8804f0124022858d00d2421c45c832b00920064933807f022a084c1f580190086009c03680f3142e0a3c4eb407fa4ce163403485e10b6a17940f188b9009200640e781d1020e023c021807f056e0a941a8803f11ea08fa047c019022901a60248019029e016405f81010cf60d2a024c5fb0b1a0064047832b0bca178445c908700d210640f185b500924dd4961823b017a0adc1528027072605f46c9408f802201642a184192586091494c4059879e0162034c58d00320cac2f285e11172421c20c81e30b6a4dd496182b7054a009c05e82b9013e00fc50b80fb1a9501262c6865d0cc222e48438dbb03fa3c9a022c58d000a006405f81e3079e016420c88b9210e21d49ba92c31f82091405e82150086011414c8959072501160f189590571010e021803f00861974022806900923d2a034c01911a1012600c800d00924194927835f1d8e00240834049a4ce00647a4832b1d9e084c1f582152402009c03d806d019609f40f840458086081478340438032362a01fc07b142d006600a803f0032011402f8043031606f438d823d078246144a040438092016201fc045003200340218069007e017c1eb814f03320acc12d8413122102262538c7080d300440228089003201a47f993690992089417d8827015101a601f808926d2010c047809100d21f72048c911001a171c30a80e2811f00640a78090807f022400c90ff008600340a78a1704a603d401f854b011e024613080ec811f387c705828d03fe2e243488e0281130064227407780ea24448cd82b90186019e0a98ea080bf04040a840438bca01241ea834100860f5400c8045001a1d8c43a80bb26d21dec264822280870f54024804280b3176c2ee8058808b011400c81e3089e0242022c20705b9006602f8045001a00641a38077011e02442a58089266e0f441c080e70b9209fc03381d10ac2035424d8001041604c43fa8a0e811f01dc02f800d0032005413a82db01a20bbc1239065011e0f441b28153044a000410581310055023e022808e80ef017c022807704ea0b6c17780e9011f44840479007250d03a602f807701a2005400683d106ca054c112813d005501de1a3805f008a0034048854b01124cdc1e8838101ce09fc033856101aa126c09e877a80bf019403b80e7244a003400c83d703c6017c07e80e9041600049ce9185250e092480340fd868e087c43993331de61592074d36904fa132403f8a17052603f43fa8a3b027237ba02fc0770032039c02f8f4881cf06f40fa405f868e003400c807707ae078c912805f05424da413e84c901ce4a1c13f828110e64e742378ef301d24d346ba80f504222722074c215035a00241fb823103b6413c0f282b901863a12073c3470506003400c807707ae078c912805f01ce0adc2b085930002083c4a091951e6d039e246901280bf4da413e84c9068e053c20c877b007e3bcc2a592870b920bbc12480a906b606d4070928300be0002071d3b1128101de912809080330064024c3d3053a0244014c011001500660148019009209fc04685b9069a0cb2024c14f0ec6106410984d903860e1c0cd4029829e161c49a84190ec600a4034827f009220840cd40498b0e24d41ea85dd04f2069c0714029807e070c0474019858e1584071400d801a00641e182570052012403b80e680330034014804900ee0064074834107960daa074c365204101de2db83c51d8e1062024c029001a01241e283c903090126074800c8053012400c800d024200a40068049003201dc090c3c7079600fc05d827a81d3459c0c581bd0b7a07d448540e7803201de16e807706d501fe14c82a880b3053c02c4049801a0f142db814f009201660db8fd90c1a1782024c3c9078a010e2c3893505b900a60f1902106d50066014800d00fe00648328909259500a6006807f003201642a88399073a2d940149267042613741f580490592010c044918506424de419382a7024222a41768152809315441cc839d0052499c10983eb0b8a16f40a783cb009206349144049a4ce084c1f59201004e03a46a0827d06f900a65b28419276615bc02483eb03a6074401482bb0e460484055c2ed02550166006805900fe00640a781b70b2624d40cc81e30f0a02ac81085c901cd02ae006814f00fe006402c81b70b2624d40cc81e30f0a0f2c88480ab01cf07bc91440ab8b26106402c80bd047a09f46a086551222094a02cc14f00b101fe0a785b7078a16340db805987d23f6493382128033003400c83cb03c6408410c401985ba))) (q (q (ReplayFast.packedGroup 6 0x85c16882f11bc23cac0168022805f002c0f5807901e204549579239033e39e474d8e99005e121c0b58e9f1e5e118c719403580f20d7c00581eb0d0a4abc08a402982ee057c7438079022604542e88094804745c438f402180160ac416282c10002124c0e285850b063edc1e78f88803300646d88113022a057c0b58e910ba2393200cc00b00320f547cb80211ede3d0401181ff1e3e003410181eb03c612843928d1d037a0c4c0d3813f04ee19947cd402380423dbc0058019001a080c0f581e300463a440ac8e4d0626069c01a91d11f3e3e7401480b2806b002c006801900463a440ac8e4d00423dbc10181eb03c60c4c0d391d10daa3e74014d19b0339008e005800d0032080c0f181890016021400c81eb1c9a2bb40928389157d00860058019001a080c0f1816d02c239340c48e908033002c7ca8019010e0cc406980230362045c0104023806a3e5200cc00b010a0e240118f9d0d16002c00c83d70b2a10c435840239f2a008c0148f6f061e0bd401ac1631d21008e0118f6f005305ec7ca402380323e5c7ca8575001602147a0863f1e3e438c0ff92ff104a208c82886571072385c0848ddd006e05bc00082c11c9900667ca800b001a0f4c7bf8023007e3c7c0148035003200043e4858d04da0b0c42482b11f3a01047cf81bd10e9010634493e4807f002c01cc08524aa034404640358046002c1e98f411e3e07cc014402380463dbc00583d3006a10c401f40359ede008c01c8f9500162bb40b482a3032e11ac7348e9080473dbc7a08023006900fe2c4800b001a45641e9803915da00fc2da8fdd11d61a2c33d80cf036e08a4190403f8016065c7ca808504b22bd40ba810b05bd00e60058f7f1f2a021421e84411f3a10c41c486b280533dfc7ca80391c9a00a421e84411f3a10c48e840298052000400583d7001a3dfc7a080a7045a08cc11a8ddd1f32042476785870cf601bc07b840d066223649a3814f08ca2aba01cc0290002002c1eb800d1efe3e547a081230886029c11982351bba3e640848ecf0b0e19ec03780f7066223648168aae8053002c1eb8f95225600860b78e4c80333d0400581f303f600047b7826d22560b0c7268f9d0076110c2c083b6802f002c089811104864f7495583d10aa2156c110819909b60b3404c82470455002e01f8173001606f42f2400b801600a402080210032005c05840198032005e00b806b05b100660ac8161001600640c180110042059c20181e10eae489412380e10006250423c8ebf037a10b2014c00b0082008403e802902be36dc0058041050e00fc189802100fa05640a3815f06be044c8be8011036604dc6c580d71aa6199460191d1061a0364029402980420d7c089917d031500860058021002210aa010c03f001600741218021023a02ec2364021804200fc0de82ae804300fc00e8039048600a40d182e3125600842aa80050aa6154400584c1007e0abc392814f0c62098418986511222446c24f86bb0bce466c072403f8016081c08181b88073002c04d83230345008601482ea803300340bf805e801b068400c83d5001a00fc01c8afd023200840244039849200fc01c8109034200341e881e307aa0d8c8dd827d01da012c933807500ee466c36a404b81da000410589411e9a077417884371cf101263378230807f25b40d0803907aa1a149338683010a00fc4a091bb100900fe01f800d034200e41ea868524ce00042bc868322ce19741b191bb0822242c11683610b3a0d141dc830f104a0ac40e0403f817600e60328110801b096c0d083d51e9206841ea8019001a046432e86671f6a00862f791bb0566422415783130c51003608481a107aa00348dd8021049203b41de4021a37606841ea8109001a383c0f191670d061a14485871b24ce16ec7048dfd1c5e07cc9cc80b2801b06841ea83cb1f2e01747a4800d01e246ec01091670d061a14485871b24ce16747918941101d0086084827d07aa078c04283710042465440f8805056e061c74c40219282499c1c48074801b06841ea8019001a3dca00cc1a10032021c0f1803900423894084847c804300e400c80c7022202e400c83d11f1a397401d80c707aa3eec2bb8f53007200840f18087010a04340d8816d1ef200fc3bb87c528120edc7e481250126124c000403f80ba168c32b908310720ecc795842511e2415c7e34039804200641e883d51d4600fc063810900c23d4c7dd8f8d1bc201242bb81590072397402683b50f9a1d2c93280010582012c03a404d8aee168c6988d3307f20fd41fd8fc300960004105823324ca029c3bb9051210620941d983950772199418f404b8b262d9201fcea300320f54427803f1ea63eec7128f2b12aa06440ff91bb144500fe00c83d503c63a8c0248085232a00fa024c1611ef100fe4278ea3007e46ec15b8437035500fe34182ef1009008600c83cb1f4100660a4817f0981003618191cc801336fc6da84731b610016002814f043a075c01f802100320014006824f070600240268049049e162c84c88bf02ca44ac1b9404982a60a9487080a8807f0d94010c009000a008410385e5037a09e2010c005001600640068081004207a41df877a80431794004c019000a003419b4005801a0064004835f009200fc1c08009003200140c780e7031606f411e80eb0d0a41942d58020800b00640048005007e) (ReplayFast.packedGroup 6 0x8c74b816f1c66002c73c800907ae3a64484800104162b8a00bc0090046006400580ad005e3d1c79085b100c60ecc3eb87c722ea20ac00b8fa703fe19147d5802520a5005e0178023001600846da8087006600d40d881171ca2002400c80ad1e42018c2d883b30fae45d43e890231e8e0f4c0558f83007600c40848017000207cc01440179f06024c00b826d11523eb42ab82fc80633d1c0888e1d0062494c371402f82de00ba01ac3310342002c16b80d30852069c98683aa805f00840178113022a17446a9402f8046002c043802f022e006c0d8402f8066002c01180ad0012006471e8e390b62018c1d987d1218a00bc0f981ff0002394c2c6809307a609b443a8e591c920ac40208e5a805f002c0048019004602b471c80630b620ecc3eb91751c7a00cc19881a1035e460432282d104aa395c8a080d315ba396a016c023004200dc0168d9b1ee200d4873402d804600840bd8db5006a0f7a004c023001200b401780379d0e05ec74b402f805a008c1988375001200640a2847502c23dc2016c009004600bc01a802d21ce3dc201ac22f0016021400d90ee805f00840048023006900b60bd83de802f462c832824e80130054011802d0662034c00b8001005e0024019803d01da00fc49d80ad05be1c1c01b8faa807f00cc57e800b00460024218802f006600f407683d7005a091c19880d3122243a4088836f005500f6011802d0662034c01180d102a600ae16f802a802f00bc016800b0046002419b800d010a237c1eb803320e22424049859920ca0aec110821d007a005c1ac80c4807b02f41988469106d005e83882bb20ca166430590690836094407682950a9e171c2198016805f008c194402d805a008c0048337232a002c006872511be0f5c0198019034e0cc401785e702520bd41ba402f805e0884125821d0daa466c06882f503a6250401b842508420d9c1ab835309462ada01bc1631d3900be803824b103500b60118009066e4654005800d0d761c9446f83d7006600640788f471f4e3c8403181a7005a3eac1bb900704420662016c1ff0cca1eda004c03300460064004802d001600340d38ed11f5610941208e1c805b002c0048087005a00042c6824703a100b6017800b001200340198039005a0bd40d3930c805b00cc004802f007200dc00583d3010e00640168f3d1ea219d42218441087a38f41bd8f4e805b00640178063001616c41ca87d722ea00240068033004607cc016864505a2069c1988ed101a602cc7e24039806e008c01c86bb09362bd40f990f2807300dc00c806300160f4c011803d007e3f7401c82d1005a07cc79e84411e9d00fe011849b0a8e3d4201ec063001616c41ca87d120460f4c01e80a11f1500f6031800b0b620e543e8902307a621d42b8803905a200b40f98f3d007a0eda01cc329261900de00583d300460064253847508e600dc16f84151d1621d40f98587014e08d474d4037894e11c4173800b010e021417a80451ea243bc26481f3023e0da4576402f805e00cc01180191e4200e401b847108e63ca417a930e8073058c73840378046051400dc207003500be00580390013008c0108db50012058c6ae402d8b620dfa004c023049e162c01980210032002c0568d790b62018c00481a1005a0dcc017839508e2054c47a8238805f018c6c587d722ea460432282551b76069c07640098032008401180ad1af2018c2d8824f00160b4417a802f00120dfa01acdb502f6366a019c1d70047008401180331aba00dc01a800b03d600fc0898115012e05646a98047008a466c41891bb01dd00fe01080230066357401b8035195e002c1018183022a05646a98047233601d405a840d0902161c12385f10cf618b201bc30304d100d66cd8d5d0016078c089803502b2354c18782c10086009a01ac2490daa02cc6df40338046002c0068033006a069c00581e30daa02cc7508273050e28b201ac033001602141c4800b07aa01d4187937902e100ce005800d04060c4c8cd81bd00ea091c912862e806300fc9ba40298b0a408c8289275076d008e00581e30046021c0d881170151008e0cf8114804301e408a819f0042008c014815f0032015c03c800b01e239e40b58e3300660f3c89580011e5e082401880351d36111c8c8403382be008c0b58e331cf201e408a80290032015c00580f11d32120410b80cd1d360b040aa402382be008c0bc8e96804700a40568079066e093c0108019004600b41b98f2f0b16002c07881bd034e044c4968875022a090c12580b30ba20fcc7a880551e5100b62c5800b00a2088410e82d702a5008e056807905a20bb417a802f00463cbc016912b1b9e00fc838402f85ea0bb4056858b06e641c4028912b00b64194017811f007e227c05b810e805f0c6496a80050719008601081a0804703c40118f2105363ca2010c02902be00640178033006e01e40898057004206541b04033805e00a40af801900ae00dc019402380ae002c0788022807f1c8c9614035801603c4041875520a239e47458e710062049c93c80551d360fc4116918f1d3900ce00581e300f2037c010c00b079e01e40788e791d1639c401a803300aa020c0b580d70eaa38cc76790510042033201bc02f00f246ec05240359cf207f4738402f8016078c014815f0032015c03c80f106be00d4772802f1d463d4c7dd8153033e)) (q (ReplayFast.packedGroup 5 0x24000800d001e285c50e8a090376050c4f24011800200344fc8011040228240dd86c506721acc42f8f888023001417f8001001a000c0088013017e022c50440138002002400689f9142e18041138a0a80230004004800d000627e450b80110c022872008c001001a27e419c8289017e07547c7400f8002092450f4007800a001c17f400d801a09d40008a010002005c4d48351143a287c007814b141e004c0088a090c86466c4f24017801200140008a17143e18dc009801706263f6c50e89c90c060cd435284ef0022282200bc0010032287a009c00505b900360068001029e098450f400f801200040098a16801b00240008a17001a0d4400780138e4e2872007c00113da0014000814f001e0b5c10d8a0f267e2822007c00104fa0a1c3828013231a1b541c98017001d004e00280010012007419e80c7029e285c00988d507c6138c2458330801b00647ed800c803300240008005142e1c9c1898a1c801b00044d480050626002400089c90e0a285c0058227143a422c50483350019002e00083930015005e00485e4800b00040048005003207240ec801b142e005c1a28a1f1352422c054825b0272028c0108725035a007c1328711143a129c172837d10d6036c8df82d30f1a26ec04e89c88043006c00c9399002d007e004800504063eaa00dc001034a002400281c903b22a1c07c8a710c6e06a414c8f4c800b0004054825b008e001415981d9200e006400b919b03a6007c4e4800103f100160008019040e07240ec800503be002a002c00105660d1c054835b04b606940ec9007201207248cd8a2d210e2d9400f800502ae009a00cc001040e1dea00bc001040e07240ec84fd0015004e0008a00801b13bc25e400b820a1b54033400985de00548b38001037a0d8c075815b028a0d841a280ab0daa4a0c1be8df303be13f2000c0010016060416b8019001100060008113022a025c00a800d01de01c4004400d8002034408980dd03020b840094001801600041e680088003000400580090796006a000c00b001a06b40c58085002a0604123889d04b60b840a28bf7244a02a400b86b3021218bc7348001122206fc04480d90809005e005824705c2489400b4019815e04b200bc62f00e9002600b81630016008c01083d70032005c03080091e8e3e9c0b081590b463dc472883b312121f1c000882b041615e41dc80250cca3eaa010c0230662005c09a837500320024010800b005236d47a3816102b23dc4728912b0002051416f813b232a3c842d881f3035d00a60b1801780460cc4010802d002e35741ba8e97006605bc71980292256000401c8e71232a00aa014c02d002e) (ReplayFast.packedGroup 3 0x1000a000c00a8249000d000e0c98002800f00240994005834a000a000c003001200548758001000600540c981a5151900060008003002a092412d80a3034a03e453886370622299c7ed8a3d052e180c18d40038012000450b800d13f2003c38280030e4a06b450e80150376180427889a913ca0ccc84586a48007001417f800500060b3c0038345050600140008003059e078c00b40078002000c0f18a0f001e1c1400583510025000e0028313001200040078705001a27e450b80110032287430080070006017c05f40198002004400bca0f0027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28087 : (runProg 6 (evenMask 217) (s28087,get4 s28087 0) p28087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h78 h80 h84 h88 h96 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R (R (R Z4880 u60 60) u103 103) u124 124),Z997,Z997⟩,⟨(R Z1947 u40 40),Z5701,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2748,(R Z7095 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z161 12),Z3999,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1198 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2212,Z5859,Z2212,Z2212⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7339 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z365,(R Z4392 u103 103),Z365,Z365⟩,⟨Z1412,(R Z5414 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u94 94),Z7556,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4710 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1750,Z5557,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z7739,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z4903,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1989,Z5798,Z1989,Z1989⟩,⟨Z2777,(R (R Z7148 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z244 u77 77),(R Z4190 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1227 u32 32),(R Z5323 u84 84),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨(R Z2967 u60 60),(R (R Z7375 u40 40) u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4560 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1483 29),Z5449,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),Z6584,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3261,(R (R Z7605 u40 40) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4772,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1812 u103 103),Z5577,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z6834,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3550,(R (R Z7775 u40 40) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,Z5226,Z1120,Z1120⟩,⟨Z2150,(R Z5818 u103 103),Z2150,Z2150⟩,⟨Z2807,(R Z7233 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4242 u60 60) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1347,(R Z5353 u84 84),Z1347,Z1347⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6072 u40 40) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3018,Z7490,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4615,Z550,Z550⟩,⟨(R u29 Z1568 29),Z5495,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6735,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u96 Z3310 96),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z905,Z4804,Z905,Z905⟩,⟨(R Z1840 u40 40),(R Z5628 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2615 113),(R (R Z6862 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R (R Z7810 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,Z5279,Z1160,Z1160⟩,⟨Z2180,(R Z5837 u103 103),Z2180,Z2180⟩,⟨Z2844,Z7277,Z2844,Z2844⟩⟩,⟨⟨Z340,(R (R (R Z4304 u60 60) u84 84) u124 124),Z340,Z340⟩,⟨Z1384,(R (R Z5393 u84 84) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7514 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4667,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R (R Z5518 u60 60) u124 124),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96)⟩,⟨(R u113 Z2514 113),Z6775,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,(R Z7676 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z962,Z4833,Z962,Z962⟩,⟨(R Z1870 u104 104),Z5674,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7015 u40 40) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1001,(R (R Z4886 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1956,Z5759,Z1956,Z1956⟩,⟨Z2756,Z7101,Z2756,Z2756⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4020 u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1204,Z5308,Z1204,Z1204⟩,⟨Z2221,(R (R Z5863 u60 60) u124 124),Z2221,Z2221⟩,⟨(R u49 Z2895 49),Z7349,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z380,Z4408,Z380,Z380⟩,⟨(R u12 Z1427 12),(R Z5423 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2383 45),(R Z6472 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3228,(R Z7571 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),Z4720,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94)⟩,⟨Z1761,(R Z5562 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z6819 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R (R Z7745 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1088 93),(R Z5203 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1999 u40 40),(R (R Z5804 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2781,Z7155,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z275 78),Z4200,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u93 Z1287 93),(R Z5330 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),Z5988,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,Z7381,Z2979,Z2979⟩⟩,⟨⟨(R u78 Z492 78),Z4583,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1493 93),Z5475,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z6612 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3267,(R (R Z7610 u40 40) u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4781 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1817 u103 103),(R (R Z5581 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6840 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,(R (R Z7798 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5232 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2157,(R Z5824 u103 103),Z2157,Z2157⟩,⟨Z2820,(R (R Z7249 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z308,Z4248,Z308,Z308⟩,⟨(R Z1354 u94 94),(R Z5373 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z6140 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3025,Z7496,Z3025,Z3025⟩⟩,⟨⟨Z556,(R Z4623 u103 103),Z556,Z556⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5499,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2496 49),Z6745,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z927,(R (R Z4810 u60 60) u124 124),Z927,Z927⟩,⟨Z1852,(R (R Z5640 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2628,Z6870,Z2628,Z2628⟩,⟨Z3637,(R (R Z7816 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,Z5283,Z1171,Z1171⟩,⟨Z2185,Z5843,Z2185,Z2185⟩,⟨Z2851,(R (R Z7312 u40 40) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R Z349 u103 103),Z4336,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1390,(R Z5398 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2331 45),Z6376,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4684 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6798 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7683 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z983 u84 84),Z4844,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1905 109),Z5678,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R Z7056 u88 88),Z2681,Z2681⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨Z1968,(R (R Z5783 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2768,(R Z7114 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4036,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1211,(R Z5313 u84 84),Z1211,Z1211⟩,⟨Z2225,(R (R Z5867 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R (R Z7362 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4439 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2393 45),Z6512,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3235,(R Z7576 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4726 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1770,Z5567,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z6824 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z7753,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z5209,Z1098,Z1098⟩,⟨(R u109 Z2110 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z7169,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z282 78),(R Z4222 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1307,(R Z5334 u84 84),Z1307,Z1307⟩,⟨(R u12 Z2260 12),Z6001,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2994 u124 124),Z7385,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4592 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R (R Z6625 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3293,Z7615,Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4787 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R (R Z5585 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3581,(R (R Z7802 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5242,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2162,(R Z5828 u103 103),Z2162,Z2162⟩,⟨(R Z2834 u103 103),(R (R Z7265 u40 40) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z321,(R Z4253 u84 84),Z321,Z321⟩,⟨Z1360,(R Z5380 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R (R Z6264 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3046 u124 124),(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6753,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z932 u84 84),Z4819,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,Z5646,Z1859,Z1859⟩,⟨(R Z2650 u60 60),(R (R Z6951 u40 40) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3644,Z7821,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1187,Z1187⟩,⟨Z2189,(R (R Z5847 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2864 u40 40),(R (R Z7324 u40 40) u104 104),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z353,(R (R Z4360 u60 60) u124 124),Z353,Z353⟩,⟨Z1394,(R Z5403 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,(R (R Z7542 u40 40) u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u12 Z579 12),Z4696,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩,⟨Z3465,(R (R Z7705 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z988,(R (R Z4865 u60 60) u124 124),Z988,Z988⟩,⟨Z1924,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7064,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z4899,Z1009,Z1009⟩,⟨(R Z1973 u104 104),(R Z5792 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,Z7138,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z226 65),Z4043,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1220,(R (R Z5319 u84 84) u103 103),Z1220,Z1220⟩,⟨Z2238,Z5871,Z2238,Z2238⟩,⟨Z2952,(R (R Z7371 u40 40) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),Z4487,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5439,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2397 45),Z6543,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3255,Z7583,Z3255,Z3255⟩⟩,⟨⟨Z769,(R Z4768 u84 84),Z769,Z769⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R Z6828 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3543,(R (R Z7771 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5217,Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z5813,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,(R (R Z7219 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z287 78),Z4234,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1333,(R Z5345 u84 84),Z1333,Z1333⟩,⟨Z2279,Z6016,Z2279,Z2279⟩,⟨(R Z2998 u124 124),Z7393,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4607,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),(R Z5487 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6660,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u96 Z3300 96),(R Z7637 u88 88),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4795 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,Z5621,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R (R Z7806 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1153,Z5254,Z1153,Z1153⟩,⟨Z2175,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2175,Z2175⟩,⟨(R Z2838 u103 103),(R (R Z7269 u40 40) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z329,(R Z4280 u84 84),Z329,Z329⟩,⟨Z1375,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u124 124),(R Z7508 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4647 u103 103),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u96 Z1639 96),Z5508,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2510 113),Z6766,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R Z7669 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z941,Z4824,Z941,Z941⟩,⟨(R Z1866 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2654 u60 60),(R Z6975 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3653⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,⟨Z1193,Z5299,Z1193,Z1193⟩,⟨Z2203,Z5853,Z2203,Z2203⟩,⟨Z2871,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z358 16),Z4371,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1406,(R Z5410 u84 84),Z1406,Z1406⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6416,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3183,Z7546,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4703,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z6810 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R (R Z7711 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z993,(R (R Z4873 u60 60) u124 124),Z993,Z993⟩,⟨Z1942,Z5694,Z1942,Z1942⟩,⟨Z2731,(R Z7083 u88 88),Z2731,Z2731⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,(R Z4881 u103 103),Z998,Z998⟩,⟨(R Z1948 u40 40),(R (R Z5702 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2749,Z7098,Z2749,Z2749⟩⟩,⟨⟨Z164,Z4015,Z164,Z164⟩,⟨(R Z1199 u88 88),Z5305,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R (R Z5860 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7340 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z367 16),Z4395,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1413,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1413,Z1413⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6452 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3209 u94 94),Z7561,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4711 u60 60) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1751,(R Z5559 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6815,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R (R Z7741 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5194 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1993,(R (R Z5799 u60 60) u124 124),Z1993,Z1993⟩,⟨Z2778,(R (R Z7150 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z247,Z4195,Z247,Z247⟩,⟨(R u29 Z1255 29),(R Z5325 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,Z5976,Z2243,Z2243⟩,⟨(R Z2969 u60 60),(R (R Z7376 u40 40) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6588,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R (R Z7606 u40 40) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z776 u77 77),Z4775,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1813 u103 103),(R (R Z5578 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6835,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3563,Z7776,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R Z5227 u103 103),Z1121,Z1121⟩,⟨Z2151,(R Z5819 u103 103),Z2151,Z2151⟩,⟨Z2809,(R (R Z7240 u40 40) u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4243 u60 60) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1348,(R Z5357 u84 84),Z1348,Z1348⟩,⟨(R (R Z2293 u76 76) u124 124),Z6084,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3020 u60 60),(R (R Z7493 u40 40) u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z551,Z4616,Z551,Z551⟩,⟨(R u29 Z1569 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),(R Z6736 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3311 u124 124),(R Z7653 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z906,(R Z4805 u103 103),Z906,Z906⟩,⟨Z1846,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R (R Z7811 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2182,Z5839,Z2182,Z2182⟩,⟨Z2845,Z7278,Z2845,Z2845⟩⟩,⟨⟨Z343,(R Z4308 u84 84),Z343,Z343⟩,⟨Z1385,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1385,Z1385⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6369 u40 40) u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7516,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4668,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),Z5520,(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96)⟩,⟨(R u113 Z2515 113),Z6776,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R Z7677 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z979,Z4834,Z979,Z979⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R (R Z2678 u84 84) u124 124),Z7017,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1002,Z4887,Z1002,Z1002⟩,⟨Z1957,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1957,Z1957⟩,⟨Z2757,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z189 u76 76),Z4023,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1205,Z5309,Z1205,Z1205⟩,⟨Z2222,Z5864,Z2222,Z2222⟩,⟨(R u113 Z2921 113),(R (R Z7354 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4410 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5425,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2384 45),(R Z6480 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3229,(R Z7572 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R (R Z4722 u60 60) u124 124),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94)⟩,⟨Z1762,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R (R Z7746 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1091,(R Z5204 u84 84),Z1091,Z1091⟩,⟨(R Z2001 u40 40),Z5805,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2782,Z7156,Z2782,Z2782⟩⟩,⟨⟨Z276,Z4215,Z276,Z276⟩,⟨(R u93 Z1292 93),(R Z5331 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2251 12),Z5989,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2990,Z7382,Z2990,Z2990⟩⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R u93 Z1495 93),Z5476,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2454 16),(R (R Z6616 u40 40) u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3272,(R (R Z7611 u40 40) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4782,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6843,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,(R (R Z7799 u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5233,Z1140,Z1140⟩,⟨Z2158,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨Z2822,Z7255,Z2822,Z2822⟩⟩,⟨⟨Z309,Z4250,Z309,Z309⟩,⟨(R Z1355 u94 94),(R (R Z5374 u84 84) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2303 45),(R (R Z6204 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z7498,Z3042,Z3042⟩⟩,⟨⟨Z557,(R Z4627 u103 103),Z557,Z557⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5500 u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2497 49),Z6746,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z928,Z4811,Z928,Z928⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨Z2644,Z6871,Z2644,Z2644⟩,⟨Z3639,(R (R Z7817 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1172,(R Z5285 u103 103),Z1172,Z1172⟩,⟨Z2186,(R (R Z5844 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2853,Z7315,Z2853,Z2853⟩⟩,⟨⟨(R Z350 u103 103),(R Z4340 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1391,(R Z5399 u84 84),Z1391,Z1391⟩,⟨(R u45 Z2332 45),Z6380,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7539 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4687,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7684 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z984 u84 84),Z4845,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5680 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z7059,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z4895 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1969,(R (R Z5786 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2769,(R Z7115 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4038 u60 60) u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1213,(R Z5315 u84 84),Z1213,Z1213⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z7364,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4459 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1470 29),Z5430,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),Z6533,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,(R Z7577 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z750,(R (R Z4727 u60 60) u124 124),Z750,Z750⟩,⟨Z1788,Z5568,Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R Z6825 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,Z7754,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5213,Z1107,Z1107⟩,⟨(R u109 Z2115 109),Z5809,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,(R (R Z7180 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z283,(R Z4224 u103 103),Z283,Z283⟩,⟨Z1316,(R Z5335 u84 84),Z1316,Z1316⟩,⟨Z2269,Z6004,Z2269,Z2269⟩,⟨(R Z2995 u124 124),Z7386,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4595,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5482 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),(R (R Z6627 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u96 Z3294 96),Z7617,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4791 u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3585,(R (R Z7803 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3856,Z88,Z88⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5244 u60 60) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2164,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2164,Z2164⟩,⟨Z2835,(R (R Z7266 u40 40) u104 104),Z2835,Z2835⟩⟩,⟨⟨Z323,(R Z4256 u84 84),Z323,Z323⟩,⟨Z1364,(R Z5381 u84 84),Z1364,Z1364⟩,⟨(R u109 Z2315 109),Z6276,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u124 124),(R Z7505 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z5505,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R (R Z6756 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R (R (R Z7666 u40 40) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z933 u84 84),Z4821,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1860,(R (R Z5647 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2651,Z6952,Z2651,Z2651⟩,⟨Z3645,Z7828,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R Z5291 u103 103),Z1190,Z1190⟩,⟨Z2197,Z5849,Z2197,Z2197⟩,⟨(R Z2865 u40 40),Z7327,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z354,Z4363,Z354,Z354⟩,⟨Z1395,(R Z5404 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2356 109),Z6396,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3180,(R (R Z7543 u40 40) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4698 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R (R Z7706 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z990,Z4866,Z990,Z990⟩,⟨Z1930,(R Z5686 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2714 113),Z7066,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,Z4900,Z1042,Z1042⟩,⟨(R Z1974 u104 104),(R Z5794 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,Z7143,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1222 u32 32),(R Z5320 u84 84),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2239,(R (R Z5872 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2953,(R (R Z7372 u40 40) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4502 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),Z6557,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3258,Z7587,Z3258,Z3258⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4769,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1800,(R (R Z5574 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2574,(R (R Z6831 u40 40) u104 104),Z2574,Z2574⟩,⟨Z3545,(R (R Z7772 u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5218,Z1114,Z1114⟩,⟨Z2133,(R (R Z5814 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2797,Z7222,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z288 78),Z4235,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1335,(R Z5347 u84 84),Z1335,Z1335⟩,⟨(R Z2289 u124 124),Z6020,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2999,Z7394,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z522 12),Z4608,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),Z5489,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6676,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3304,(R Z7642 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5622 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3594,(R (R Z7807 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R (R Z5255 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2176,(R Z5833 u103 103),Z2176,Z2176⟩,⟨(R Z2839 u103 103),(R (R Z7270 u40 40) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z331,(R Z4288 u84 84),Z331,Z331⟩,⟨Z1380,(R Z5388 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z6353 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,(R Z7509 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z567 12),(R Z4648 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R Z5513 u103 103),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96)⟩,⟨(R u113 Z2511 113),(R Z6767 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R Z7670 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z958,Z4825,Z958,Z958⟩,⟨(R Z1867 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2660,(R Z6979 u88 88),Z2660,Z2660⟩,Z3656⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3992,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1195 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,(R (R Z5854 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2877,(R Z7336 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z359,Z4384,Z359,Z359⟩,⟨Z1407,(R Z5411 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2360 109),(R (R Z6420 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z7547,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4706,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1736,Z5554,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6811,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,Z7712,Z3491,Z3491⟩⟩,⟨⟨Z994,Z4874,Z994,Z994⟩,⟨Z1943,(R (R Z5695 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2734,(R (R Z7087 u40 40) u104 104),Z2734,Z2734⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z4882 u103 103),Z999,Z999⟩,⟨Z1949,(R (R Z5705 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2750,(R (R Z7099 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z174,Z4016,Z174,Z174⟩,⟨Z1200,Z5306,Z1200,Z1200⟩,⟨Z2219,(R (R Z5861 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7341 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z370 16),Z4396,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u12 Z1416 12),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6460 u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3211,(R Z7567 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R (R Z4712 u60 60) u124 124),(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94)⟩,⟨Z1759,(R Z5560 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6817,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R (R Z7742 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R Z5199 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,Z5800,Z1996,Z1996⟩,⟨Z2779,(R (R Z7151 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z263,Z4196,Z263,Z263⟩,⟨(R u93 Z1281 93),(R Z5326 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,Z5980,Z2244,Z2244⟩,⟨(R Z2970 u60 60),Z7377,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4579 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z5466,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z6604 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3264,(R (R Z7607 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4776 u103 103),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R Z1814 u103 103),Z5579,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6838,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,Z7785,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5230,Z1127,Z1127⟩,⟨Z2152,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2152,Z2152⟩,⟨Z2810,Z7241,Z2810,Z2810⟩⟩,⟨⟨Z296,(R (R Z4244 u60 60) u124 124),Z296,Z296⟩,⟨Z1349,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1349,Z1349⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6124 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),Z7494,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z554,Z4619,Z554,Z554⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5497,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2494 49),(R (R Z6740 u40 40) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,(R Z7658 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z907,Z4808,Z907,Z907⟩,⟨Z1847,(R Z5631 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6866,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3632,(R (R Z7813 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1169,Z5281,Z1169,Z1169⟩,⟨Z2183,(R (R Z5840 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2847,Z7281,Z2847,Z2847⟩⟩,⟨⟨Z347,(R Z4312 u84 84),Z347,Z347⟩,⟨Z1388,(R (R Z5396 u84 84) u103 103),Z1388,Z1388⟩,⟨Z2329,(R (R Z6371 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7523 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4682 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6777,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R Z7678 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z980,(R (R Z4835 u60 60) u124 124),Z980,Z980⟩,⟨(R u45 Z1873 45),Z5676,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7054,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z4888,Z1003,Z1003⟩,⟨Z1960,(R (R Z5776 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2763,(R Z7111 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z190 u84 84),Z4031,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1207,(R (R Z5310 u60 60) u124 124),Z1207,Z1207⟩,⟨Z2223,Z5865,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z7357,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4415,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1440 96),Z5426,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2385 45),(R (R Z6504 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3232,(R Z7573 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z4723 u60 60) u124 124),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1763,(R Z5564 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z6822 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R (R Z7747 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1095,Z1095⟩,⟨Z2003,Z5806,Z2003,Z2003⟩,⟨Z2783,Z7159,Z2783,Z2783⟩⟩,⟨⟨Z277,Z4219,Z277,Z277⟩,⟨(R u93 Z1293 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2255 12),Z5993,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2991,Z7383,Z2991,Z2991⟩⟩,⟨⟨(R u78 Z502 78),Z4588,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1497 93),Z5477,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u40 40),(R (R Z6620 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3278,Z7612,Z3278,Z3278⟩⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u32 32),Z4783,(R (R u16 (R Z801 u14 14) 16) u32 32),(R (R u16 (R Z801 u14 14) 16) u32 32)⟩,⟨Z1820,Z5583,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6844,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R (R Z7800 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5234,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2159,(R Z5826 u103 103),Z2159,Z2159⟩,⟨Z2828,(R (R Z7257 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z310,Z4251,Z310,Z310⟩,⟨(R Z1356 u94 94),(R Z5375 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2312 45),Z6240,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z7500,Z3044,Z3044⟩⟩,⟨⟨Z558,(R Z4636 u103 103),Z558,Z558⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),Z6748,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3333,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u84 84),Z4812,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1854,(R (R Z5644 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2647,(R (R Z6893 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3641,Z7818,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1173,(R Z5287 u103 103),Z1173,Z1173⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨Z2855,Z7317,Z2855,Z2855⟩⟩,⟨⟨(R Z351 u103 103),Z4356,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1392,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1392,Z1392⟩,⟨(R u45 Z2334 45),Z6384,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R (R Z7540 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4691,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5528,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z6800,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,(R (R Z7689 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4846 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1917 109),(R Z5681 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2705,Z7061,Z2705,Z2705⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,Z4897,Z1007,Z1007⟩,⟨(R Z1971 u104 104),(R (R Z5787 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,(R Z7117 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4039 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1214,(R Z5317 u84 84),Z1214,Z1214⟩,⟨Z2236,(R (R Z5869 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2942,Z7366,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4460 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),Z5434,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),(R (R Z6540 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,(R (R Z7580 u40 40) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z767,(R (R Z4728 u60 60) u124 124),Z767,Z767⟩,⟨Z1789,(R (R Z5569 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z6826 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3538,(R (R Z7769 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨(R u109 Z2116 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z7181,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z284 78),Z4227,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1328,(R Z5336 u84 84),Z1328,Z1328⟩,⟨Z2270,Z6008,Z2270,Z2270⟩,⟨(R Z2996 u124 124),Z7389,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z512,Z4599,Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z5483 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6628 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3298,Z7622,Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4792 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,(R (R Z5614 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3586,(R (R Z7804 u40 40) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5249,Z1148,Z1148⟩,⟨Z2166,(R Z5830 u103 103),Z2166,Z2166⟩,⟨(R Z2836 u103 103),(R (R Z7267 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z325,(R Z4273 u84 84),Z325,Z325⟩,⟨Z1367,(R Z5383 u84 84),Z1367,Z1367⟩,⟨(R u109 Z2316 109),Z6280,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3048 u124 124),(R Z7506 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4643 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6757,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z7667 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z934,Z4822,Z934,Z934⟩,⟨Z1864,Z5648,Z1864,Z1864⟩,⟨(R Z2652 u60 60),Z6956,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3649,Z7829,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3892,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R (R Z5295 u60 60) u124 124),Z1191,Z1191⟩,⟨Z2198,(R (R Z5850 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2867,Z7328,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z355 16),Z4364,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1396,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2357 109),(R Z6404 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3181,(R (R Z7544 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4699 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1723,(R Z5551 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z6806 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3471,(R (R Z7708 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z991,Z4869,Z991,Z991⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z7067,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z4901 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨Z2775,(R (R Z7145 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1224,(R Z5321 u84 84),Z1224,Z1224⟩,⟨Z2240,(R (R Z5922 u40 40) u104 104),Z2240,Z2240⟩,⟨Z2964,(R (R Z7373 u40 40) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4504 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z5441,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),(R (R Z6572 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,(R (R Z7589 u40 40) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4770,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1801,Z5575,Z1801,Z1801⟩,⟨Z2575,Z6832,Z2575,Z2575⟩,⟨Z3546,(R (R Z7773 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5219 u60 60) u124 124),Z1118,Z1118⟩,⟨Z2136,(R (R Z5815 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2801,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z289,Z4239,Z289,Z289⟩,⟨Z1336,(R Z5348 u84 84),Z1336,Z1336⟩,⟨(R Z2290 u76 76),Z6024,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3011,Z7397,Z3011,Z3011⟩⟩,⟨⟨Z531,(R (R Z4611 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1566 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6723 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R u96 Z3305 96),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4798 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,(R (R Z7808 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R (R Z5274 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2177,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨Z2840,(R (R Z7271 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z332,(R Z4297 u84 84),Z332,Z332⟩,⟨Z1381,(R (R Z5391 u84 84) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R Z6356 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z7510 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4663 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5516,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u113 Z2512 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z7671 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z959,Z4829,Z959,Z959⟩,⟨Z1868,(R (R Z5669 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2666,(R (R Z7001 u40 40) u104 104),Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3995,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1196 u88 88),Z5302,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2210,(R (R Z5857 u60 60) u124 124),Z2210,Z2210⟩,⟨(R Z2887 u104 104),(R Z7337 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 Z361 16),Z4387,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1408,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2361 109),Z6428,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u94 94),Z7549,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u12 Z585 12),Z4707,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1737,Z5555,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7715,Z3495,Z3495⟩⟩,⟨⟨Z995,(R Z4878 u103 103),Z995,Z995⟩,⟨(R Z1945 u40 40),Z5697,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2742,Z7089,Z2742,Z2742⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z4884,Z1000,Z1000⟩,⟨(R Z1950 u40 40),(R (R Z5758 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2754,Z7100,Z2754,Z2754⟩⟩,⟨⟨Z180,(R Z4019 u103 103),Z180,Z180⟩,⟨Z1202,(R (R Z5307 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2220,Z5862,Z2220,Z2220⟩,⟨Z2893,(R (R Z7345 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z376 u40 40),Z4402,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u12 Z1421 12),Z5422,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2382,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2382,Z2382⟩,⟨Z3216,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4716,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1760,(R Z5561 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z6818 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R (R Z7743 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u40 40),Z5803,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2780,Z7154,Z2780,Z2780⟩⟩,⟨⟨(R Z273 u14 14),Z4198,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1286 93),(R Z5328 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2246 12),(R Z5984 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2972 u60 60),Z7380,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4580 u60 60) u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1492 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R (R Z6608 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3266,(R (R Z7608 u40 40) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4780,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6839,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,(R (R Z7797 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5231,Z1128,Z1128⟩,⟨Z2156,(R Z5822 u103 103),Z2156,Z2156⟩,⟨Z2817,Z7243,Z2817,Z2817⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨Z1353,(R Z5361 u84 84),Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z6136,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3023 u60 60),Z7495,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z555,Z4620,Z555,Z555⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5498,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2495 49),Z6742,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3324,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z926,Z4809,Z926,Z926⟩,⟨Z1848,(R (R Z5635 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2626,Z6868,Z2626,Z2626⟩,⟨Z3633,(R (R Z7814 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1170,(R (R Z5282 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2184,Z5842,Z2184,Z2184⟩,⟨Z2849,Z7284,Z2849,Z2849⟩⟩,⟨⟨(R Z348 u103 103),Z4332,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1389,(R Z5397 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2330 45),(R (R Z6372 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7531 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4683 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5525,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6794 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,(R Z7679 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z981,Z4840,Z981,Z981⟩,⟨(R u45 Z1885 45),(R (R Z5677 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7055,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z4891 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1967,(R (R Z5780 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2764,(R Z7112 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4035,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1208,(R (R Z5311 u60 60) u124 124),Z1208,Z1208⟩,⟨Z2224,(R (R Z5866 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z7358,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4420,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5427,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2386 45),Z6508,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3234,(R Z7575 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z724,(R (R Z4724 u60 60) u124 124),Z724,Z724⟩,⟨Z1765,(R Z5565 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6823 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3530,Z7749,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,Z5208,Z1096,Z1096⟩,⟨(R u45 Z2084 45),Z5807,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z7161,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z281 78),Z4220,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1304,(R Z5333 u84 84),Z1304,Z1304⟩,⟨(R u12 Z2257 12),(R (R Z6000 u40 40) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2993 u124 124),Z7384,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4591 u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z5478 u60 60) u124 124),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨Z2467,(R (R Z6624 u40 40) u104 104),Z2467,Z2467⟩,⟨(R (R Z3286 u32 32) u60 60),Z7614,(R (R Z3286 u32 32) u60 60),(R (R Z3286 u32 32) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4784 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R (R Z5584 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6845,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3578,(R (R Z7801 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5238,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2160,(R Z5827 u103 103),Z2160,Z2160⟩,⟨Z2831,Z7263,Z2831,Z2831⟩⟩,⟨⟨Z320,Z4252,Z320,Z320⟩,⟨(R Z1358 u94 94),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2313 109),Z6257,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R Z7501 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),Z5502,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6752 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z931 u84 84),(R Z4818 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨(R Z2649 u60 60),(R (R Z6909 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z5288 u103 103),Z1186,Z1186⟩,⟨Z2188,Z5846,Z2188,Z2188⟩,⟨Z2858,(R Z7320 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4358 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1393,(R Z5401 u84 84),Z1393,Z1393⟩,⟨(R u45 Z2335 45),Z6388,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3169,(R (R Z7541 u40 40) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4694,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R (R Z7697 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z986 u84 84),Z4847,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5682 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z7062,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R Z4898 u60 60) u124 124),Z1008,Z1008⟩,⟨(R Z1972 u104 104),(R Z5790 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,(R (R Z7137 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4040 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,(R Z5318 u84 84),Z1217,Z1217⟩,⟨Z2237,(R (R Z5870 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2946,(R (R Z7370 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4479,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2396 45),Z6541,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3245,Z7582,Z3245,Z3245⟩⟩,⟨⟨Z768,Z4732,Z768,Z768⟩,⟨Z1791,Z5571,Z1791,Z1791⟩,⟨(R u113 Z2557 113),(R Z6827 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,(R (R Z7770 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5216,Z1109,Z1109⟩,⟨(R u109 Z2121 109),Z5812,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2795,(R (R Z7207 u40 40) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨Z1330,(R Z5339 u84 84),Z1330,Z1330⟩,⟨Z2273,Z6012,Z2273,Z2273⟩,⟨Z2997,Z7392,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z518 12),Z4603,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1553,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6648,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u96 Z3299 96),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4794 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R (R Z7805 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z5253,Z1149,Z1149⟩,⟨Z2173,(R Z5831 u103 103),Z2173,Z2173⟩,⟨(R Z2837 u103 103),(R (R Z7268 u40 40) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z328,(R Z4277 u84 84),Z328,Z328⟩,⟨Z1369,(R Z5385 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z6284,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3049 u124 124),(R Z7507 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4644 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6759,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R Z7668 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z936,(R (R Z4823 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1865 u104 104),Z5649,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2653 u60 60),(R (R (R Z6974 u40 40) u88 88) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3651,Z7832,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨Z2199,(R (R Z5851 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2868,(R Z7334 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z356,Z4368,Z356,Z356⟩,⟨Z1400,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3182,(R (R Z7545 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4700 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1733,Z5552,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R (R Z7709 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z992,Z4872,Z992,Z992⟩,⟨Z1941,Z5693,Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z7082,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R Z4902 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),Z5797,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,(R (R Z7146 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1226 u32 32),(R Z5322 u84 84),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨Z2965,(R (R Z7374 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6573,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,(R (R Z7597 u40 40) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4771,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1811,Z5576,Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z6833,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,(R (R Z7774 u40 40) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨Z2145,Z5816,Z2145,Z2145⟩,⟨Z2803,(R Z7231 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u78 Z290 78),Z4240,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1342,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1342,Z1342⟩,⟨(R (R Z2291 u76 76) u124 124),Z6048,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3015,(R Z7489 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z538,(R (R Z4612 u60 60) u124 124),Z538,Z538⟩,⟨(R u29 Z1567 29),Z5494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6734,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u96 Z3306 96),(R Z7646 u88 88),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z894,Z4799,Z894,Z894⟩,⟨Z1838,(R Z5627 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,(R (R Z7809 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,Z5278,Z1158,Z1158⟩,⟨Z2178,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2178,Z2178⟩,⟨Z2841,Z7275,Z2841,Z2841⟩⟩,⟨⟨Z334,(R (R (R Z4302 u60 60) u84 84) u124 124),Z334,Z334⟩,⟨Z1383,(R (R Z5392 u84 84) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7511 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4664 u60 60) u124 124),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5517,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u113 Z2513 113),Z6772,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R Z7673 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z960,(R Z4830 u103 103),Z960,Z960⟩,⟨(R Z1869 u104 104),Z5673,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2675 u124 124),(R (R Z7009 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,⟨(R Z1197 u88 88),Z5303,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2211,Z5858,Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7338 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4390 u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1409,(R Z5413 u84 84),Z1409,Z1409⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6432,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3207 u94 94),Z7551,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4709 u60 60) u124 124),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1749,(R (R Z5556 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7733 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z996,(R Z4879 u103 103),Z996,Z996⟩,⟨(R Z1946 u40 40),(R (R Z5699 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2743,Z7092,Z2743,Z2743⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28087 ok28087)
