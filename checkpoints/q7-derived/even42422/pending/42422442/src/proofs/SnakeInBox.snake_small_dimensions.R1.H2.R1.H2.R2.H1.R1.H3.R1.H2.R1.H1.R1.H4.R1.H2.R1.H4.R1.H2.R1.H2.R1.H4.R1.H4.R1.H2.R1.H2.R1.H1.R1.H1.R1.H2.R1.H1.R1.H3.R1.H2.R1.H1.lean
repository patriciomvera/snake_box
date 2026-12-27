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
private def s26026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 954857684640038952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1135030259721961550) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 101165002326036) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 17046683688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 16845553686) (lf 16309182611) (lf 16309182611)) (node (lf 62129856700463) (lf 135250937036836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 548928) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307581975) (lf 1008901980485582894) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 17180917883) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041811574325428) (lf 1153055653616320560) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 729097) (lf 954842291477413904) (lf 729097) (lf 729097)) (node (lf 12685058221) (lf 9371954895824997842998) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 129751499767816) (lf 140752589668568) (lf 140752589668568)) (lf 70927023611969))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1144009971319816232) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 8781397859094644441110) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 8264961094718503436332) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788374702) (lf 101166210285606) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 963865983540903982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 5534689829625983565832) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 135252279214136) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 122058542669966) (lf 819741997224230942) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292319) (lf 14227767360) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 972854491231944716) (lf 1990887) (lf 1990887)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 116553870213160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 16845438984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 108861718052886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787525) (lf 13087522846) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 9371846803936382615596) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 138003205521456) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363565) (lf 12348489776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838921751) (lf 711647911196475408) (lf 5838921751) (lf 5838921751)) (node (lf 4362543145) (lf 100067638165556) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 90169080578056) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419772) (lf 127556637229126) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1466531) (lf 819741997895434270) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1144052852273938496) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 90169483231246) (lf 7315693605) (lf 7315693605)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 123151745400872) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 1130512367651176462) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 972867685371478052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370723245044590043142) (lf 900827139401121836) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702591025301) (lf 810743595673223214) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 972885279906660420) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 15570108464) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675913) (lf 7822194185559232315408) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1098953083654111240) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186634616894) (lf 134156257230956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 30239724216359) (lf 1144001175227056158) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 9372081006510169096264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 140747018862606) (lf 7449944167) (lf 7449944167)) (lf 3244337)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 31338833174537) (lf 11543085096) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 17046683726) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 107762072190996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622125) (lf 783720897457799212) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1130538756467507222) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834670) (lf 9003056033251550101540) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 26939175837705) (lf 13422362691) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 1144009971319963694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 1130538760896692312) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 8560172056890246201400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 1134986279256588304) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 13422362688) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 140746616209416) (lf 827459) (lf 827459)) (lf 70926084087873))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 954862082686615592) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 139654083887216) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033566408) (lf 972859988790083606) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1155085) (lf 9664225296) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 963864884029161516) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 1130504672680280102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 108862791794726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8265096203806836424750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403)) (node (lf 1144050110474928310) (lf 9076770962947600744504) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 794655) (lf 10603528222) (lf 794655) (lf 794655)) (node (lf 17114325151) (lf 14362001472) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 118756651761676) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 138546787123240) (lf 130303739125901) (lf 130303739125901)) (node (lf 59929625468997) (lf 1130534357481406472) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 130851950936086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988677) (lf 107213926793256) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 8265096202707324796972) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 138005084799024) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 1098979471933243440) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118208171532435) (lf 783705503087001616) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416630964) (lf 900818886755680308) (lf 12416630964) (lf 12416630964)) (node (lf 16980353229) (lf 747672308155727880) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 135253218738246) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 86866653610014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 1008916274136858696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 7969741115451901263886) (lf 15906709733) (lf 15906709733)) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 14227767336) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097415308) (lf 137998641790996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307497500845) (lf 101166076067876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387271) (lf 11678277678) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 9371756733043346669614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1130533262130511942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 16509747248) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 466967) (lf 6641611572038928285712) (lf 466967) (lf 466967)) (node (lf 2056383) (lf 139650057355316) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 101164197019656) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887647) (lf 140753461313646) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120685952352403462) (lf 123155906297886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 82473304375316) (lf 7986864231) (lf 7986864231)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 900815587817930792) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 139652204838996) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 129752305074196) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189333009) (lf 8855220876281263800364) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762089264516544363790356) (lf 1130511269615927332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735783) (lf 828753594659766310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724123619464) (lf 639043) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091735) (lf 8855337970971087274030) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 1130537662727225452) (lf 761931) (lf 761931)) (node (lf 113039213249465437307715638) (lf 8560181064089500958776) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 14765490324) (lf 116557896908816) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 116553870327872) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 78074720927756) (lf 942187) (lf 942187)) (lf 141304358904033))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 15771984011) (lf 100059853537320) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258696) (lf 1130481580922486792) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 7305739397988488773654) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 878301993499017246) (lf 9731940491) (lf 9731940491)) (node (lf 91882494582086001678942224) (lf 1144008871808335916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1130531060959739942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202545) (lf 135251071254566) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 9371909855430677545006) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 118760409858116) (lf 1040507) (lf 1040507))) (node (node (lf 794689) (lf 783713200876404766) (lf 794689) (lf 794689)) (node (lf 8657575993) (lf 15033172032) (lf 8657575993) (lf 8657575993)) (node (lf 8929278100447367282850) (lf 9003056020057410568204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 954873077803057192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 137998104920076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 747687701318516772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046280383705464964) (lf 112163272884264) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653084887) (lf 16845832248) (lf 135804653084887) (lf 135804653084887)) (node (lf 1990771) (lf 1098986069003108400) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 918813493921382416) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 112162266251316) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 8560036922513145774088) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 129756868477016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229502117) (lf 10603724830) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 116561655005256) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1044913185855242254) (lf 16443613413) (lf 16443613413)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 14362001448) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339945998) (lf 16845537300) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855504637150434525356) (lf 9002839860469435924516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6420178585566483398790) (lf 100066497396790) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 819750794927980590) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 1098997064119550000) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5973155863) (lf 8264925050528321617936) (lf 5973155863) (lf 5973155863)) (node (lf 1126004373065187498) (lf 12214337590) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8657838169) (lf 9002839845076273135624) (lf 8657838169) (lf 8657838169)) (node (lf 9445881521099197104318) (lf 9445840970003470270552) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 819750800901554310) (lf 139648580960286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118210990497927) (lf 138552156323916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 90169885884436) (lf 7986798631) (lf 7986798631)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 1008901980485435432) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 139652339056726) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960348811304) (lf 8560027923010472411158) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 8264952087519248678956) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 16845668388) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 1044926379994775590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731948680) (lf 14228676692) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669463) (lf 8265060175009817395246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 127555697705016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080563215) (lf 138548129792016) (lf 2080563215) (lf 2080563215)) (node (lf 8523341879) (lf 138546787237952) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 1157564759124345056))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 12214255656) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181295691) (lf 137997836484616) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 8707691947592964833302) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472331) (lf 963877533244899358) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 7896107278036934131756) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 138001057775664) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153393) (lf 9076843010646034153510) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 954862087049461892) (lf 17047249022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655849) (lf 138550143057966) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 9076473698983914684424) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 134153572876356) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1135039055815114816) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7969669057857863204878) (lf 7047258181) (lf 7047258181)) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 954875276826345512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 1130485979371716622) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 8560036937906308562980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863553039) (lf 548904) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1130537659237564472) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 1098987168514752560) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851410) (lf 1134986279256391696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 116560312827956) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 9127198728) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 130857453863016) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1026915284114751620) (lf 9298077834343338311710) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 131954818023496) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813)) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 16107044904) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 13086867520) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508519) (lf 9371765740242601426990) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 16846274670) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 1099005860212703280) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825377289) (lf 98965710602256) (lf 3825377289) (lf 3825377289)) (node (lf 8389140541) (lf 8265096208204882935862) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 9076680864566774104072) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 70927023841377)) (node (node (lf 8486322024707295297670) (lf 94562295316520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 1008923970718318670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1071938082557001748) (lf 15638257863) (lf 15638257863)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 963864884028997672) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964805) (lf 1144037459110920270) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 7969822183543728963604) (lf 16577781959) (lf 16577781959))) (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664227982) (lf 1144052852273938472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 1130533258909286422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324303) (lf 140748495257636) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854089) (lf 1597504) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 1080959575597252654) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 17181925504) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 1153056753127964720) (lf 2023543) (lf 2023543))) (node (node (lf 729145) (lf 1008885487811166224) (lf 729145) (lf 729145)) (node (lf 1548469) (lf 131953610063926) (lf 1548469) (lf 1548469)) (node (lf 140752589652184) (lf 130851011411976) (lf 140752589652184) (lf 140752589652184)) (lf 70926889525345))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 819754091852234792) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 139653010145376) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582820) (lf 828744798566744086) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476787339) (lf 3342721) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 900814488306450476) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771093) (lf 1130537657895387172) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788341934) (lf 8560118003799113007142) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1008901980485697582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 666607514862911496) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 140749837434936) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999903581552427150) (lf 86865713889310) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325175) (lf 1144030862041055296) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 123151745286184) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 118757322850326) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11611021453) (lf 1135014319085289502) (lf 11611021453) (lf 11611021453)) (node (lf 16308920467) (lf 8265060173910305767468) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 138004279394352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 972878680487821360) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447049751) (lf 8264852992934283558928) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511056563710617616424) (lf 1008905279020466228) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832804045) (lf 7969732104954111623176) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 129755660517446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 8855256897381701435422) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8560027918612425900046) (lf 7852564549) (lf 7852564549)) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 131948912164904) (lf 61026184060967) (lf 61026184060967)) (node (lf 990904631520952460) (lf 16845488142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091565) (lf 1044925280483147812) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365067) (lf 11544059948) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 7896017207143898185774) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1130522266879852612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300533) (lf 15838576688) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3825393685) (lf 8264916043329066860560) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 9371954894725486215220) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1152996279987863560) (lf 17114603743) (lf 17114603743)) (node (lf 115457138711704186097745982) (lf 135255768875116) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 88859811120685952419553314) (lf 116558836432926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 1008918473160114252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 8781623034677966864398) (lf 7986815079) (lf 7986815079)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 1135001672419213352) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841))) (node (node (lf 79174032212100) (lf 3416479) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189365777) (lf 783720898397323308) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610133) (lf 1130494776941264932) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361578709332299202606) (lf 9076843009546522525732) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 13423370312) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 7527172397661583638574) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647496) (lf 1130533264412213352) (lf 119311374647496) (lf 119311374647496)) (node (lf 13798732086116386390102) (lf 9002893914660080746552) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12684796045) (lf 1143993478645547024) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 1135017065582231616) (lf 2072765) (lf 2072765)) (node (lf 827427) (lf 8560262102494514708488) (lf 827427) (lf 827427)) (lf 14167680482238421401664))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 1008905279020367912) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 9372081028500401651824) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925227) (lf 1071939182068629526) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 13087408144) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695639569) (lf 1008900880973955116) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117540287063797563540) (lf 1130511269750145062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 118758396592166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704687637) (lf 16107724912) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 9445831945212029468728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6510092319) (lf 6420241643651337650206) (lf 6510092319) (lf 6510092319)) (node (lf 35738222010417) (lf 1135024762163740736) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 134149814779916) (lf 1925283) (lf 1925283)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 139646432968744) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1130537656016338952) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630956) (lf 134150485868566) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472325) (lf 13086752808) (lf 13758472325) (lf 13758472325)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 140754333728816) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541484) (lf 1107986671322202160) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782145171) (lf 810727101253877776) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515702) (lf 109963242962996) (lf 1515702) (lf 1515702)) (node (lf 1810637) (lf 6789149491433807593480) (lf 1810637) (lf 1810637)) (node (lf 141304224653501) (lf 140750776959046) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414891845003001860) (lf 954849988058808350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1080973869248528456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560036925811680657422) (lf 16443580645) (lf 16443580645)) (lf 3227943))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 1135023662652096552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 1130504671472320532) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 7969822192339821985828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 11677491246) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 819750793988456494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1130534361642156102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781667380) (lf 17180917808) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 729111) (lf 6715398548333900709904) (lf 729111) (lf 729111)) (node (lf 1466539) (lf 100060793143350) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 7969822176946659196936) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 140753863966836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9298167931624653324364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 7969669061156398088212) (lf 7449927751) (lf 7449927751)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 95662746484776) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 123159664394326) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 140747421515796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 109960827576454) (lf 3539325) (lf 109960827576454) (lf 109960827576454)) (node (lf 62125695688745) (lf 9297942734051098345516) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 1130512369127571492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 882796790993518630) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 139646433083459) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505339063) (lf 109962840309806) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 1130538762373087342) (lf 761883) (lf 761883)) (node (lf 140204310421719) (lf 9002902921859335503928) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14765490316) (lf 117657408552976) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 117653516173376) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224686305))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 900819985864507432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 1130485978969063432) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 101165136543766) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 107212987432990) (lf 95117487743115) (lf 95117487743115)) (node (lf 91882494649641645491159056) (lf 7527172396562072010796) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834291348) (lf 1130533259983028262) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084186217) (lf 140748629475366) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 9298167915131978907694) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 7969669054559328321544) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 127556503011396) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 7527055295275178770462) (lf 303139) (lf 303139)) (node (lf 8657575985) (lf 1135030259721961536) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 6124994650483552600078) (lf 1876069) (lf 1876069)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 13422362664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 1130511268005314572) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 6789149506826970382372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 116561319460904) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 9298167914032467279916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 1130522266074546232) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 1153029265336860720) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 954842291477217296) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 963869282075787316) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 9445480638052814864392) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513899808129212) (lf 130856380121176) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692565637) (lf 1134993975837982750) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 117661166649416) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 101164599672846) (lf 15906676933) (lf 15906676933)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 15033172008) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879339913230) (lf 1130533258775068692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368015970476) (lf 107763145932836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 711647915559436422) (lf 12214362166) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508531) (lf 7896026214343152943150) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603593) (lf 16846225512) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461493) (lf 1108004263508508720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 172041) (lf 95667175669776) (lf 172041) (lf 172041)) (node (lf 1548349) (lf 1135007169977516086) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695256) (lf 9445561702846107680776) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9408965512754617893054) (lf 9003074085033454960744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981531652258) (lf 783720896249823272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 139651667968076) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 91269397528596) (lf 6912794663) (lf 6912794663)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 1080959575597105192) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 131956428636256) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960214593576) (lf 747680004737122326) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605737) (lf 98967589650476) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 1130522264732368932) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144046262788374758) (lf 1071947978161651750) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9731932296) (lf 1135023667417153620) (lf 9731932296) (lf 9731932296)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 639585917098639368) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 129754720993336) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 104464276177038) (lf 139647641436176) (lf 104464276177038) (lf 104464276177038)) (node (lf 8523341871) (lf 139646433083456) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 7969732107153134878732) (lf 1876163) (lf 1876163)) (lf 141304157569248))) (node (node (node (lf 2483200005) (lf 3473755) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 1135007169977434152) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1130504670667014152) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9076626829067826954262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 1080950779504255006) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 8855337969871575646252) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 138001863180336) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577380161132323242088) (lf 9445777892120896274470) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 711647908646338576) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 139649654702126) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 140750642741316) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 9371729702649489375262) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1144046255204073536) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 8781325797102559870990) (lf 7047258149) (lf 7047258149)) (lf 3522841))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1130494775464869902) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 9445480653445977653284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 1597480) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1130538758749208632) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1107994367903711280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 6420241635954756255760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 8265105214304626065460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604047) (lf 972852292208689160) (lf 8523604047) (lf 8523604047)) (node (lf 69826975227999) (lf 134155988795496) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1026919682161262724) (lf 9371864810638310735902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 9372026963314640552008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 118756785979406) (lf 15369543845) (lf 15369543845)) (lf 3506479))) (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1135039055815114792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929871) (lf 129753378816036) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 783713206178758790) (lf 117660831105088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 95662746632238) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 16846323828) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1153049056546455600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972860937) (lf 819734301314039824) (lf 5972860937) (lf 5972860937)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 108860778528776) (lf 123709958095064) (lf 123709958095064)) (lf 70927023841345)) (node (node (lf 26940786663461) (lf 900814488306286632) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 14362001486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 1153002877057630228) (lf 15638257831) (lf 15638257831)) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 1008900880973791272) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 16107044942) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8707691946493453205524) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 6641611587432091074604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1130534358420930582) (lf 1744981) (lf 1744981)) (node (lf 61030076637231) (lf 8560262117887677497380) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3288473615) (lf 139651063988288) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 11677466670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493385) (lf 1130533263338471512) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975260759) (lf 7305793459875714990136) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5973155849) (lf 1080943082922835984) (lf 5973155849) (lf 5973155849)) (node (lf 16980091061) (lf 918844280247222336) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (lf 70926889525313))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 98960341893160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 9372081019704308629600) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 891795194289455126) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 878288798419763216) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 94563235004460) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 1130538757407031332) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983726) (lf 9002839861568947552294) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 11677581358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 6789068426640514777096) (lf 2056415) (lf 2056415)) (node (lf 1144050111280234678) (lf 8560262128882793775160) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 253969) (lf 86866653413406) (lf 253969) (lf 253969)) (node (lf 12819226783) (lf 1008923970718318656) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 131948912050216) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 1130531058946473992) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 127553416003606) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758505101) (lf 1144021518340046878) (lf 13758505101) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 138004547862576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 1044936275599491120) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517546408279781031942) (lf 86871082516496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630964) (lf 1080962874132135988) (lf 12416630964) (lf 12416630964)) (node (lf 16980353237) (lf 8560027915313891016712) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 130855172161606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 100066161770526) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9371864833728054919240) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 747675606690611214) (lf 7852564517) (lf 7852564517)) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 1008922871206674472) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062962225558880396) (lf 1130538755930636302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 1153011673150652452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 11543273516) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 8264952088618760306734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 16845946950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 15972810800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972877333) (lf 94567664025616) (lf 5972877333) (lf 5972877333)) (node (lf 1564851) (lf 131953475846196) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 7231952413996934955016) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 140753327095916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 8855401012569777553438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 117661435084876) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9076770939857856561166) (lf 7047274567) (lf 7047274567)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 819750793317302312) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 123159530176596) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 118757188632596) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695688749) (lf 7895990184446622285868) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 137999715532836) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 9445777891021384646692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473609) (lf 1135017070347386952) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669491) (lf 900815588220796974) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 1130534363923857512) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086116386390070) (lf 108863999754296) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12617678988) (lf 109960827043856) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 1144024264971190336) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 9076842994153359736840) (lf 942183) (lf 942183)) (lf 141304359002353))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 1080962874132037672) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 139654889193596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 1107967979624464406) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 1144021517400522768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1080958476085624876) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 1130512369261789222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084202601) (lf 127554489745446) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12147925139) (lf 1135039055815114819) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 1126021967398977738) (lf 675614714117668872) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056315) (lf 9445840952411284226104) (lf 2056315) (lf 2056315))) (node (node (lf 532497) (lf 774706001621647390) (lf 532497) (lf 532497)) (node (lf 4362543153) (lf 1144031961552699456) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 140746884644876) (lf 1990851) (lf 1990851)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 918844280247222312) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 1130538755527983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 135249997512726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 109955994943523) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 117659287601196) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1130511270958104632) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541480) (lf 1153022668266995760) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488007) (lf 819734300642836496) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515700) (lf 9371846808334429126708) (lf 1515700) (lf 1515700)) (node (lf 2072797) (lf 91268592222216) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 9445840960107865620550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044026257412) (lf 963857187447767070) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 13422411848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9529851918) (lf 15638241477) (lf 15638241477)) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 1008923970718318632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339946054) (lf 1130511268542185492) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167116) (lf 8560118002699601379364) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 1080962874132160564) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 7379517380278345973806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130537660177088582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 1062968266563715120) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825393673) (lf 783705504295010320) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 963870381587300406) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 140753998184566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 9372026940224896368670) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 9371954907919625748556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 9002686729286012026900) (lf 7449927719) (lf 7449927719)) (lf 3309881)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 954858784151683112) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 131955757547606) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 6789140491931134230550) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960827576452) (lf 3359103) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416622097) (lf 7379508371979579588652) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530437) (lf 11006148635) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735727) (lf 11140464678) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724123619464) (lf 1080980466318344259) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 9298059828740921819182) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 9076689898154307928120) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120958896734348) (lf 123154966773776) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523358271) (lf 131948912164928) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 6789077436038792790028) (lf 1892581) (lf 1892581)) (lf 141304291885296))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 963870381587218472) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7969822184643240591382) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 918841536971112478) (lf 112709673787531) (lf 112709673787531)) (node (lf 91882494649641645356941328) (lf 900814488709169196) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 8560262118987189125158) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 17046986878) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558569) (lf 9371954891426951331886) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 8559964864919107715080) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 129755526299716) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 783713201815928862) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241712) (lf 1144037459110920256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 675618012652552206) (lf 7315726437) (lf 7315726437)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 1135017065582231592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 16845471756) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 91270471270436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 131948911853603) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1130531062167699512) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 13288128560) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003734659206) (lf 1008885487810969616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 1008905279020580916) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 828737101985349640) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 135254426697816) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810742502000967812) (lf 109961766567966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 9371909869724328706120) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 108861181181966) (lf 15906676901) (lf 15906676901)) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 1135030259721961512) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 1130537656821645332) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 108862657576996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 13087719478) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65425170178103) (lf 8264961095818015064110) (lf 65425170178103) (lf 65425170178103)) (node (lf 5973401685) (lf 16846258284) (lf 5973401685) (lf 5973401685)) (node (lf 139104664330421) (lf 1153040260453302320) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 466965) (lf 9371729694952907980816) (lf 466965) (lf 466965)) (node (lf 4362575925) (lf 1144014369366474806) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 107761266884616) (lf 141302345490649) (lf 141302345490649)) (lf 2105473)) (node (node (lf 1035923583015338118) (lf 810742494416699432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 1008922871206674510) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 828743699055116308) (lf 16040927463) (lf 16040927463)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 11677319208) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906183) (lf 9298240000213807661152) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 91269531746326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 9297969755648862617644) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510599237781) (lf 1130531060825522212) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017710) (lf 1153012772662280230) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9371864819434403758126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 78074452492296) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 130854232637496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122056462221454) (lf 774706000279437342) (lf 122056462221454) (lf 122056462221454)) (node (lf 8523341855) (lf 1008922871206674496) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 828739301008605196) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350157) (lf 112155286831144) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1130511267736879112) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 107762206408726) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 10940039198) (lf 9731940485) (lf 9731940485)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003847) (lf 138001997414448) (lf 65426781003847) (lf 65426781003847)) (node (lf 13577380161132323242032) (lf 9445831935316424818726) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 3691241495) (lf 6715326490739862650896) (lf 3691241495) (lf 3691241495)) (node (lf 4362543157) (lf 9372080992216517935150) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 738665108900970504) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558125) (lf 8707908145663846449220) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1368227) (lf 810734798640676894) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 16912449600) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9076473702282449567758) (lf 7852630117) (lf 7852630117)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 13690830888) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 137998239137806) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 828752495148138532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81604190059559036492267526) (lf 138551552344104) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 6715425586424339398702) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130512371275055172) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 1153030364848504880) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 6641602564839673528336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 117659824472116) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1044909887320358920) (lf 6375989279) (lf 6375989279)) (node (lf 69826975227967) (lf 140753058660456) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8412526040113556504708) (lf 1080950779504345118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 138551887888456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 129751902421006) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178801))) (node (node (node (lf 2751602697) (lf 3309943) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 1144046255204073512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574799) (lf 130852890460196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 123156241842240) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 954858784151830574) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 16846340214) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1153051255569743920) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5973155861) (lf 100065222246416) (lf 5973155861) (lf 5973155861)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 70927023743073)) (node (node (lf 31338833174565) (lf 918828887084204072) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 1135024762163740750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7231952420594004721684) (lf 16577847527) (lf 16577847527)) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 1080958476085461032) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 16912449614) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 3375485) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189365801) (lf 6715398563727063498796) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327403610181) (lf 1130537656955863062) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438094895) (lf 8707836070477622345764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1140957193) (lf 918844288233209928) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 1135002771931004974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627905638600) (lf 1130537661385048152) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 65428660084791) (lf 107764488110136) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10330573028832359645192) (lf 9664200720) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1548461) (lf 109956397858880) (lf 1548461) (lf 1548461)) (node (lf 942181) (lf 135249057988616) (lf 942181) (lf 942181)) (lf 70926889394241))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 900818886352863272) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 138554572243056) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 10066722838) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 909820592747806859) (lf 10939924496) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 35737416572945) (lf 954857684640202796) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 137999849750566) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 107763280150566) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 16107044899) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 1135002771931119662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 9002983986652628320312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 532511) (lf 1080950779504033822) (lf 532511) (lf 532511)) (node (lf 17114325167) (lf 1080981565829988416) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 524328) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1130533257969762312) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 129752439291926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 94560953106467) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1008900880974069804) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 138004682096688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153054011731837160) (lf 1062950674377408560) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488019) (lf 774698303698042896) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630964) (lf 12080119860) (lf 12416630964) (lf 12416630964)) (node (lf 1810645) (lf 9445471630853560107016) (lf 1810645) (lf 1810645)) (node (lf 114852565098911132447113276) (lf 134153707094086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608610) (lf 918821190502973470) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 963880277192065096) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549)) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 1080980466318344232) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1130493676355878932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 7305739405685070168100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 954870335063883822) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 98967723868206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1130522267014070342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 16375513136) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 188425) (lf 9297933711458680799248) (lf 188425) (lf 188425)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 7305739390291907379208) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 135255903092846) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 117658348077086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 8855446073854818779212) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 675621311187435540) (lf 7047274535) (lf 7047274535)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 95661806960680) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 131955623329876) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 127553281785876) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622121) (lf 8264925065921484406828) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 1130504672546062372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 9445831934216913190948) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 13690830915) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091751) (lf 7822320302841473335342) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 1130534364192292972) (lf 123159866671304) (lf 123159866671304)) (node (lf 13798700558169410289718) (lf 7969885253729721565240) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14765162636) (lf 9664315408) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 13690830912) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 9445777875628221857800) (lf 843843) (lf 843843)) (lf 141304359002337))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 12080021544) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 2056219) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 1153003976569258006) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797121270329483268) (lf 878296495940796446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91880723694654925561987088) (lf 11543248940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 16845684774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 130853024677926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 16912769148) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 108864805060676) (lf 1024123) (lf 1024123))) (node (node (lf 794641) (lf 8855211861385427648542) (lf 794641) (lf 794641)) (node (lf 70922862534705) (lf 1080987063388209216) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990819) (lf 8707836057283482812428) (lf 1990819) (lf 1990819)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 109956397858856) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 1130493675819008012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623227781164) (lf 140747555733526) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13758734477) (lf 112155286634531) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864341) (lf 8855446056262632734764) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 1130512370469748792) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663525096) (lf 13153894448) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532423) (lf 79169132494864) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 8265060178308352278580) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 127557845188696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413499013) (lf 1080950779504230430) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 1144024264971239496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 972855590743572494) (lf 15638241445) (lf 15638241445)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 1080981565829988392) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 1130512368053829652) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 8707691955289546227748) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 7527091332868290822190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1130538759688732742) (lf 1777753) (lf 1777753)) (node (lf 13724936101521842143284) (lf 1071975465952673840) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5972877321) (lf 7822203192758487072784) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 1008906378532094006) (lf 2056363) (lf 2056363)) (node (lf 8657838175) (lf 8707691939896383438856) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099733975230) (lf 9445831962804215513176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338427527) (lf 138549069316126) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 131955086458956) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 6789140490831622602772) (lf 7986798663) (lf 7986798663)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 963865983540641832) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 138552827412566) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282128667113555558440) (lf 90170020102166) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 7896017206044386557996) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530389) (lf 11006861348) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 972868784883105830) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731948684) (lf 14227767363) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669479) (lf 9371846805035894243374) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 6051171642093026263048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 118759604551736) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 131951059927056) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 639040) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349)) (lf 141304291885280))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1008906378532012072) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1130494775062216712) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 8560117995003019984918) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 107212987547678) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 7822320301741961707564) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1130538757541249062) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084186161) (lf 8781623047872106397734) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295670933) (lf 17046683715) (lf 14295670933) (lf 14295670933)) (node (lf 4362543159) (lf 131953073193006) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 9002686722688942260232) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 130855037943876) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 8855220868584682405918) (lf 352291) (lf 352291)) (node (lf 565315) (lf 16107044928) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7305586271203111387150) (lf 7852597349) (lf 7852597349)) (lf 3277079))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1144024264971190312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 7969741127546529169444) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789811215) (lf 1335336) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1130534360702631992) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 972886377069330480) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191810515078) (lf 9664004112) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 12080234548) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 882780298319101960) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631049378) (lf 918821190637289502) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7969885230639977381902) (lf 16443547845) (lf 16443547845)) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3162487) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1144037459110920232) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1130538756333289492) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 118758262374436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908618) (lf 112163272884288) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 15972810779) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980628) (lf 1071984262045827120) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 729109) (lf 810727102059282448) (lf 729109) (lf 729109)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 8707745983091911983112) (lf 141302345474265) (lf 141302345474265)) (lf 70927023841393)) (node (node (lf 1035927981061849222) (lf 819749693805658152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 14227767374) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 9932505108) (lf 16577798375) (lf 16577798375)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1135002771930857512) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125705) (lf 9372026976508780085344) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 8560036930209727168534) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 7379517379178834346028) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771141) (lf 1130533259848810532) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 7305739406784581795878) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 954858784151945262) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 8559928836122088685576) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 134152767569976) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122058542669974) (lf 783713199668396062) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292335) (lf 1080980466318344256) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 9395634188) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 5235015720) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1130512367248523272) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 8707745990788493377558) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743109) (lf 10603749406) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 9298059827641410191404) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 2056240) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107241) (lf 891813885987192880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838725143) (lf 711647910256951312) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 8264961099116549947444) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 6789140484234552836104) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 118760544075846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400995) (lf 98966650126366) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 17046683712) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 6125057700878335901710) (lf 7315693637) (lf 7315693637)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 34637904994343) (lf 1135019264605519912) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1130504671069667342) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 11006246948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81605370723237347941498886) (lf 107213926957100) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 7379508373079091216430) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 16845930564) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415253) (lf 14496235568) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 188437) (lf 774698305040252944) (lf 188437) (lf 188437)) (node (lf 1548467) (lf 123157382692916) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1071931485487235080) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634747998) (lf 130857722298476) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1368103) (lf 10603839518) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 139651399532616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 4899086345) (lf 3342711) (lf 4899086345) (lf 4899086345)) (node (lf 1071952929991475342) (lf 16912449576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1130511268676403222) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 134151425392676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 1335360) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 963865983540789294) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509781) (lf 17180917787) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298262528114529304756) (lf 1153052355081388080) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 466953) (lf 79170072215568) (lf 466953) (lf 466953)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 127552476479496) (lf 140752589668572) (lf 140752589668572)) (lf 70927023743041)) (node (node (lf 22542605918217) (lf 94563234840616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 15033172046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7305739396888977145876) (lf 16040911047) (lf 16040911047)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p26026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f2871c1851cd143861dc85ef096e0faa86fc3a921bb15ac0cf50afa15e1f4286dc00d003a175c24f83e0a1b31fd440950d7894643561708138a1a720fc3e750cb9022432c30850d18a461182867c5b50c2d43362d386a489a7134c266852ca19720fc42c400780ea395403b8e750be601bc6e08003000200140038261214207940cb87d10fea204c1f584b5096e0564864c3191d01431e0c08e76a18b043472f50c384c60792860c1b50bce164a85fc5a70ded42f61db85c3090e0f3285dc74b06e142e639186970b6140a64c789970cfa266a275c3c1083640a2274c4e90a4213aa7f1c0791fc542de23c84e6a16b12241e650b38bae127c8154f95877e3e52858c303212d42be3fa885b0c2542b620084170c2e16e473950ab806200b46cc50a98bde13041f550a7907e1eba1b2c06901210ca6301806d07f90c9e193836506514296020810f20cd428e2e58624807706cc01d5097836a425a850c1b504c2079406e87cb213f21e43da509d89ae0ff284dc011001a055284cc00d02ad425e2f3806103cd0fde1e083f6a12b10a404942ef80e60fea175c2ef06be0baa849c53b212315842bd483580f220d2847c4d507ed2a761bc837506ee2a72541d08f0f0e1e04541508f94ea1dec53b415d8a3e14641d1876e82b3057400c8158a11b0cec843508b8bc616dc369861110a2220c43b870ca11306ec02581d4a10f0d045a347018a7614142bd46fb8e02166437d4677803e02e47cb46738cee165c33950858a7e1e4c2bf5083831e04747cb50818af6158c3ca8580a0ff179430b426b844609aa83ec5db03b941ee36a86f8a0f31b542eb86f8a0ef1a94364507586ba0c4e2b281a0861b0c4c1868370a0e704740ab4f9184d61cc47c85071830605dc700506f8fea216a836c5e50bce3aa20e4c1b3006e09040e4506b823a04e2834c13705d1419e04e80d0a0cb1cd43998796a0c71b5437e47258e4a168439450619dc63b943548ee09f473e8c296505b825e416a82fc60503f122061df853b0a7a0f8a2c1c1af035a2ec22c0c5830a321602182c30511361f9e44087e6a0bb17f43b38722a0b7151c0c850598e461c8418f84e4a0af06940d689d0a0ab15942bd5053901a41464428870845306fc1148028a0670164819504f85f2079a826c5f320970ee41f45049877201941f5487390c621ca823c1bd0c0216c2822c125099a120a821c60100d607d2820c49520551efe3df903f910a1eb281ec8550fc321e43f0503b8c2a40e60f290378d42214281ac8830fb940ce1dc83e92063021440588830f5540be00c801f01e5336666c82cb18e940b6446882b910220aa815c3bf084a40a602383e08daf16c439b86d70a59409e2118620a04b17d4311502387220ed23a0c3790e8140861db83caa03f220c405501d85f228ca80dc1b303911d063978740a03301a40465017820e04346cf493b833224ea80ac4ed0a15404e34f822706e100ee16585bb0076072a808c5b9081e185a807c6f50ea140360cf83a9074a03e2805c56b07521dc2804c54307a2118a803c7350ace1c743b74f8586fe19243a24c1f8a72190c7c24baf983e2ed45d787771765307e8038c1f0ef63072803c77f0f0a30923a9c7330ea21d4c36a85d10b6102560dd80450bb20b7c0ed4093812a0034049500580d2024a801c05107b9400631b844087ff01dc1ff4fff9f0621021ffc3c109c2180c1ff4ffd8b9a0f6a7fdc1bd062a07da7e3c6af0bc218623f4c5bb03911e7e1d18fc684df128c28440f1814609bc078479d8fd21fac3ce879f10ee215c38785870c2d3fe616083709fef014409c4ff5823a056a3b9c7350ee521d623c852c8f431e8443a4ff38bb6014c1ef4ff1910a1efa7f7c6d50e4d1f162fc8fea8f471e8c3e24fed87820fe27f5c3c107f53fa62ff860704f93f8e1e08fe29f1f3e3c4114fe78c621a6a7f2c81f110d3f8e30383fa9fc318140fb4fdf823a05527eec5411eed3f6e09a812f00513f662a184aa9faf180c7eac3c107fd3f4e1e0860707fd3f460de860703f1207e44b881e9f9f14f42314fcd8a7e0e147e5c7330ea53f264428802906b181c0fb47a78f4e208a3eac88b0fa920c642388348f4b1e9441847c3900e20fc3e14f798a963de27bec5931efa20027e1c54d1f853f1e39a876c8013002400085b90796185c7e2c803110a214a7e1c38b03253f06318866e90d321a435e47e58fca22044464fbf8bfa1a6a7dec22704f918a62fb86208c4f189c2ca86289f7716842d3869a912b16542cb869a90d3225444b886890db1e9c4364fb99f06221a3afc7310ab619f43af4fb781da047407780289f6b0cac1b582849f67032c0c94fb1837e07041b84faf844e095a7d6c43d0a593eae39983890cd61d527d4c06f01e53e9e7cc83b49f4b03bc0d04fa3824a067a7d0c3c3078a14b27cfc47709893e7615c8f9b844e0e041b84f9991121fe27cbc193031e0e0c09c4f958bae0f82351c7bd0d43220c3e340f98d42167c35140f781ee005c07c4f9391421ff61da87a98f521ff2424c79d1092164a7c8cf8d0ec53e3e437889c9f1b22743ecc86f0fb13e2e1d387948faf225c3eb4f89823a00a27c3c47909593e1635e874510d6222644588889f07225c44a4f81844e0e041294f7f8b2621447bec88310913dee44a88970fed3de60678f77870e064a7bac43b08c1) (q (ReplayFast.packedGroup 6 0x395473e90c7060202143d7883f0f9e418c0f241f99cea07e486380590a0e0c0404285891caa0eac72f45899d0201642c48301010a1ec43fa88132152413470b41f983f239d21d5c58b0b0a1ebc41f87cf03ca096c1318e7d0d7e0bca0fcd0c700b2141c2d9858b0b1216141809033010a1ec43d787f5107e204c45187cf0fda1f8c1f584b503f239540f290e90daa39fc2e18e730756409a0fcc1bd09a206f42d98e5f0b7a39fc2e18e73204e1a9c35f86c521fe42ac73e8e8304b61a1c0fc878b05e21b8c1a145bd8daa440439345079cf616fc73983bf0a0e17e487d45079cea39ec2df8e730b7a39fc2d985890b0a431c02c83bf0602108c24f82fd010a0f847fe87b1009a1fd440983eb096a141c29e818e813739e435d809a90cb22144258592902b1a0461445ef902a3a042f780590772172431186a70d7e1b1473e8e831cbe1d6410d82051cd239547fd81bd03ee07d470b82f104b642a42608811107e219443e86890b221c4240ac5f71cbe086c1028e691caa0c5c31747a18f42201a3e9c88310ed1db62fc84190e9b173431246bb84ba39a435d87079caa081472f46e9894e0b8437e46d182e637c235dc5fb1ff61a160b38e1689bf05bc73b425d8436397a04dce7904ba026c87a8e770bf2137c74090f91cd2089472a81b500ae17c4252c4a50f5e20fc3e781e50756096c2fc8e5f04c60bcc73e42259d02172464c81bd03ee188c18786bf0d8a089233dc1b500ae163e2f8904e89bf43d473b85f90782163c72a8057094a1eb44428803030a39a426f90fc8b1f17e40de90f909a339a41e5c31703ed08f61db80330799026e12e8e79013608f472a43ab8d7e418c73e42f38c621a7a11ece75047a17cc0da80590772021481987ad0f621ebc44287f5107e212c40987cf07d643cc0f2825b05e63a0438385930c561a1473e82f58d7e17d434f42f38be606d40f2825b0772439a11ec301218d026e73c85fb037a09742e48c99013639a40fb8623062e0c3c35f86c51d0208963b68e7d1d061d64540409ba1ee39e42fd81bd04ba39d402c83b90b9218f464b8c95060202143d687b10f5e22143fa883f10061f4c43888130fc623d417881f904b6397c85590271ce60f341e58485088614d42688e810bde0bcc17a903307d610dc2ab84bd0a2e20e441e88371116211c44b886b0fe620542288237055e0ac41d783ab0d760d6c33d81b70136089211bc23d046e0d6a268c25b05e232642c78e7f0da21c9c39190eb09a20e9c7418771075e18c415782350ce11b462d386d10ce219b411a873b055e0cbc374458f8daa163c39386f7078a0f0c268874d0a5942ae35386c505660ebc74148f59cea016418080850f621fd440987ad110a200c1dc90e5060217ec0de85c9193244040fc88f516ee108c73983cd090a163c73f848d1be205b48558e168b1f1b542c787270e4642e426883a70ee1440618f816d1c2d43fe3628e83075e397a17ec3bf05f9439e2fb90e90b4e1b442c986851cfa1afc34f50ab89b23fd22c7c6d50e921bda12ece791cf6097487a8e7721ce395402b90f91cd212943d688851006163c3e284191ce60edc01983cd079642f424484df090a113473f8df11d0236641708303009241ac70b506384c6397a26fc3b720c512962fc83c1193202140b7817b005600cc8558e171be239cc20c85cd07c20f7c1fe8479094a115426f852c8b1f015c0da87ad0f5e221441f88030f9e079c2c785f11d021f1420c8e7320c700cc1e690bd0912418c73f82e11be1439e87a8e770bf243e47348ffb21cd43f673990fb88320fea81fd03f100543e687a90f7830a39da831c033079a42f42428e7f0b96418a87ac5f9078210741fd425d9cf639e473a825d218d0bf602882fca1e706d42f981e6897f17ec7fd425d80b20c0404287b10fea204c1dc825d1caa12fc872ce812152385c2fd904d9ff643c2394c48509420f3473944bf80b20c0404287af107e1ec43fa88670fc6097472a84bf1c2e1ca418b8fef82da39a2394c5fb0c5f06f40fb44bf8bf606f47fd831f09b239a40fc872504b61d5c72f84bf1d061d9c73e862d0d5617ac34444bf8d6e0ebc159425d80b20c0404287af107e1f3c3d887f510260ee40da85f304ba3a0485481e71c2e0bc425f4301805600cc0178300897f3a042f981b5077232643d687b10f5e22143fa883f1096204c3e783eb03ce079425a870704b605642c9862b0c5a39f42fa869f0d4a1b0c1d4856b0edd09762f981b500b23fbc70b83750f5e097441f82f10f9e079a1bac08502c200ac01983019be239cc25083bf0b9a0bf621183e084bb17dc2f981b50772325c64a87ad0f621ebc87288850fea20fc3538e5f109621c440988a30f9e41341f590e903ce079425a84bf0da21b5417e830104c2097413187290b2639fc73e87570c5e1b0c2388e8310461cf443786e90f161fc41ba835a9fdf17dc2f981b500b20ee426c90f10632056c7f787290e4e047473f87570da237c401780850f5a1ec487288850fea1a9c72f884b1146164c3168e7d0d863a0c39e83b30f1543c60bf8e68a1df1b0c74150ed84c20792875c3b90e4e417425a8e7d0bd60faa874c3b9036a17cc0f383eb05e212d439350e782de385a872c5f3036a0ee43d687b10f5e22143fa883f1096204c3e783eb03ca12d412d87270b4e1b4434f85930c5a) (ReplayFast.packedGroup 6 0x130418183ce8017397c1598d410a1e39e40018e751efa39cc2018e77212a02b40338dc100d639540348e1700aa43fc13080fd0be606d40f487cb0f9a21e443187b50f6e066400580dc8a1f39a405682b31a8201a40a242b39cea000c2038e73081639dc1598e7889bf221442f43cf83d2141c1f641f98b86123437640ad9cea000c20080ad03f239dc20584031a820eae73982fd808e02420fcc3b90006100473c8e5f05fa189c06f80910d4e37c402380411ce636640fc85df0bf617d42fb8e551cfa3a040da826300ca43fc0f487c90fa222143fa885f10ce21fc1ba8e7b0d8a3a0c3ac86890d1616441f3871086eb08fc2df844d0d7507e600184011cf2189c3538625214616cc2e48e7f1cf608fc22681f9100e20fc430864d0c9e18b439e903285fb350473c8003080e39cc159c09b0da10abe81a82b0815b02b473b81831cd102b60568e7481bf010c048409b8b9a026a056c2fd1caa17cc03281b51cd20ee400184011cf2397c10183751a82442c1d5859b0b3a16542cb85c91cf602b46e082610a1e07943e487c70f962214441887910061f743da84df055e07e46f8811d008600a404b90a101be065c2358fdf1cfa225434f83a3045a09ea0fcc5cd1ce616cc0fc803d079d0abe1d682af0c8e0aca056ce790756172473d85cd1ce616742cd82fd06ea35048858e551cd2397c101800308021ebc08e80432192097401480fd021e1f2404b8d99110a00e411f844d0f6602b21d5c2fd06ea35048858e551cd2397c10185f300ca06d41dc8003080239e41d58dc104c207943e887c70f961fd4441887910261f743da850f09be18842fa8e7d08d60fb407084b5032e41cc872450f81fa040404680411b310eae17e83751a82442c72a8e691cbe080c00184011cf232643d7811d0086432407e83ad04ba1f1c44187dd075618842d185a50bea00a473e80a501c6098c83982b309a61ac424e8e830aee143a12ec06504b93fbe3c885630afd1ebe6f885f182ea39a20a2c1691c2d002e070800b07ce051226fc6a7075a0aca1d5c6a7040603f40878d99075a0acc15a8263047e43ac73e43759caa39a472f820300ca000c2008e79080e39cc31383bf0b9a1a9c31285f50bee39f474082630b1e1f1c44187dd06ea0f841d6804d056604246cc43759cd212840bc8df085fb39a400184011cf20bf470b8e69000610047f78d41220a024217ec2fd0b9a39cc2038d4121ce0d9217ece790bf6000c20086248137128417e4007896a142a001ce790136000c0398dc100da350403b8e1700f2395402a801d09be397c20e85f9040a040c1ba87af107e1f3c87685f1211e3a02001c09b1cf239d4878800700d6395403380691c2e015487c8e5f1b82041470b819904c217cc0da842902be37c400190ff03d1000e1dc87c90fa21f2c44287f510f2200c40987b507d6037425a80030e52142a180c3ab205639ca003ce79013643c46a0910d1caa39d42f991131cbe01bc6e08055040a040c87687c711061eac0428301000e39da876c1b5040a43b2889c6851a8144460a083eaa21f1b5439041f98b9a172c0fc8e72a21b350403a8684a1e343c4034910b9c2e05a473450f1a1e23502884c5c90c621afc338472987561ca2883c5eb08d6412a87bc5a70d3d4326021808c8137432407e809b1a8243dc04551058086058c6f850f7808236640858e5ea193026c6a08e79219243be1e085f908420fea871c1bd106912ce021808a895f12bc28d84b28dc7019437150c99cea026c6a08e7921c643dc70b84bf1caa43bc21484271cee39cc864808b008643660bb8df0a19317cc03283b902ee37c408e90c907d62034442880321b2366401c9103a17a1e2c73f50d980ca043c72f8dc104c243641a550efa1ee385c04880431be243bc880c1771ced43be25f8e550c4e397c04880411b32010c0238e73005617cc03283b921fa0fac4068811110a20fc3d987cf21de43fe178834aa1df17cc03281b521e607a413182871cfa43bc05750fd896a43ee286850b0a76063a87bd0f7085243e60b58e76a1ef0244021815f1be1432625a84b72192056a87ac5cb0d86409286cc5f3036a0bc418c81e91d021f4486c90e0a1d30efc1f050e39cd2438c87450ef889a43ae35f8e7aa1d30244873c04321cb05d46f850e38852434e0c18e7684bb43cc2c782f104ba3a02863c0df213e203a862c547031d42e62cb869ea157172c84ec5f70c45418e1b5827aa09f01040485035a06a1f1a826c36104f540ce8778e7ca04f17ec7bec4270e99026e862809a91eb0c640ad48a385ee079a43ec45d07c513461df804d09a10eae25084a3075639ca435c2db06991fb626c831902b11f8e17084a30df91e2e170834c8e0f0d341a583a105af0b6c16b83708dc74384283858f836a163a35dc62d0c9917be3168f7c8b7b17e41e0841d2139162e12d80f48b130ee418190a921e6141e869881089a311741ef44a588b61154296425d89b2056a0fcc48d1cfd026e73c809b03f21c1c0fc85b30bf6189412e8e691ff6385c2528e730b7e39ec2f78e75083a137a252c42309bd0eae2e18e7e844b016487041f98b16161428381f921ea39dc25283ab0a0e07e487a8e770bf2089487143ab8b0a141c0fc90f51cee162c1d584a59caa015c25243ab83f217e40de84d121f207e62c585851cea01640fc85fb0bea))) (q (q (ReplayFast.packedGroup 6 0xf0426a8328815f18c43364035806a39dc86c859101c2000c72f8207015e385c0348e750bca00d473b84091f8e39f4021811d2072220c42886890c2e186486790110e223a0c2d986a71cf639cc73f87490c620efc253866f02721ed418f40af800639d401a8e77081203840b28171060216246f88e690b6e16e474086e91cfd00d62c880031cea05142028e73008e0efc200905f01c2179464c8e5f040e079c6f8906f006a184c35c86b51d0639ec2e9904107c20f7c24d84530a5a134c2ba850c806b397c0f38df1028a10042c880031cea1014739804720de01a404685e501c2417c1d5810f1b3200d406980fd040e42cc73f83bf036a0ee464b8c9510a62144442888310961ecc3e3880b10ee43cc0f2825b04be098c73e83e907da43ec26c8e810da60bfc860870b0c5610e43ab855b08e21a94411859510de0f7c3f88443046e02ba1f4c40121f90eae0018e5f040e06d46a0431b8ba613420f3c0e10006397c10385911cea05142028e73008e0efc200905f036a179430584a107c20f742ce85950b2e174c73d90350d6a385c309885111061f1c85881e51d02096c1318e791cfa1b3c34f41459cbe000c73a85e520be0384103907f10a2220c0da87c703ce0bc41a58144860306d42f283b920fe214444187c7101644440f3425d873e3e720a2ce75000639a412e8401080a39cc8728591008e0efc73484a107c20f742ce85d3206a051212ec0e11cd239d412e90e481c3000c73a85911caa01ac0708401080a0eaa0fbc8470fe5038672a81f71be20c6c070859100d6037c001860b08560efc021808b21f23f7c70b40e181c2204441f88590b22000c73a85e519320c04308886b04ea39f43578e5e84eb01ac0de90430c0209c413a8fd2863739a418d90d2863f0e041148250863739a472f8df10602164403580031cea17941dc821d20fe2144441880b07d612d418d831f1d010c6e0018e750bca0ee4180821d20fe2144441880b07d20fac25a885710c61fac43b8853110a21c4401884b0b22010c0358c992152385c08e907302b60e84178831b0dce3a0c35c83af06860b1c09c84a109461ca47398e7f000a00e4369908b0b2636643ab87590c56062c73e83710c0209c435246e78b2201ac08e815b05e2000c10e830100860eb41a182c70272121425084a30e5239cc73f800507921b4c2c9870d0dce18ac341863f0eae39f473d86010d821a6a18fc145023a0c7a2f8c2c7027107de72a80031cea17942f880e1102220fc42c91011caa000c82f86111cbe164403581bd00061abc73e860103ee0c54837c15f1c2d03862c8905d1d0201ac0de80031cea17941dc83eb215212d470b831503ee07c430080e11cf9417e2c880030b6e16e473f90b31ce539e6001909705e239e282ec06b079540ee3fa87d0892f087424b5039836a0ee43e3880b03ce0fac17884b502b53f7e0de8315023a3fd47ef81f1005215a40719037874a068218fc31f02b540d60218069011a047401480c52067152c7f0c43d08cd3f4e0fb87cd86160dc212ec3010b22000c2f2820b0c2e214444187c70f9a385c034811d04b90c062c880030b6616e41804fc7840e06d47e3826320711a2610386889cf306d40f2825b04c639f42fe8767219a41726a0cdc104c207943e887f510b6184c35a8e7b0ba6134408b47cb8bfa1f2a451c1b504c61abc81d487fa06e1852407c047084a0d920cbc2071cbd038612d859102b2056c0cb8011011603f40758dc1220e11ac407909f01c1217e01e90111f8a217a2c7c20b0b1e40dc30b487d8116003c07a4879837a0c7c7f04867862e0d2a33bc54b0ced0f2e0de83ca90c3180c8474829911620a242fc3b70b7242d2374c6e91ce51a2e1dc868a906b01e47e945918b22397a403c3b707991f762db86168f9b06d42f388a28f6b01343da47cb8ece1c823dbc075037a0c7c82f47b5877e000c2f2907f219e16cc43e8e7a8b2335040c085908da306f43da468b89720faa344c6b90c311a160da90c28b231a2473b8d410d0a35040018591082639cc2008e770da2128428545919a821b443448e771a821644342c4d70d09164673b868b1cd21a246a08003043e059c70b8077023a056c17883150632395474081b50bce015c0f387d10fea216c5298003043e16423dac31510691ec6050852c8f5f01cc7ea47ab8b72178435786148d131a2473b46bb82120212344cd411cea0164001840d0bca0ee410f86bb1caa1a2c7348689096a0fac408880b107e220c3e788590f5643cc17883490e2239fc1708df1005e193a344cd410d121b42388c5b720fd1a263448e170d1639a435d8e551cea350402c8003081a179410f860b023a1c4421784a100a204e41708e7f0b6e41fc42888830f8e43cc87682f11b8201bc0ad47118006103410f8a528dd31b542eb86e88d771a2c73486891c2e1ac618a834a879718141e5468b82fe3502344c1671a81193e08680848b7b1cf461345918006178c856450f8f6241bc30a44978d6a18521fdc7d10b261fd442743cf80ee16f2159c4970a5903761e0807709c20ff2056c5f900170f0406e4003801639e42fc800308020f0405680dd80da0fea056cd41001602b403b8684815b002c00184010f8a39e2005c0ad00aa39d41dc8e7905663504034806b00ce385c72a8dc1036a17cc00585f50bee39f4740826708d6) (ReplayFast.packedGroup 6 0x41f2849c0770f89423e2e39020a0fb17140e5506f88760ff27d5c4011f55417e2e684230c4941662fd8624a08b01d47d2504386220d2a820c60703e9092e16c824aa07b40847e28614a073043c0465035806e08e480d5011885201141b2500f8bb2076a7dac03f080a3ed40e5500b85720e7c1925007856240f42c250038b2a3faa800c04501213ff62ff86c89fe70e047d74fdf818e11927e9c06701213f46022806b1f493f1e2e781d89f773fc442986149f6b3fc4429907e9f6714842bd42cb807e171c7d982cb10121e8c0e54fb38912201a125c24b03a93eae2e3901b0f86201a7d2c5fb0b9e097631781f503b609740ec4f9d8bb6076a7cac5db03b13e16034808a9d0701140ea4e8180da43ba5e4c32d064e0bdc51a45f1807e201c0e584850be111a62f3820d03c91196232851d08d120963b388248b171a842c5863b003e2f222c5c5f300ca1a842c581e49cff19943644329823a0ca4839449d84ee202a159c49d05651a2e031868a8ea31b4c85e870f0ea2201231ac4b91c2909261b882490c6a027a373c05f0dce09948634e7d823a3fda73dc22f0b6139e642986109cef01040454e75894e0f8a739c59f0cd9027e04f82329cd3080c3714e5f895204e272ac8952049385e2fa85c90d7e188a6f8c5c90c45370629e85789b330e8c1b84d4186c2064a64cc06920e5325e2ff8fd4992b0ea42b581a0983f14f42304bc985e2056a5c3c041022d2d262e188069277128487448a384c2079244bc35d0655222e2e683da910b148c2bf4883808e21ee035809090f317dc31248778576049a0a1cb2102862bc2438c5f7221d21be15f8126902320447368e53040e3972431c54b031d186e29e84630c33148c2bd45858c36161430c485f8aca067242dc4a71f29215e0368fec8fff01b43ff484f8ad6068a426c43d014d212e1cf8fb4908b21142dc803d10a63f24403484780ba09842f381e4908b16e430a483f8bfe0fa2283c5070c7520f62e983da90770e7c19148398d86189a41bc0b1005120967dd87ca90470e84189481d970e06c419e8bc91692206e2a083830325205e2a0818e9023204473182031cb12046105821d1ca1202e30081f49007181c1f447ff8bf20fa23fac60520b11fce02e90a08fe31cbc60f425f8bce097a24bc5b5092d1fbe2f38fc68b1f179c2c743758d560dd23f5c3b921511fa60d987e88fa31cbc7c247c78e66403a3ddc54b1f651d1e3978746838f06cc0e341cd836607320e5c1b303950f261db83c883d306d40f443eb87720faa0f2c1b503c9078e0da81e28f6b0e947d247658e621d923b0c7310ec11d0e39787428e8b1cbc3a247638e621d8a3d9c7ff0f751c36423870c8f3b211c4224771908e20923b7c84710391dae437881a8e17222c385435b91160d6a3aac88b102d1ca644b87288ea3218c43d4593909e164a3a7c84d0b25145e41d85168e5320dc28b470d907a145a385c8390a2d0d6e3f7835a8dd317fc1fb46e780be441a36dc54120a91a2627f90928c770194879422588160892177c3c105dd18ae0dd907c839317040e44591878a41122c4c3c3200100ee10b803a8a1b0efc80144d1877e3ff2078c07101e112fe39b86da846706fc119449b8e6a1daa241c7350edd110639a877083eb06f40fa41f3837a07ca21cc3c3088107760dd81dc83b706ec0ed41d78376075a0ecc1bb03b107c60de81f087bb0efc1ee43e3877e0f8a1fec7390c750fe6399875087db1ccc3a743e987820ff2162c1c105890f861e2848283ab06ec0ea43df8e661d521edc3bf07bd0f361df83da875701d443c40dd8c0603721a1c075097d0c7e1d1900686031cd4805415580f23f42070c3bf1fe500d62a48faa80070dac1b383228003000473a803500ca395407081550006397c10e830082ab000473a803500ca3954070815506031ac47344155863e000473a803500ca39540de805f1b821644070806921ca047418082f103e203ac0aa430181c2439408e8591000239d401a831f1cbe0eb40328e55075612d41808089080201a443c8e81000617943ce8343058e060c09c85011ced0eae0008e75006a017c6e08591063e0c0404480651caa06f4070806907560c5473481751be2047483980e301d600a42d181f4875706f40ac80eb03e10c7e2c880e100d2022c0208d991cbe042c4ab4301800239d401a805f1b821644070806900064014048810f008e010c7398df1080a43140c68a51070604ac513419788f2138a000c59101c200043688e69079a0c02000c0031caa065c00185910756106c739841f1cee100472a85e7036a0384034885f202237c44298851110a220c40187c707c239a48818001007207946cc825b1cbe09846e0810f063e03d21f0c591079b107c86943ab87821644070806907f2135c73b80df21b10ca6071802884b3103c42f425584aa0d8412c40e1879a16441948e7701c201ac70b8063075639d21e6c591065239dc070806b006a0eae303841f1fd50ca60b58e1681c3385c72a80e121f10c7e2c88043000616e41db801f013a366401c83cd217a121486a8e7e846f1aa430841f78a2e0d6c0fb883c81c3164403080350006179c0708e810606397c10390970fa21fd442d859120be000c30986af046e39f2180c6070016164217fc1051275097e10388a2846f107c0f3c06d028b17fc7f540e1883e)) (q (ReplayFast.packedGroup 6 0x8ac837520b870e033c12b520981a60682903c3a106e148161c182e905ce04cc8b95203870604da900c52708c145c63219170a3ff1b7c43251fd87060642347c68f0d2616c2896c39b22590c262028308844b102c1124fb58b8e3ed233bc00f0ced46562eb9194a2a30e6c8a851ef8aa247ba11bc5e1046d47ee2db91c6a15b084c85644a78092129a451c05d11451d861cc8760a11f00fc84750eb80ca43aa8dcc5d923711d0e29b8742969300f45a4516986fe45a2882c387220904de2a38136a28714fc8a1493b80a224ea125c04b0495211e103884690c30f0443047eb80c61faa127c5d5049d16d62eb85b49f2b014c7ca51678a9a459a401c079100518ae029862aa3f306440c9809d1fb51d862ac8760a3ef158c1d18482a32b0f342a59194a3eb1e6c18051f386ce47c61ae8252a3df13c47cf51ed8ad60ea42414e75834246226e8c66504ad36e625b8db8909f152c0c944598752213a127c04b049e07721aac45308b214b2184c5e50b7241fc019885310a23f2480f880709ea472a183c30906aa0c1a234c05708d117c67e48ff10be116d60288e74846f16d411b4dc580d23fd268dcd1b1ba2087c1068dc49ba337441028dca9a37346468d82071a3d271609f81411389287650e8295148d47ae2ff869a90ff00347f541e590fe07928f4c06f01f547862e3803f23c1479e2e49030a3cb00fc2e3901aa3c701ec08d51e1a0421f0c80d51d582060212608c04b23c12fde2e491d48f4330445fb867d181d07e63d081f8a3c3175412781d88287099c235814313692c7e2468b1ea3bf17f434f51dd80e203ea8edc99b0f02261a820c0792081431e2f390c6a3b347343efc7df05610abe13182af0d09475e074869ea3ab1b1431142f58c620bd28e9c4290c4947461288672a06317ec311422580b240c411251cf875e240a863d1bb218d1b9e2d3867484bf019412f40998132040423586e6a39b084c86351cb80b20faa8e4c631208d471e2f18616923f13b4260891ea38b167c33a4fbb96ce1dec5b441c98b821ad410985e508123eec0e4450f80b21ad42da821f081a179428747df9fe21f7a8e1c3ad056947062fd81f4a37f07ec00051bd84263eec3f451bb9fe2214c30947c78a8a0e143e351b985be075a8dbc6530cba16c28dac7390c6e14b28d9c547014a02742968363032546c67e18049050546be0a4814f005146b623c8501095546ae1df83c308c146a6298915ea34f196c32885b0a34b1bc437985b0a3470e842b48151033d46862a885551759467e219842d0bf23f528cec7a71065466e1cd86871f2146661d0814d0335465e30e83ef085546562eb885b21d2464e0658194a323149c29184e6a31f3ccc6bf84071e8146362d085a30b4a1bf482d8028a31716542cf86750d9146264ea81a71711461e2508462a2f718cc21c516787160fe2893c54d22cd0a0e2a6917a84ff0a0c1b3827e8fa314c489387d0a30b1e448c0c6952301000e001827ca3070a8c3238868a3030e9c220517f818a3f0a8bec53f0ac61e3c2bf517b871606428bcc0c5031d223603881f08927124c4465177873a157c3b151758ac615f28b9c5d503b145c629c8744a25b0a34896516f8baa075a8b6c53d1fdd442e29d910aa2d7075c2ec85d507bd45a632485390e8d459e1c58fcaa2cb14e43e851638dca45028b0c1290921457e21b845090d31dfc434515d8a16456e2b0857e90d30e5433e855b10d14566251850aa2af158c3b944939056124a8aac65f0caa16c2899c55b22651d0e1be86e50e85454e41884c4a2530e2489440bf8a7a15ea059c0bf0165454633f8762816702cc014514f8a46119a448c5d321d11c363868890a29b3e9c3a1514b876a3e643a251498a4e119a8a3c76f089d45163c88580a287158c3c7857ca2830df41698742a25314fc894513f8bae0f6a89ec5410321447e1c3911ea2773e0c3b1513988f6049a89bc1ff1d3144a63c99128a26b1e4c2c051338cfa1d8a898c0c31f8544be061818c88e310dc238512d8cfe21a2895c06701f544a63318fcaa24f22443ce8572a24b019c80051238cca44860638256a23f1504882511d85c21bea434c8690ec5321e6258167190d44361d2910ca237180c1fb51198ab6445e21b9112a22b1a1c3b147e58e123052169c7e505a5444e3b18f8f08e104de09b81908ec31c243b051118a4212a2885c561221544360758312a21713fc2be41f38bf607ca418c831113d1dbe3b78890a20f10e429651058186064a881c251045619b2880c4ad095243fe028883ca1fb128c37d50fb809e075287cc5cf03ad43de0eb81d50b2a00340fa50f38a82064a878c0771fd943be2e790ed808a07623ffc4210ffd41f601f907d0f8642f27c4c06f1f1143ae2f981e483ef11dc0fb50e780e605125a4c48d1691145e23887a70a2d1276038849ca1cb179c30b50d98b4243da854c5db2151435626b8fd48f9f1f3c20090a70109427e027909e8be3171c2f850d38b9e4092867c5db00a609727fdc0751ff5433602785d905c6076a864c04d07b924ee20b893aa18f16ec81a50c38bb6014c1f150c184660dc285ac5a70b2e1bf2856c5bb0bc21abc7dd9034a153014c874450f8a1e0212267c4cf099214b2253c5db094e0b8c1f180c703b94286250850c90b7014442d46858bda1a1284fc5cf212f0b740ed507d859a) (ReplayFast.packedGroup 6 0x394a6a4cd491a9e07f410a8d3a9a9f3a8c0ff8d6c9a9339b472c82091a89350e6a48d43040208646a74d439a86083472b4d499d0a362c0ff8eb489c313840cf494992923a4474c82211a9125264a48d5d041635524a4c20d04123b12278c4f117510a2e4a4828aa4730e0c777cfb124720dc24afc06d02310a2e777895f051627e2777ca89141e0a744b64eb784ca098475b4949a5f62522730c2671ddd36862d085950ded213e062884e9187268c4d88287135922d66d082411cc113ee27d8ba0915f22d4457916511850a2e143828b129d13c62788ba0a5ef415c0d481b1127d267697b899f0512267297bc28f053626aa4a6c341066e2532605c4f709f6302a4a4d2f712b60a6c4a452fb85420a5415389f2a5f313dc5d45219802e486297bc289051e251a4afc291050e257a97ac54722094bce2d6859b0df94bc67ca916f21121192977d08921f6063292fc5d90df107762ea81dc9b270ea439a838b1f62497a0bdcd151b5205ec6c95017a02e34540858d58820f368c0838d68a55b019c95680f2a5db003c00680f2a22f01140454f939f261d827ccc55b0cfa445a7c6cf99204509a67c68268a46f0e1c91b52eba53e022a5fac74317e94b9619d8bb0a48708046bf476587321d927e0c0a91f8530761bc87448e8f013483342d385a61d1a5f5c47d0a591b5e30186d697cf148c92147d58b2a4b923a3c37d0e8d0d6e007801f02710b2614191b10271090e3ea835b0592090a567cfc10c624b8a561cac317d62b4c3238c1c95872b3c3218ac2959f2f9c56740f5803e006407a52df97624b7c5bf52e9873e3ef2240c481097d1bae3758b7ea2831b9429b812b22812fe62ac855b17f11d962ac8764a5cf1b8443252e58b2e1a92591c67d16454b8e2ca869c860b050418252e1857e0c9296fc32f16bd1c761d1871ca5bb17e42d8430587321c241828760a5b7175413652d980964b5e2e781da86af0864762426d808a076a134c26d06ae09a296ac5cb0c46168437c52d38bf6489a968c5950df14b3e1cc91329f3b014c7ce52cd8b961be2965c0110032022a964c04b201d1bbe5bf8c230dd71c2460945878dde161c37551f9872a44ca34bc69723f149de796927701a105360a68458a58f18c4300869a9e5b005c00680d08deb1c947964545870a1bd42a283dea58b10048474be78c922f9a426c22d01722132961cf9508c94b063bd8ad48b4f169c2cf8726a57f174433752bd853a290a95dc07504fd4ae60df81bd04f936767638e5d04823672954c2e5255207623b2c7090ec94ade2e48623256b167c33752b3829a051c01452b1a56201d413d52b1850209ec957c6010c5d483e9078bb090eb150c43a52ad801e022a731ce6322cd367e9568c2081ff35646e680ff1b3d497e2a6912724be18c418051938a960e0c8c952ad98461dec5d852ab88fe14b291ad2030706152c3dd8677246a47f28a9c5590e121d8427a84770282454a954c2e50bb20ba2903c2b9240d4a9e033808aa5434a845d852a5842e3a6269dcd4b1a76085c6a852a38a52147c25552a1a4ca308a89bc56b1f41398e17082829ca3153414182e107bd34f669e8e63226e357269ecd3d041a086472852998c3a1b22889c55b22254916922929914854a7e033806b04f5497e39991ed060215ac2fe925ea4cf499c5d85217a42e290c1488b00a53b358c74e81ff1cc94a461c082d5252134f669e82011a9149ae1c081cf24d54a6e2d185a90d3549e61c081cf24f14a6619c8b7ea52f086c10f82051d45363e6c782131a8d4a562028d7aa52737ec0b08e2ea523091c1b8528f833e01bc0d0528d870204cc064818ca517022c73b804303194a2644392879f061d82942d283187608746225283987232e41108cc2a503409431185f70ee549fe2fb8722a4fb0f842964c038d02300a43ec06710f949ee0f083391a951f9e034815a860f1f9c18352798082094293bc01102b549d6140827b0c0249ce035862ea4e3100430b526f8ab24542936c3a51f3549ae06482509f3f13d47cf5269829e0672907d20f18411c7638e8772a4cf0d0453952658efe306a931c5fd0e5549863328254a4bf3e843a94699874e1a6413e925d8c0a483288ac55b2229496e02684aaa4b3070491c52578d2a0c0292ac44d1e0d494e28c914ea46f033c91b5251881a3c6215dc2bb1f3548fe077923e8edf136428440aba2ca1dbc05551938266464a927c6d303f14936192924b80ea07d2924cc1309ea3032923c12d026600a2922c33716fd484e2a19212a0d30e0c83440ab8a7219240555243887a487285cc59521710cd60f083351d2149061b583611cf548fe0768028a47b067c7d1815a857b0af425f41f983f22d2291dc2e705d2013c0ec4ac38c8a2b0a91cc2bb005148de2a58194a2bf1c6c8af41378a960e0c09b87bb03221ed433b9235825a00a2919c2a705422812918c27d244e0a02917c43b087a08ca916c04d086548960c89225032539ee7d88e7b06e148ae0258fc6a45301c41e5522780e218ba912c04901a1488e0c981910092419a910c3bf078210aa90fc5990b2a1c9a90ec19f034201bc07a521b809a0f8a90cc01f02b5485e15382951431485603581f0a4270f4423040a3814608ca908c2d506e1483e3c28c1aa41b15ac1d48772a3f31a642d8515f8e2a16c2837c54723f102ae055915e8457)))) (q (q (ReplayFast.packedGroup 6 0x236c2d84c498a3e43ec09c910525952a0e5418ca9043a329a541c20b040e32e2341c6830cfa23548ff8a6694872a0c5214c47889a29721d7c3af148d310e39b87350c0a0c5c3914a2794aa29443728a268fd7432c3f54a439496290c3bc8a4884130c8c104901c986301942c74bdb809e425a493c853124e21925e5cbcb0d021a1c5ed4bcb979e19fc5e5405d84c6284202ac40100ba30c40708055186731042038cde80ab01546724c3180ba01542008943215219342508c41179305cc63849438a56147c2318c1108c119366728c41081633c2306c52b0a3e18347ca84628c1b0dbc1b18dd0850b4bdc82b8983034e250a0f4cc41081a339202ec05d1f3a011496b805502874cfc679405d80aa33943068bc901fa0154326933f03d201a40358067003a100439c87370a4a147c29481bb19e643bc2e782350b6201740a186a718623a141424c318b2a21e480a4285a67e0a125e4c40101251936306805508023e542ed88a301c2024c0a1c23506de019c035806906c603f48918ce500bb0da41b7827b0e6a03e4200805d190214941b4836f04f61cd407c81a306da14a43268cc318ba329c66385f7065613b40a1464d995e14941b481a318c61cd407c8cf904c21494294846b136a04fc5908cf310f213b202eccbf18c632bc02e8cf885f70da41b6832b0a4a068c17d8c7b190a31f462c826108d6080c50942fb85f6316c62f864d18c90bee5e48ca9196e32d426082fb04ca2bca5e4c14319ae344c326c20309822f22306c04508020242142ccf3197e3344657933b0bea080c1578cf883d3337c678840319c907561b7836303aa076c2ea825680ab100402a935b188101569ae8055080210540f48285043e08343068fe3195518360dd85db262a329a142c1bb19be176c45193150bfe32bc67c88a30bbe0a14309849f8d5e32fa142c05710a21a8414243fb8c5a1aa4326428587ca4d3a0f4c0550782100439c852b0a4a147c0dd85b30c1a4c5436b8caf19be0da41b68f9d21524cf416f849f0646334c92a8d0880ab0f0439c836f0a561cdc29283690a3e1cd41b681bb076e4d742dc841318864c5436b85b10bbe17fc623805500ee01cc03683f518660cac1428c31186e3134624830304ce06d45798af115f207a4341870507f5311e9ae841308024004620405d8d5e081c02e82ae98874d742078413080217642ea85950b720edc177900300aa01dc03c806d186630dc6218c47189630c42f3934d189218b4133859326ae31322c9c1b50da60c0c2c9903b03d14d7e1328a90a6bb4354679535b80da400286ac1bb0b9e4b72395c7370e6a180c3954e5f8a3e14a408e90d51cbd4c5639c873707824c529aacc810fd633f27e2cfc526a94d5e39b873526ad4d662028b48a6af180c26ac4d50e414d562dc841304794d4e3578612a6a3015c9a7ccbf108e1a1467c8ce521ce318a99bc7390e6a4cda92fc7370e660b7c92f534d8e720dbc1b487350bfe439c13d86a4a693136439052dd8e721cdc1e092dca15f1cdc39986f6962f176c39b8733269119ee857867a96232c5c33e8b109a2b3454854534b889a40829a4c49f0ded1cae26a872aa68f0be41818c7ca68b1ccc39a8794a4ff1cdc39a927ea687128c37b493b8bb624ea9a0c4d721e14cfe672840519bd4cf62db8cfaa67732bc0328ce4a67315ec83253378bfe1a92688c5950e41228e39c873703760efc2ed85b0892f125c3ee8d108d4717cc0fd88a30d464792047c06b011d406e11d901a83cb0174103826103c9366e11d8d9aa66b16e4202907ea667121c2e186ec83cb179c0f24fb7874a067c7db81a0a663067c8c452c985be4b22997c06901bd4cb60628464a65707f474e50498be641220e6c03f03994ca60fe8d4ca64f071419f8e5ca64b031c12a4a0b8c8e282a991c54103293e1e29d84ff1f0d4c8615b8304a63f0a8c1da531d8bf20fda249c7430dca124a932c071238144563c0926497f315545fc448187364452161c2c309014c6e0188000a31b16548c6458b80de162a5e4c13b17910ca60378328a60b0e0c923925905d90e661cc8aea9d6f084c0fd8eac9d2f135c1f44e61872a0e441c78af89bc706a44594dcf878206f49824dc99cc237246f182631b9d398675b8e611d2d4c6610e821b041e351298bcd5903fe3a5268ac49f05d1040e07f8103020234521f4c07707d14c5630385b09b1711746c543ab8756138a989c21903fe3ab2118c23107f935966b284051acd3c2678484071e214c461c283dea61f007c00880d0a61b07ec1088d4ca61715341ef5283841a329a66accd525054a162098f3099ab4a1410d821f19a9486e92381909293486c4a453098e4613b2983c5d50ce94c1630391b6a60735641048e94a17f174485f8674a603172c2e782e6a5ff173487452fd870a394297dc70917514a5e1c291a507bd495617c8a38a4374a5c90d8207043a352a90dd2971aa2080c6b646e78b321b9a908c38324b20ba417381bb248d47162a584609d0b0b7474250ed818200a2742c0e11d093ad62ea90ec9d3316548e24e8585be12c206ed20d075203740cf4e6da4aa3c6a72ccf3f1e9e10346be4e5787461dca6ccc5d30799362e2e9921a918726744614d4f80da011404742d985b248426a4c7350572366269dcd491b16353c10082191a75362e6a48221041634ea6a7cd3f041a) (q (ReplayFast.packedGroup 6 0x2431f8a3a82f30da41b68323064a01e472f405b8132339486a8cf3041633ec0ea823519be16e461780550e5a05e465790e300f21b441788317190233f436985e3036e33e424e8cbf18c61ad402d861110a221643e990a70e1e12d425d883f19e2107c6208033043e47520dbc5e30da616e41db862d0d5208dc845885310a21d743ad84df1f9221943e983fb0c9606dc00281b90e1e1114224873f03ee201a0bcc09919ca4354679820b19f618f40ea823519be16e41db80550a3e14a40da85e7047a074c15a817919f218b4354823710a6137c432864b0da61b7c67e93570d9212a46074179846a435467985b90782015429281bb02f2214c7e48c5918aa32fc35a820703ca318c039809d266e00a47db825b205e03f480341798bce05e2246c6b5197d0ad611e90d519e6179c2dc80550e6a31c45a48fc910a6184411b86a7112a33e211ed0d519e6179c0da85b9076e0f0402a87390a561cdc292851f03761b5c5ed85b119fa31c42ff86d3169217bc67c420b8132339486a8cf30782337c02a87390a561cdc292851f0376176486693150dae16c463885df0bfe33e4354925f19fa32bc2dc836906da3344191820b05f219ec51982591882107c67841d59286075462a82b5047a33d215ac7390e664c1a11eccdf089a2b1411f8cbe83ab026467290d519e6337c4a180551822012c8448cf503b20b1c2ec8cfb047a0b74638848d1692075440288730b0e190c3228ac4847b026467290d519e6012c0ec85d919f616546088cf519be16e41db894300aa1ccc2f5823d14fe1cdc39a82b509aa33f215ad1fb0da6178c42882b513fa231c31f8848856b190432488cf109108f667d8cdf0a3e1ccc2948cf10952121c52c8a010c9229aa0fcc7370e6a13520eac5b9169207e47e4858d1cf105e665f86b50c2102660bc8cdf013233cc11e8cfb03aa0ad22f5ccd105ff087465f41d580aa30442ea8cbf043e08741038c4119a232bc022905d17b6075467e82ff18e10ad667a809919e60ad467c86a90c5a05e466f823d19f616e42f283b900aa32fc364821f043a081c6208cd1195e417467e86d3124e08da15accf502f2337c04c8cf30b72179402a8cbf043e087410386b518823344657905d0c0233f47fd87eb190108f665f821f043a310404a8cd0813305e42e78cbf0132433485792a324be334410d8203188232bc2149058813301544a185cf047a1c4467c8cbf1822315404c8c630e721ccc33686c507ca1cdc292852903760ad42fd85b10bd648a41a18cfd123e32022f5cd0310aa32fa15accfb1286173c11e871119f21ce4399866d0d8a340c65f863d19be05e402a836f06d2147c39a8529195e09f4131820319a2427c63884b1091a2cb458788e70eb20ad211ec5cf19be05e44a180550e720dbc39b83690a3e14a40dd8cf50e7a33e42f5862d108a16c42fb85fb19fa32bc3828c55197e09f4131820504063104668823d012a427c6318cfb18e212c42358b1e8e0b06d42df83b90e6a113462c8801203e2124824870517e5211600a8fc70e7a337c0bc836f06c6147c2948257108a334484f92c918e212c467d848d1231211665f801d06de0da410d8203188232bc11e828123811cf667a85cf0e720dbc39b8363037617d42d880151f8e21143618cbf04ae340c39e8855a39e334239eccdf0a3e1ccc294909f259231c42588cfb091a1cf448d48458e7217d439a869a8e231ce439986bf0cd91aee39c836f06d21cd434d80f90c0209ea24bc6010d4908f6033823c875f043c73b42ff858e493a11ec10f222d05e666f83af0b9e0bfc2df823d007a04a44a180550376125c85784852546201c92f880119a2407c0bc8c41008a10a41b2887926a9125e09487390e6e147c3998529096233ec529848d14ba29ac46986430b62187453343af85fe08f4094894300aa147c3998529075e17642588cf30bca33ec2468a6b14b2190c42243af99e6179417f823d00aa1cdc3998cbf0d6a0eba17fc23d1286015439c87370e6606ec67a85d50cda1a9c17f8cf30bca0ebe4228485091a1bdc67d42ff8e721cdc4668a52856b1ce439b87330376173c2d885f70c3a19b47b1423d98e2433424b804f06da08f4679909f20d24b5a11ecc71219a14a428f84970952250c65f8485075e33d42f290cd19f6170c02780550a3e1ad430a88531f9208f462082b505fe0b7488290fa875f433467d8055075e31047e28710892f31c44a18055092e310402c803310aa315446d8cf3266a216485386bb197d236e84f88db188e33d246dc5cf0e721ccc626866c90ab433467d85c31286015439c836f0e6e0da439981bb182233d465f88550b9e294c46d88dd0b6217ec2fa8caf04fa33e41318a1e91b71ce439b873d1a064d14466c61d11b521561f283b90e6633cc21785e50d6a29444668a55149a185436f863f1efd125e6388cbf009e125c16e8c48892f250c8668cfb056a33c42438a68856b0ebc866804f00aa14941b482b519e610a48089330856b334467a87330bca125c35a88550fc20bfc07e83ad149228f432482b485ff14941b4808b00ce01a463181a105fe320262cc03926950ebe8668cfb0b861ce439985d51d6a19b45ed8cbf046a1a9c6688c4d19e6316467c86c1075d31662f280550c2a21543f0825f195e01ac88b80fd238531366688cbf0d8a0ebe1d78d0291b7) (ReplayFast.packedGroup 6 0x16b41e2860d07161e4c2b0819107f21a940ab87210fc6128c979900b1206168c2d68721091a069c462864b116116f63e985bd12091f4e3bd89028f9b08440fd82131aa11e862f589250b52168c88686a48edf3e841b1836f0ed30014128475d9ca639741028d3e8eb73a441008ec48eb3234446e864911911cfe39f83b1075a3baa39fcf2307663b0239ed34305c91cb67328e8d040e396a370c5b9007e084c81e46a381d640da17fd29b05fe161c36b892485ff4a6c37082ff0b0e1a8a370d29b05fe1da439685770dc11cb639a8fa08e23459c25182828d4715ac35183a90a8e067c3b791ec893f127c499470f800a094a382c3c1077e3cec7a584051eb91b8e002836f06c6094a370c7690c1a1e6a36fc0eb19291b5e0d88de2837310346ba41b7837206da368c661224d1aa67478f0103f63af212ec00504b91a8e39a91368d070e2433183ec8cf7071414d8e5c8c2f185c7848d6c8c9f0f0c1df854b018a118a325c027003a0bc419b87090282056c71d46418716065231fc54b22f1185e6b2840d08263c12308c3792299183e1be8fa70e851836399854d1f4117be6818fa08bd706c448145df9ffe15ca2dec9390ef624ca2c7c54120aa163646081a71205127e3c28902878b14fc39983c3078a127a2c5c1a5035a22ca2c3c54105690bfe17f859b0b46188a275c005193e342c6878c57215a3312222c56109c50bfe22282fe847b08f476b44498ac21392222c449078211142758403081e3d022c2c5c1203513ae1e083bf1e5e102479944df8476479226ac23b0d45127e2b2852c891b23ec0d388b888930f0479f84010b46166c31283bf0891122e11c8dae88933cc42028f4e888b10042d1859b0c490fee2a483f8879314f48d542ffa442242a17cc41325290ba62bb85751f410ad639a85631f41097e020922c847b3bcc2608e28846f0c3c3e6420b8b2a167c338420980d6037a0fcc5d10e9241ea0fbc6c904aa2aea0eac1d513510796255913f095906e610981b883c7084c4d441d58c1e27aa0e9c53b0af506e60db82171d8106de78c820f1dc105e685492030c55015631892e30cd900be01f8806800b14a429287370e72015400283bf1f2a176c451802f19e206e466881b7090a430c65f81d319e608740ea8607208e18146728cf91cfe33f427186af02f107560ea84eb030a31020eaccaf043a339499d86e30fde33f42fe8cf883a7001465f81b919a200bc67888a300aa43542fb85fb19ca33f47348cae836f06e4668802f19e20014451852506d20db429481b719e643542fb85fb09c60c8c0b8817d190206146388dc5188106de0dc8cd1005e33c40db90cd02fa31c20dbc1b919a2001445185df00aa33ec0db82ff0fb906de02a800511463e74163802f19e233ec2db81b719f2214c82886ed0da633f4301860519ca32bc12f8cbe837300bc67880051f3a0b1c45185db1f2a015428f852905be2f6c67d84ad18e2430c24581b919e616dc0db8e7f03a632fa0dbc5ff0c0217f4672933b036e33f20e9cc0f14d21abc1038cf90c0232ba0dcc02f19e200147ce82df19f6176c5ed8c710916147c29484ad2152228c39a85f50c3a1e8467c40e18d6616f204cc68b18f900be017809919e500be01780051f3a0d8c1b684230136345204cc0e119f616dc04c40e1962e001204cc60b005e334400288a30bbe3e742ed8f9500aa0d8c399873506da1b74174893b09423394861902b0772310466a8cbf00b2185c4298851203e412c04c8cf90c0217f46578c3119f9026630586790d5e39fc53d868314f900be00288a30bbe3e742ed83bf00aa1ce439b82df0132411c0708cfb19f216dc017849f0c2100be0028f9d05be33ec07088a30132181467e85b70da6181c67285db17b631c4163805510a6216482890a70dda12148158c41197e087c01780590c9d038600288a3013217ec6794099800a228c7ca805506de0d8c2928369037233cc2fa842304fa0384313860d224602620dcc1b9000a33f47ce82df19f61b4c65785db17b631c465f88a30bbe0b1c02a85b7040e4394429885110b24144350901f214e1bb442390b1090a318c64090a92056105c6208ce5267600bc8e58085096a03f42c541b9800a3e7416f8005114617f42fb860300aa32fc6728cfb195e33cc67c85b704bd06de36990e120a61bb20dac709150102ee292851f2671026605d809882f312dc5374099a43a462202dcccf06d20db42fb85fb19de08246564009843e4a0a002c09900aa1ce41b7852b0e6e14941b4851f0e661cd40dd894319ca337c1e090d519e607540028cf50baa19b48aa93150dae32fc2ef85ff195e09f467e8cf9040e098c3d58a21142221441f786a1142e1c240f1400583aa08d466f809919ca435467985b9076e0f0402a87390a56149428f81bb0c7a082c67d805b19a2001467c862d0d52178411b885310a2137c3258cbf0d92087446a88490da61b8467e8a2d03a21b5a002c09919ca4354679848d03aa06ec39b8739013233941e085ff0b62074c0e890d519e6016c66882ff041608d402a858510a6214465f80050bce32bc820849d04b6318c0829006800b33ec66f8fc9169231c467985b9076e147c3998529001207e467884a9217a121c00283c914d628a431f92e6801333446798cfb19be16e41db873319fa1b4c0bc90e3195e06d42c782f91092))) (q (q (ReplayFast.packedGroup 6 0x3f413182b080ab337c00280010e721ccc39a86c10b2631042098055046a19cc56792bf0886096c67d908f10023f24350885308d216ca02ac4130d820014000803f0e721ccc39a91e10fd2110c3de8ff100aa19b4350885304b617442348cfb0b6747ec2d145938b2600141b7852b06c6147c399846323a1164e2c986bb008240e22c9c0670d75023e00a804106da14a40de820900d6023c1b281270165163e66f8cf50b26163c2f185e70b4733f46218cae8b270174679458f8a3e14ac230800506de0d8c129858f267e104c0008c41042601b42c9844d0b37413c62a45938d9627f22c7c00506ea00022a7c06b209d137e24286fa86eb1ad42df803f047646f2056c54f17b9017600a8d03000a1ce41b7873706c601740de85fb0b62189c5fb90a30b9a1b0c12980ad197e337c00a851f0a56118439b8739037a16c42d98c4319ea33ec67e86d319f2001400081b3076e18b42f4884910ba1ef41ba84df18aa08448528c40855f08fc62740ad997e01742fd8d030c4e0dbc361836905024704035800506c62fdc12981190515018601f875080bb340c39c836f06d21cd4157805d0bf2439c361827b0d3901762fc806117ee428c65f876d015a0dbc1b4827d000a0d8c1298cdf19f201746788411188101762c785930476193c02e8cb28b2714a428f84a9000a322c3d08263161d163e294851f095227ec55b864f0f4101869ab836d06d20f3c19585f9000a0dbc1b1876d17ee428c312923104a616cc65f83031942322c64f8ca518f2324465182630bda18b403083b70b250c0e1b68369065632bc0fd858f0b360c0c67e459b83f632142d18c828b1f28344fb82630c190abe68185a90b36189c35386c30d8a188484a80fd0b1a32fc2c78cf9195e0194157823b19e9188600286210c5e193c64582051869193e0fd8211186d18be0028ca7191a07fc61c4621800a0dbc1b1825306d209f439a8c410c42295c5088a4f13f61a1c3068cc68c4330cc04d8bc88b37340c2cd85bd0b5117ae5e58b11161916f6294852509c600141b7836306d2189c36186c504fa094c65f8caf0b7a17ac30682631422284c1f38a168c1b0014650823b1a1d17ae00291be8b7b00142d681fb1936328465284b704c62a322d6c9ff13f60f9c50145a9995a0014649836f06c60da43138cbd0d861b140fd827d19d6094c67485a384c608ec4f9459b8a4a14a493f858b06321394672927f05e217dc2cd8caf0c761f247f88bf720be32fc2c68cdf09be33d22cdccbf0b1a163e0fd8cae8b1b0014000458b8e6e1cd42fb87208a9f00fc7e48ff1005e1b940e5410b84c6042c1e044f18e6e0da439a836d06460c842fb9348893f001439b83630e660db42e5873d25990f260908fa306ba06421e2c015236246ba1e1c47909fe12a21e0c213047247621dfc015016a43b217fc015017a20da174ca2f067a291a011c4f100450b8e00a85d523910ad60089098804f3d446d4844d1e61008e5ce84f51749005600a88ab035a240a00ec5690d45005600a890b0bd624942c78015003a1ccc1748022803b009c00e849f1255007601385a3002a166c31085eb124a1c142c785770039009e3f78015004e1e4c2c7857505fe447c32782e906d20d8c87983bf05c6043c0d082b4877f16a42cd86750e1e33d2171c3c1077e162a013c2ff0b1e00542d4859b0a82447c327857f0ac2142c388854e8047163c29f857f0ac20a0c8ac9166802b008c00a87ef0b1e10a417f86cd05fe163c1748369004e0c4c15ac5bd1021009e3c9858f0aea15dc21482ff0b52166c1e183bf021e1b243b78fcf0ce9008e3f7858d0b1e15dc2ba860d003b0ad43ca40158fde163c00a801d0aea183200ec5a30b5a163c281801522fa1c84013801d078a055c28283c90046459c14182c905c6046407d900b0c5e1cfc24688ca802b163c28283c9002a163642285650b191b5e28f85250afd00562cd85ad0dee163c01380150aee0ba41b68363000a0b9c09c819087930f041df883f085e10b436b86c50fde1e4c1e4859b002a447c17481d9000233d465f8c4104221d62408c85911f11b5e1a6834b107e0efc1e0842d10221b5c432892490f30e8c220486585fe16a42cd911f0c9e398c2a74859834e22da408d1a3102221562b288458a8215fa41fc5a30b360f041df8623085d204690185088fdf17ac492475b8aaa45420fec81103fa083c10981fb1d4507f63ad81fd25491fae10780008fbb1ad483047d39ab2083c6b447a1800a326c648848719451c3e48388e10c922432365c005000208ec65f45ef86de1c3a2dec5bd19f211ac63145bd878233922c5cc3319c9161e06384628a9f19d4365448d80024c3498b42ff8bd624942a0854f05fe1dd42bf42ff8bd624942c3858b120a15042a78fa1000a0dbc1b1848d05fe19e42de86c10f42094c1e488b311be23dc8bb8fb922c916f62f589250a82153c2f7458b8bd624942a0854f1f4212342c585bd0ef617bc3d0c5eb124a15041b181930b0e1e84002836f05fe005401186c104a60f2406845bd8bd624942c585870f4206b4456458b834e23022a7c5eb124a161c2b2848d0e7616f4481854f0cf2069c2c588c5110e0e5489d458b8bd624942b2848d0e76069c2c588a5223e193c457464b8a6e11dc0958492891b24cc2f589250a82161c2c782ff0b52168c2cd8027003a) (ReplayFast.packedGroup 6 0x32bc0a18a8306da0da4190872b03d24d1c51c41e999b605a4644416389423fda0a1c36d03d2182c0a187370a4a0da439a8529101e419419081f709da182c0a1850b0942058a0fbc7230e4a1654344902a8217015402d82d1017702ec12980bb0216016c01d852506d24cc4165806b03ea0d94407804106de0d8c00282510c1614ac28f873308c63a6427582410fba07da12cd1a30a1502ee02d80bb04b10b2e39c8735092d096602d8fe303d1042e02d8fe3021607a4085825380b6182c02a8cd514a5042e681805b01764194049910d231102ee7f1860b1106050a04cc5370925017602383dc807700ec02a80050e6e0d8c399836d02160b9439a8bdf0132017402d8055000a1cdc1b1852506d20db429482e716960b3c7f187f509c62f4c12983250175094e305932f19a902ee5bb87090662336a04cc2e514a500ee172805d00b6015401d8ce31fc6001464d8cd3042e16ec39b873319ce3ed483f82c70176214c7e48ff1005e479424286ff0ba2341411d8cc080770054172805d037a016c02a852506d20c0c19785bb0132333466e82170bca41fc42988511fe2407c01d868b030a31b463f8c3d008601d408e802919764734629809d1ce902661298ccf0132084c65c40998bca16ec184907f04b230ec429885118d60dd480f809884a716ec39b85250e6a14a410b907d04a60b2c1848ced05f600fc2dd87370e663f247f8802f23ca072c24282c70dfe17441668ce8859716ec3998c3f18963ed483f82c710a63f2426f802e84a7085c2dd87370a4a1cd4294825305960bee42991c70fea33ba165c2cb08c231ba129c217059641f42dd87370a3e1ccc2948fb520fe0b1c4298fc9005e12142308c7504a61bfc2e882fa88c314941b4933106eb047402185f0865f00140c18c8e86073f8c02e42fb98e631a463b85e306e90b9602d805d19e210247f18ce4859b08ec65e405d80b60b3402e805b00aa0b465418a52859b0154002805b05a20bec9978a830d4e0b341728cd1075a32346538c690b76179c8dd803a85cb00141b6836305ca0da428f87330a5228c4512832304a60b3a166c363000a0db402a82e506060b34512430386c600141b682e519a20cbc51742fb86d22a0c292836d0642067c17d8cd1195e0bdc64042fb8a4a147c51889a1035615ec51b42cd859a0b3a168d3451a050b3639b851f0e6614a437c86fb0bae12aa129c6fb20f212aa0b1ccd11902058c63840bb99a60b34683405b99e6015468180050e6e1ccc05d805b259a4d143628cbf05a2094c0008cd1059a33ea129c00506de0d8c12982b113e90b4600282d11876083c61a42d1800a084410d8c8e80b7005400287390e6e0d8c1b682e72602127c16892dd0b6217ec2fb864d0b7a016c61f42d18b4a189205dccf300aa340c002836306da0b44173849f01750b46681805519e60b441b1800506de0bec9a286c504a60d94020859285f7340c05d87330e6e340c966805505a21cd43cb84f10606173402390e9204e3e1c9a286c30ffe162c1b7836904fa02442d4806705f632e48438a2e8607340c9a284610bee17ec18144619a060154168836906c64d14362851f0a561184361800506de094c1b6858d064201ac8e08281214a164e1208a9a8b1b49fc939830289e34d1410484f124fe0c0e361836f06d209f400283630d8a094c65f83030b190b461b48363000a0dbc39b87330e6a0b1c96682cf05a202ec10493450f2e13c436186c524fe09f412983e5060600021f2c04300d204740ad868902710b460028cb9191a0b3466442cf800a0b446478ca3059e319a168ccd9059a0b4463542af8b920f92120c005055e323462882411989163e2fd927287cb1b14337410b90b6175c17286f8811f00141098207191502360028c8c80bb310420a8cf080ab32fc02e8d030e721ccc02a808d011e011c1f285d3063619bc35386c110f63154002858f000233cc0858cae8b1f00146868ca1196a084c2dd90c688d3084c0fd8cb087cb017402a808f011a0dbc292836908d201ac0348067195e068c13d83e518c609841588a8b12b6035c4d543e58b1a01b40358caf03f60dbc1b4806704f61494034808d0a520f9415884e513e616b41308c6087cb0dbc035836900ce09ec0348047011a001439c83630e6a0db486d83e50d4a16542fe90e906561284176834888d3015417e808e87cb0dbc1b486c904fa33cc2c78469021e0f922c7c6c908d20ac467c935f18c511a635a8cf487cb0abc548826319f102b60368090811f0154046805d000a023c056800119e607a410989fa815b0014158831b000208e462a408f9a06017402a808f015a0ac63658cf4815b023c1f2800519e6000467a8c41042616ec01886b5015a1fa2157c00505620abc64f42b1847608e462b40ad8f7a3fc4350885326a2168c2f18612811f023400287390e6e1ccc2e9831b0cde19d435386c11b9e33cc0008c4118aa33e4657810904c60f02046c00506de0d8c128831b0bdd015602e8cf30b1e340c00287390e66000466f85c70426015467c85e10d5e023404787ab0dc2214c22186750ba202b467d408f800a0004109805519f21abc2f08cdf267e104c620806d011e47342cd408f800a00042e391ba811b1abc00280010426337c01f836f06c608d412887e90f823fc43f088530f564cfc2098c41008201b4047808d195e)) (q (ReplayFast.packedGroup 6 0x235c2d2859d037a06fc0dd808f004a0bb41a6834b05b60c7c3fa8ccb0e5a4a7418682d70c4a10a4210831109d1018646b8341067223c2012c1c1011e235c2d2859d037a06fc00d80250b5e06ec7ea82ed069a0d2c0ab82e105b60bc417586971cca3a74396929d1dba1aa471785290be618947be8f03080210a476984c100c23bd2175c2ed011e235c1a682db069616942ce81bd0376236c3fa82ea85db023c17688d68383023c46b81c105db11a40de88d7037607f42d2859d0d2e1fd44678013004a138c09c41c1811e06fc0e0869719961c1a0e0c2ed0fea070486f42ed91ae16942ce81bd03760bae396929d11be18920e0c34b063247da047c02f11ae06f400981bf003606ec01081c103fa023c3fa82eb06960e8c23042eb91ae06ec0de834d03f9070601785bf0382235c2d2859d03761894345842905d623fc846872a838307040dd868b069a0e0c17645bf805e1a5c2df87f48d1716942ce85af0d2e1fd446786f6805f37ec46b81bd03764a74234872d1d3a39942d2859d003600943128f7d080210a42108ed31dea3b7401780650be6200480f868b07d6438471784b511ea3c0a47ec39b1f2123ee159850a8f371e6c77e48f991fe069c45e473f818a046a35dc73f0d7523de29d850a91cf159484248e1869a3b2246fc4290b0123761c1884e8f5723fc3d5892091b71cd41d18fb08feb1fd447f44e38b3a004c00d85af00421bdc2714845870235223aec5910a591a7606d898e8d2f1a7434b88fc8e5706f40dd875d108a1caa1d5d0e30755235636686310d9d17662819090892f073c24b425d80d601142ec825c91a7176c5ed47df8b0a08ec3ef44a385061d64251914291a30e2c98548cf8ac614ec31286230a0a1e442bc45a9833a066c28c85a8919b0b7c80748cb8942362a464c011001a056a463c04510f50c2e18a830b024d231612a88c19f3a119245cca8114fe1dec52341b7836e0002126c0050499162e2b5858a8d971e4c36548b786664c82459c005208922c60028fa48eb71df43ad45b380ae16ca347c78d0d1d22be0218f84832f13fc0cb44e78ad2139a2d1c6bb0b4504261d38108878714ec1e148ad8efe47e20e6c5c7039922ae2e5907a86430d9c1904659800a3f42292c4570a4909b62e7826c8457196411548a7800a322a452c00518690dee0028c9c84870dec12148a3a51e48f2441c5cf2061219690c927689d70e0c275485d800a4a421b7c8a3219d03762b580dc85b3001416c432186de0c8225fc5670bde120a160c2c1097d216e8668254802b437400a8c94895711ec25540bb8f1e02ea42cc3890cd6448241dc8e3070e06fc0dd8251018620ea424c0c724c11cfe39f88d68e5b06f439688491d3a080477d484983f6084c75d473f86ba20ec2d5859d0e7e44c442786711ca20d32422c1bd037620fe3ae81fb0422352a41dc83b114d1e7e0de81bf0f3d20ee0d688fe906f0e7c195479f874e1e7a408c79123d91fd63fa89348fff15940cf47f58ef624ba3f7c53d20a91f762b187dc8fd3158c8c247e1840230da3eec7911b811f260e9853b22211f0615b91408f571e0449a47a18276130a3cfc69504f91dbe13382651d291d663c791668ea71cd41d48fb08d2f1a5c49046418a9a1902234c1bd037639949958ecc811f06f40dd808f198632341008ca6811f06f40dd808f08d232723a8c5650afd1aa60de81bb0d511cfe0dd81bd03fa16942ce86228e5b06f40dd872c8e7b39bc76382391b491cae6aa81ff1d211c6638c81770302060c69247198e3235ac0ba8d288e3305fc0b98e028e1f1c3c38c816702e637aa38cc70f1a52057c699470f82ee06040b58d208e0b12047bd90228dff0d8c0c846e1837a070441d46cb8a7e3704330914e8d771ccc1c58fb08d3b23fc34bc787125d1a3e328868f088214642918fcb06c20ff2347c35d06ce3f2c28e83fc8ceb0c0c3cf449b8e32126a084c6950ee5040e2fc87ae81ff03fc0818d1d02123642337c28105ce09ea336c72f0a6e1c2a326c5650a5518ae1d2831288e70f9c2394621874a03ac0cd4613874a178a306c2892045005607180148be3068494782fa89cf11fc0a484e68bdf1c64389805a85c7089c13d8faf05c609422f6c5650f69126e2b3849a8bc715941898015033d17861c283f88177158c29f8483017611022dfc54122e90936123824d06e116f62b180f88b67081434245b1813a012400a45ad834216a61ae81928b4714fc2b2838b032243cc8d88313033e027400a40bb8bfa3f2c31880ba8b37089c8f88fbc805f171c244802e8b2701cc7f6458d88ca18ac000458b8e6a0ea47d141978ac2065a295c53d0afd14a63938d490e410f7e0268d8b07c6175c1ef45258c6613c60508438802b00547c444eb802a486a271c0152421137e00a9304893f005494b4497802a4962249c0151ddd118600a923886eb0054923436d802a4aca198c0150d2d0cbe00a9234826f005409b4329802a48fa192c0151cf50c8600a9240860700548af42fb802a41ba173c01523910b9600a915485a3005434742cf802a46ba166c015234d094e00a91b6848300548d24229802a3f6a059c015016507de00a832882870054114410b802a411a05dc0150ea5016e00a85b08053005401440558f261c4489a403b9a06015402d803b0176050c08541e9894239f20a1c1432682) (ReplayFast.packedGroup 6 0x1a042384307860e226a3f8c3950fe120ae1ea8464905319fc47e4827812634ea376c33d16b9026637688730131206639b8ff88ffb2df409e89e6877715041dd474f8ef6306204cc0990e9d1fd65d481ad13251d061a5927a8a1b432428688168a270e0c3d8424391121cbc60e87410a26090a3f8c39116611ec62a090f3032201243d5c3a10a520274189479f850610847e143898d0e446205dc38901751d663c68d928ea7180c7ea83ff00e61162396c59d03411cae1d187150ee51a3e346868e8e5315a40de81a28d7702e4065802887af0bfc7e1414f8a8e053c0de808f07ad00561d480148d5315a423c8547033a06842d681bd06d21ec234bc22311f91a2e1c3912e8ceb15a42ce819d0cea16b224dc691093519d605881bc8caf154c3e84641a2ca0a247c645b588fe052409688768b5316742d4448f891e40b48b4459d81ce038c014455f8aba0e842a3819b0342051c29182ff0b3a113a2aec0e72331026604c81b1120113f66e281188947074c64a444f811e43120e9c0e703a50f7e1c5854d07be190402885b507c6174c46840998132248a1ded0df1f860a0c2108c948773158405f4099813224021dbc63f018a461a06ecc9521ce03720e9c0e3011e18fa04cc1d3121e14f41db89370ac615ec1db89370ac6128c0e9890f0a7a15fc3ba917d126213bc1de863f109e04a41ae838311de026448b8135034e005445f43b78946074c487853d077a0edc27780c50c7e45fc427812912620d741c1877b11de026448b81350942069c23188bf087a0db21dbc1d3121e14f482a83b687270fdc7f68595001a0f6a0e9c3931252074c1dc914483a7074c1dbc1a7117d074e2b283b70772074a1ddc3871fba02dc0c880c906e90ede1db83b90db50ede1db89170cae13f448443b7926e1cc41c9844f122a22ec2af83b70a6a0ef41dd81890e52209c2488129091e15048fe828311da1b94496444f922e14d449b873107720edc1de83bb117e06242af8729104e221c24881290a82113c498877b0e8647f4477444f8312195c1db83bd07761e4c1c591670dba46542478ce1104e157439443b9872624a41dc82eb126d0ee61dc844f094706b4454444f872624a42b0911f0a820e5484281a70afe1dd445f893111ca468c886837922ca23cc4758893066e0a243fe43b98cae142c1c98929072a069c0d688bf0d1622a49018055221a447c49888eb153a23943bd82891f4e45921c9c697089e1dfc1c983b8889f19d4498844f0d52128c49b46a9926e0e2c32b83b70eb21e3c8ca8f3a889f24dc3ba8563224e18f48b386dd0d5215041db83bd077614d422788191056123c277857c8d53128c48b46978d2e22fc2d183a9071a21543ba893707730ee44884697926219d61db83bb0d51195e32b88bf0d2e19d435386bb0e5619348bf87948e571aec2b287010d461a5c33a86a7076e03e42a0857f126e24443ca867d07163f0c1ef8f368dc30a5c1bc87850dc11c1e33e88ad113233dc38546978cae22fc35d85630e0245f433a89010752325494780e30d2e1b6c2778931122e24743c2864b0a820c0c47746e18d021fc234bc5030db519d649482eb12221aec37086750aca1a8c38089010cae0edc1de8931126e23ac48b877b090214dc44c882911121d0c4778697070613bc2a0916103211b8633a88e712511aa61bc85390c861e1435443d787ae46b235dc8a9035a24021dcd1331f1e0ee2354d14722e11a5e36d88be8d170d0446c43b98ab60ee41dd867d08d919d645f8657834e24022aec55d0abe244a309c3a3017516fe6cf85bf0f0e1e0461645bf9b3e16fc5de45f1848a0b622f7c5fb005d178e12081a28b7f1de45df45b1a526358a2d7c657005d16ae1c380c31f5d16961998337168d167617f8d41014d166e5af8c0d0dca3082294c56509d70b3c0cf44e386ee4c7a1e4c3c90a59137e31085ea897f12ec25b8e30893f0adc8b144939c6238ec25b8e3488d3084c0e54013802612fa00ac0130029108600985b0878b004c33a43bf802617ba1bac0130c250db600985e28177004c05d4331802617c2197c01307890bfe00982fe8653004c1df4303802613aa17dc01309bd0b96009849e85a3004c1ba42cf80260db2166c0130661094e009832e826f004c09b424180260ca2114c013060507de00982fa8383004c17241bf80260b420dec013059d06ee00982cc8357004c12940b380260902047c0130451018600980b280b7004c0fb402f8026016a014c0130051009612681d88043014c4664013802607040df834d197e0084012920711f100960098383069900861a58013804a06f446b81bb03fa004c2d2859d0c46008436286c30dc2166c03088e3011e3b02012c1bd11ae06ec0fe80130b4a16742d786230d8600843cf92b9073e1c8a010c8e900423b0446b834111fd008646b82871075006e2a0857a8027004c35d8024802723fc46b8013004a138c234802f069a0b848b340138026009400d8757226a1eaa00dc0250716004c01289350ea6450c45e81ab1241004e01288d7084214a40de81bb03fa0d2c0df834d070a352436685ab0b4a004c399801b0042124c1cf86a48a5316942ce91d289c7235c14d883a8843235c47f842106821caa210c025063f398c1a6430d8422354a176c2051a8d0bae2a08fee804b00940e0c8d71076023e14d88fe804b))))) (q (q (q (ReplayFast.packedGroup 6 0xe642aa825707120f5c27d84f70ae621044218f83103e0d643b08b6a89f72db427d8aff0d462e4c28c92cf220a226455487551112191c8b291a91f822eaa27dc5550a6215b43ad867f113a227c436879d0d7a15cc55492f500450f5e5c18ba70ec21c2445b814111362d143d292031f3e2e7a1c4c5550a620e2427b81a90ae627049438840871306a44e642578aaa0be429883990e16157427d838909ee15cc42088431f06207c444875b06b22bec075862104ae051c1eb89a4871315541c484bd15fd13ee2ae8555174e2e5427b84fb160603ac3108257028e2ab417f87d11f862ee2385c5550a621c2c5d484f7035215cc42088431f06207c1ac89c88e1706a44e744bd81d623621acc731086e19f43af913308da12f41ac870a85f30be45df45df8e663f0c8d888a901620b3c31042f987322ea417c84d88b530674088cdc5022113f697d8b7085f346842b684f70b520be431080eb11b2177c27e82828bbf13dc2988b970ae62abc42086571f061d845b942f989ee0be4477873311510be627b85310bbe0be2477cb9709f62c1c32b8a8891b30e840d0819b0a3226d22d4d131070e030c97a91050f2e063428485190a3e23bc946812d0b52167446c8111240e37121c4c56d172613ec1c4802301a6157a27dc53109f526d62ae855f028e0bfc7cb81110086063a479d1b111e526965cc9165154923ce835828291533f0c0588283071615341d0855d05fe023c18188a90ca223ca4d0c04302350efe1df8b8e9323364c3c44399917e25d42b486a30731263e95582c89033210c3aa881883df07bc13f49758362136240cd1a9139116ae07280e90051095e1cf8387044e030c2d5881904ae19ba488cb6722ca2a6a3c4c56d122244543c48c288f0327c43c089d092d3274c3e889ac85d30ba419f9086927722ec06f476f92761dbc6e682631b8d256e4da867d137524ee7728eaf04c2377a499c93b172d0e261cd8388804b175401245bb8f0a24ca234c5bb08d114a61d085288c9713d432547798efa483a1f6c779175d0ebe03383ae877f1e245f740b38f1a1a3c1c283f90166146c1f6865b03760efc15e49438f0e2fc249dc787180d0fe61c280b307f124de2b685be9267190c60e48fd870a1bcc1f646bd8c8e1af2306c1bd033d0dde1bb860c873306c41cc464186f21902354c5470ad21aa405e85ac887f15a42da843f017a02c42ce81bd033910fe2b485b5127216a40de859d087d13ee2ef848087330e648d184d9835227421ccc8df0ada0e6426c8797035227442b383a9192a437c94780e3029206f417f844f1272197c32a84dd868e1bec78f44d9873206a446f89d10ada0ef449943998732237c49b81a913a22efc2b4873507520c048f68c9521be4a3c47884d901c6052426e81bd0a5a0bfc2a384fb1272195437d88fc92730e0c099818c926f237c0d4893513a11af614686bc8733237c0d48b8f0aaa1d5c2b6853113a224cc49a85bf05f2226444f88890f3a15cc27d8bbd25ea459455742f98aaa0e6417c49358ad21ccc893854d1f8646c429283c90ce924ce2b4879720ca15341c58fc3050646c433a812d20b60f24498c8db0a4a23ca46fc1af130d10fe0d0836711be16b2118c43f0461140628090b68d3b251434e8972925f0864732492992520002496c21f04223a32495c3d5085d1c5e6028b370d0e30a2274c71709d1244e4898b2501ae26e22a9c55308e124a675b8e9504023b82493c5670ece13b206cc0d9134924961558291166d05b60b68e429247146486841019ba604046d1471d8ace1c7248cc431085a173481247238b3216549844221843a08846ac471788fa1c8a160c47d0e2e0b0247fc8ff2606086c48c4921800224846b481ff1d41248610a9328923f1654739491da0c224747ab86af1ebd247635586b51eb1246e88182548d4b1b3446a86a49233080c6a649179ab235341038d7e84af095c2ea8250922b261c3c389989227036406a89de8f0710542078d748efb1df43c48787184d1de63bc87890f021e1c615477d976e1e0c5de477992261de43be8bb892272eec3c18bc092232efc3be8bb6920f244448389c89223035c06c89b0921f10ac0238430921b159c8c0490b8a364802484c28f12e9152630185f708610a561568295054e286a24bc49704a10b962a482e4919f233c4f7490781aa2bea482c4d921bd23165e887431695033606688c49207011c41e49019fc63aaa47fcd691d42081476048fd8cbe0d1c79348f984ae09540278142858b16542cc8597058a404a47ac387032123ce85a88d091e318dc05284388cbf197c2d2c5a516e123be37d86551edd197e2d2865e91db054c0a580288cbf0cf45a04655968e2ef43728ba080270ea432a865f077e004c360920c91d726044c4874312ed224e4498f7691d326444cc86e512f119b615c832a86a70d4c33642f98ec62e5c3438b048373463c17c81b91e5d23961ca839987360e622f1c3a50bc5238e7ce900f0951237e28e80a691b7007c23f9106912702dc44948d986ce4a3c0a148d78ad20e940d0819f02920902467c9e30dca26fa45fc1af0362261a3e0c3330f8122f64b4828f129509a6343826909010c361868e5a9177006400681389153007c08f90c0906f07b441b484b87a214142164325909607b419245a3874a168a449c0c9005121de340826a9077) (q (ReplayFast.packedGroup 6 0x155c23946918d221de224fc537093d223e25a84fc8e571cac44644ef981649221dec4ef07791aa635492f08f131e2495048778e4e2b92011c4430045137e86f84de90db4224741811a90d31e044ad448b891622d411f8d9a89173a1c2458eec90870464210811a8ba3174437c4841842608446bf4761850207b4190467b867619ea198c75f066107560ea89d48e27180c3d746959c9a3d5425c8f488ca3013408d454d86420ff2183c3070ec10fe62a691270ca20fe22b3c5670212243434a86c90c3e1c4a418c2a705422822415c49506a9207e03792ba84430884770821b1afd2066151829f129d1f1e0f6866c81cb3bac00082111b1102d611680e5087a02d40534713874e1d9c38987c685cb16542cb82e48d373dd434d481585560a7456b4811827e25123eacfe90f5d1f4628d91488f8f0c8491847b5874a4ac40cd479d8f3a24b46c7479d9df624bc6b1478da60248ea349ce4309823cfa0f7c69303dd1e1e035808a8f07464c230472b84ee497491344e989d21392394c0770e5516d61d285b5232609044268728831b0b440c647818f021a1c34089ec8f03278433f89dc8efb27443c389ee8ed7046c3b4cfd3022d1d9608b912b02351d7e3af8297051226ba3afc9cf051a26b2085c63902151d6e14688768eb3168496841d392222d42089c1f703a604bc0cd87e702251c9e39381b1168d1d560fe8e8312911cae3a98c9724191c9e45f88dd01511c6e384897c8e2b2dac8d18b928b5303142d4863e829b039c0a6470b80c2046a375c0e70b3a0ca441546d9a2fe02a2363c81518111af63cb86f48d53031c33288c110911a463ba92570b7d1a3e06281168cc7075c3ea916f21f21b1a310c6211cba182c74190f7129108361068dbe8caf074c35444eb874213aa121c2430ff117f61de8d7c86bf0d7c44b45dfa5822b4a27acd6f02e638121dec78309ed0e766bf8e59081235ea1a9c07702ad0c060448087005102ce05988310ec905762fe802e81b70e7406d40a3a262028a059c55906a5028e32b86630d1e028c05992450f8e30343ab89350e4a1bac60985091cc613d479440b38bbe195a051c6630d1e195c1de815d18460e1418080b30d22028a347c6570cc60ef43ba878d1846177c5bf843f2406304c8a98c0c8bbf177c1de415d877a198c0ae8c228d1b4aac19446578cae2ec2331c66317611a0e14d82891431198e1a6926704de2b445af867b14e50f6619483d88caf069c4f44647841637c2306c60d18062cd2310cec521f23972306c67f16450ef61de8bb0845f08bc7df45bba1b21caa1ecc46508ce0f6421e80288adf15bc5af43bd8716213c1de437186e209c419543bd877a2fa2172c66705c915ce19b8570877b2b4460d83bd0c8e0a8c2b98c22877b069c1de89e88937418c195426f871615348b54233838a28da059c78d093602ca0aec68f0f1a08cc0ae871b04dd15ce4348bfe8ae30e547c9456fa5ca29ca28bc5570a2d11e623c84ff0a7615943da862b01da235c047925b089d157e11182892335155640889052289120e944916481b719fc21b80da8883110424190d90bfa477c39384cb2369154e2b4860c8aa3034c08c40db81b6444a256c53b095914e61b0822d244906ee37881ba88b311641fb4531870647f4096819385fe064a1c4c43f071108a6114877289ef3ccc7a784111afd13167f582ef12bd11662c985ff1fc609fa228c5390b750f164a18b8e8147028c8f64399a1be157464a814705fe24e42ce42338f1a1a3c1fc8595046509be38a8229037623f2119c691078902a60d88b8f004706c40118775015213644c880230efa02a613784d90eb209bc26c80230eea47b438183010cf215ac39a83990ade15c464a90df01a623c409d89331752154c41087a523de131423a852d0a8e2e82051c72706021a3492b91ed07521cd436a86d90d060dc411980a301510656168819487af050409f89c086a705043848f9e83ef15742af80e303ee113c047835f017a0bfc167913884df0d4c0118775073215b449b916707ae06bc14191db04de177c3928bbf25f213f47aa43d7804606a43c04389870e030c1c483d686a7008c3ba8353126e008a1a9c663224d0cc64db82a31355095e1c380c30aa9008e0d880228153486422c4023835e095c2b983bd04ae15cc1cc8331004613dc2a88352804715ac1d4928f192a14c42b6899315522eac071864922ca2e4c44784370cae1dac22880230152113a2b9c3310c423f0c05483990352273427b8551135a14c435e89cf0c8e15ca35ecfc301520e640d489cd09ee154412b878d224e18f42988573903215ca310c39903520cc44e684f70aa225a22d3c141027e24f2198c331130e095c0d4928d0702030c0c6801513a10cc60d4825707320e1c2d387f512ee24fc1d4856b077a0cc44c4864b1301169e1c382570732030c97a9131031a169c2d4c9a10029169e4de89cd1396192c4e94555a1be3254464805b0319147e2cf923089f7169c90643d7a51a44140c68519025a16742d4438981860e1c9468f77031a157428f812d0286481a1acc381044e1da493642578362095a1a9caaf0fa22ef217cd06b25c204e212bc1af130e0e6417c825723422eb45dd84f7173614c42b988430eaa10dc1a98ab10c8e1f448d48fc117810d4e444913125ea2f045d1917108ee0d4a12bc2f90a62) (ReplayFast.packedGroup 6 0x1a742718337067a2b72271ce610c2e2be457884e3150d185e30b87c115d22b842718a848c2f2cf459384e31525140621f85410aca1ccc8bf82c90a0224c47e144f3a21a2cc43f8877f223e2a3427984e3164113ce19b833d15e6144c571432f816613cc50080b30dd61214353832f0f0a159488683a92346110464a80e30aa6437c0a480dd251e150421f82ff0cbe0d1c0c7812900a2010c36c86270c2d0cbe8868c9501c6437c1978b388dd713cc33cc5410bb113ce8868b2e816702cc238d10d164902ce23880b3086e14d488686a701f2155c23b8a0109e61cc438344f392ea11c62ab8a01221a1a9c86f813b22fa11c433c920d0e0613cc7cf882f11122ce42288b1a89e7437c2b283a9251e325425a84850dd61fba238ca0121be04ec64a80d30aca0ea49478557096a121488686a709e6281423886eb8dd63fd431f447181a6155c41084711635208609d87350aae121435388210f4a3e7c381920d21b223c42b285410eba1b6a502d17d192a034c88687ef140913ce279919d08e5281658a8a0516151fbe28587ee940b11c47f28450816702cc5028312816744341ae83a10166213c58e40b38cfa02cc4278aee940b038c8868b3b221a1a9c33e80b3163644343268af70f2a46c42944a0387420c4c2b2819f23461fbc375850a888314fc3c78441228528068868b0492eb443459d496392ea028c4b1477795ae2b6c3bb8ad89387484c291870093831cdc296469b8b2a4ad2199cfe70d350b4e09f814113850ade19982b70dca0b4a4dec9c1137a1f0443b49ff85ba1b4227ac4f502fe05d469543d98c7a0f624fdc5cd0ba61b3a4fbcda1214527d648a81e1137127a606389e908c927b61bc914a93d342a499249e1884e011c87447c78ac622042bd424991a20e2c1248fc28e3f0e7c38f87c693bb034c306c55b0abd008e011860c8d07008c34140a38046028a2cdc0230b3527560118ac293a7008c96f49cd804649124e5c023242d2726011926692e3008c4b849c780462a3a4e0c0231665260e0118982937f008c5f149bd80462bd24ddc023167d26e60118b6e936f008c5c049b580462de24d7c023173926b60118b289357008c56549a580462eca4cac023153126460118b4e931f008c5ad498980462d0a4c2c02316c126060118b6292c7008c4b1497d80462a824bac02315a525a60118ac692bf008c555495b804629b24aac023145525360118a189287008c502493f804628da49ec02314e924e60118a76926f008c53249358046296a499c02312a924be0118a60925b008c58c491580462c02489c023183524460118b54921b008c5ff490580462ed247ec02317d923de0118c2491df008c59a48e580462b5203bc07700d210ba1c0cb4707022d9a31ace6b0c6a399a46fc8df0426086461c48df988a084466148c194fe29e43c28a46917f261c0d38944916b06944e847298ac6160447b857e8773140c1dc46eb81c61ca41d48147059e0c04375892b0b924a02140c32105011ce62b2831323660db2057c5c9015d1cde39b8739005d1cf64a6833912f50a4e149828f130913ce2ab847709e60f9c261423f8e7a08ec11f8d96915315048fe489f80e6325a2c3c53d0b0d225e5a8888f8dc22d5a254c3d124261d2425440ab8156274a2efc0230bbd21a60118c0117ea2d52271d13311421ea427147438046166c37d8ec88bfb008c54c8ad30c1e2b2227bc02324650ef62fe83bd250a13da393c0230df6166c795471580462aac95e89828adf008c2b746ef80462f5a184cef906123bc236ccb0f15be2bb424f8b1486133b446b083091db102ae4e389c9015626b234ec69d0db21e143bd8c288db32edc3bb8bbe8d3b309c616877f1779120e0118a3714ee120c52d4657804629ca26cc02315a1125e01189e887031e145b2428790be067c1ae92228363008c0d8423380461bba0d8c233154106be01189948353008c5d840a99842008e0d880a9035e008c43484d88047125c01184d90e4e237c05481a9050e044c5d087c107022bac8d18afe87031d0c3e088871f06120438a41a98046237c05484d901fa1c9c24b81a90d3a2eb432b91a317461f041c04497835e125c011898901520a1c42780c5113e18fc5d5835d0cae19dc4d08552892f1b644c3438183522dd21acc2270702125c1ac45018e66263a0a7c569029e1402426c0ed109921a643489868f131f1436441138cae044a34ec1a900460a1c0d8898a8273048409c41a9815206c40d481af13a216a44c3456d92261a72247c1ab08cd008e2b680230f12008c3ba848f126d1c6e38d899a8efb01a40ab40238eea1df46c9802325ed1df601181af12291b4684490fb031d14ce4478bbe877f3fb487880730335008e011917f077e1dd4011848f8da202a2011c56d004616fa1e2c6e5091d008e01185a90a65008e01183c4877f008c1df453383521df2143c72701520a1c2d48974850f225c1be864b096a06a40d889d10152213c1ae8f79018a14cc4348113154e2e8c57e8b91073612043438899113a22243ec8a410e8a0a1c31e826b24a64822089c84f06ba18fc0628112913f06a40d889d2912f06c436c8bbc90d303ac3474849818a1a3c033811a8f031e0443489b6872f2394584839716e91c262ca859720ed150e33288490d52031c7f943078e120c1a1ecc54307b1000e1cf800288e7))) (q (q (ReplayFast.packedGroup 6 0x5623b85168027030c12b8013002a0952030c06117be0d445c440619712462437784810f222f6403084fa890313ec8c486ef00c22f642aa872886a31364377918909f64434589835117862f34240889911121bbc27d918900c22f644738bdd11ba044c46243518dde13ec8c4806117b2239c5ee910d1626136488f8abd22ca0d4444344fb835a263226cc6ef0eae1dd426c853f0ea2462221bc13f027a28d219fc33f12ed0e561d39156871f022c049806d08550e0639784370e1a45a20e9c1d30702166c1758fbb0ca9074e0e9839512f1074e2cd86550702128c8868ae705d6447c5ab8b6915361a1c240855b05121a5c44c80d3111241d442781d2870319541c081a7119d0e061c0865516ca2d9c5ac85370b3614245a88f7915360e3c5a084fb140606b44bc45098b3619545b28b67035a23a444780b289f71e545b38b650b36159432a81ad11d202cc295889689df2d9461386e5181d11862b8818d8b061cec21f8389240613bc284818d0f2e08cc39285bf1ee106361c1843f0e6a437c1d485a90dbe232490c8461031a027c31c84fa86ff0de41bf895e8b07160c0d745a9a1be01bc64a41b1836226ea2b8c0a904d7160c13544f789ee1c522afc569206d0cd612d828f03e20cd2073c56901ce49a228fc51f0871155e61487e51705146e7b18f670d563ba2280c50114fd14567f48fea8a23166468842ed8eb2443a117c27b045e09fa046c8a7011a0814452424384864a740fd82ec8a0329a43728a2e847f08fc6ce44fd89fa14045058a5e8a03191432189fc89fb2fbc503864914f5126e1cf849a89e717e48c5439b932e0e6c4c344e38df6138c4748f1e89c71bec1ca8f1e89bf3b040ba8df689b32f743bd8bde87371dfc4cd4395835a19521bbcf071e1a101c6b4430d931226944d787c113710bce179891507362412179c395072223ba162c9bd135909ae05181ae84870c3474e42238b7e1e5c393414d9396260c4b8828f1265044633385ae80470e44111824306ed007600e85a90045007600e80a30d4e137c13589d50ce6028c088879a803b028c353801d1ef2028c35387350752053486f8257070e030c00a8149087e246c16291f4829b0bcc0a690df0d160e1c061814711f1005600a868a85e7028c35391f51ef2028c353891f09be0bca228c45109b1137e36f8022898f447c0d4420d86822eda0b7ce331ad205bc78b42018402347c6e581ff1b8508061068d190402345a106c2190419130e31b8466897f000498992431a990e761ce8e59082a102c7a044a3919e069c32a44758a363eca220c441148d11ce34485d921d111c61a58845069911be25f8f1488db108c3134229874608a219cc34106722dc2220c341066e28e21f6cb250cfa2cea1ecc59d10bd036e51e8a4b147e29144d180db141d0e3628e8884869f147430c432f834e2eda192c1a713d50c261cf8324860b14fc2f042f7870643cc4548c950842437a135c2f712be0a5c4e34015809e00520cdc0a301510446051877881f3265447289ab116e25f2011c0a30d4e00761f68799003a008c07c8f68803b1a9c051879907da03ac1d280a3003a114446c819b04d618fc062811084d71a9c13542f7851a0a8c48a426b93aa19cc7b242698cfe1b1a0c7c4fd0a662eb2030cb890dde02cc14b8061192a038c2b283a9251e037486f8735221a1a9c13491a3028e16ec167917d0a8207dc28982ff1406143428583e10df6063c296804311e210e490685970f6e0c643148949144e0c22134cb77066e01841d486ef221a159435384410dde02cc1c8829700c232540698bdd179a1e141bc868120461fdc3eb826b223e2af2030c6ef01662e2414b806117be1dfc1348b77066e2f4c2b8834f060909a637782f70a7e09a40a4832e86a33e0c2408bcc865f46c433a42f797122f7c3bf86ef0d4e1e5432683d91799018637780b317120e4414b8269221a1a9c1d091a3028e0c4c2f580d300c22f3c5ea855705ee2b0413587db0fb21dc43fd883b178a19343ba8377067a144c5a642f7a23e1bba030c6ef07420c4c069855d234602cc14b877f05ee2f1c2ac926f10521a5c4508351156a1ea4811806110390bde3bf86ef07420c4c06980b30722156c7cc855f05ee468c88f81f722fe144c55b8abf1572192c54a42f7a23e2aca134cbdf17120cbc3778565033a034c0cf838d179a3e645e186ef016615940cf838d07422e245e6832f08da06741b386a709be4034326879501a622b42ad82691142157c41487a906a20ed4715885905ee2a7a236c6ef01660a5c5c444518d461464882438f8c8a0dfc1c782a3066e452a1ecc0b307b2156c2288b8b170a190c896911f154511465e180b30dc22f721eccb8d178a1b845f0432f8efe2f7a059d10d01662cac2388a0107b20cbc8868b3b086a4434456889d0f4e226c3d2855b0cfa2cbc58984f907ce11cc23680d30a2a1e8442f43d9a21a2c1419784e3086a44342798b2f16261dd43c783d9167110d62b2870087b344342b28b250aae14ec86f813b192a1cd427c83e707b2131c261870308ea483429684a311e10f661bc910d0aca2c9429d8c9501a60ea4947882f106622243d3845108de2c6c21a85110b160f643a244f38aca14ec2bf44e381664434595432f8166443436d84ff165502ce50080b3065e13cc8d18485221a1a9c88f843f0a02) (ReplayFast.packedGroup 6 0x1fd405d80d481af0a4406b85610556140c08280bb01fa05b473b84b302020d84991416d80ce01a40f7806d09d1040606b82ab0a06041407e808b008e465c939810104fe09f41d292ec8203041407e8e7706960ce40b68279020105b608282ab0a0603f436d846681af15841558503020a02ec07e82a1052a089c0b680d7011639dc88b890f04a2163c72a835d04f9035e1508295044e019c0d180d70c5105b611390e307e20fbc73b911704a209541ae8fe71f79041615582a70a060d2c082816d0e32108480b42a7869602ec07e87f501ab0ce415340bb8c2a186406a83a70176089c3f482ab01fa49d4233929f254e0ebc34c872b222e12cc023927904aa0d146f881fd0c7216ec200833709b918e606a87e90c32089c1d380fd08ce1a6491892cb0ac61f9c80640d581fa185443e8c9501aa18a61a583391ba5169619c85a4854f1c941538f208a6737646f284b91b790a9e0da82a70a650aae155861586720d2c2d2c10d1ad1068e1d292b103450d66083835906890cde2d282a7066d0aae07e80928523287415382911609035e06b82ad054e18a206bc2ab01ae18544e742ab947e0aac5ca462994c6035c4d340d581aa0a9c4834105820a043468e41bb837609aa30cc0fd05421fa4145429581fa0a5414942a589de0ab432a42a1902a282415282a1148906d60da8a388c2f01340dc46158556268a283cd5908163b52249c76723d5099e28383ea84cb0034874426390ae164c08c426184ce098c13282611c41098e6d982631b75099e70d8e2b04ce36d2237c49308de3c3c2608f2888df12e42374467a55a49d21c7c38f0779027e917809f08cd17ae7ca8c1f18223f3a2f1cf4308063cd2241c48312b5178682081f3242a06e224bc1a7092d057636a815c8b771b747c38500880314ec8d641e58a76079214cc4051e710a4e2008299129e0a4c4b64299924a0a645074401948a24944cb42ff85fe4312042c401010916d620086148b5f1004403458b880240821f5c40107d51046200904a80c31044030441388260182207c40f00c10206040806089f313e4030440d881a0182205c40b00c110262048060880f101c0304405880a0182201c40300c1105620a8060878b14d41e2445988b23c62111cfe9044504d609a87388a73089c29c44f781fa13da149c291052502be35f80ae872f39841cb456ba10a028a02ac055014515a689a80a2860b17344f0426b860a09aa059c0b30039159e47380a28abf0b0c9884371873e0dc22adc883037115565f9877b17e10cf61a08a5c866f0cf419b8a228aa7150440b80431f2d145e42b931d0779142634189c7051e250a0b6c16d02dd13ee3af833113610a8e15482a3052e27ca11ec23d097212dc71640d99c4a08f425d8eda81ab035406c899e81ab035406b8a1280ff01fc03044e78d9224744cb4473910211ca03cc60700f215847ea44e188421c6226cc987067a25e225ec0011ad20844760437780c20ba41a6809306ed12c603487e71046055a1f6c5ab04fd050e0378142864b004400c80908607029408b4269864a2eda0c2c71704d20fb20b6c303030a05b2240c6070bf606e223dc37700c110ce31381b8877b0ef4219806088bf27443bf89f088b33b043578f1c88a33c6435c8ec08883357c218c1ff1d3508361068a78885f2d9419e8bb687cf35640b98df6878f357c0b98df8877f11ec25843039afa05c469842c38a7e09aa119c5d32055088e41a87af04f506861f38060829f381c0b98d70826f05143c441098d86325c1ce40ef8e36264a06ec0eb01ba15942c140dd81ba042422b845f074a06840cf88a308421bfa06ec10908ae117c06e80610ad203bc30e83ef046503be32e80ef03550426084814f026e037403085ed0585042609b814f02120d2c181414f81ba018409b83bf07e203ac73b83c7085e10c42b8873b01ba01841a58339109a16d40a7822288630fbc2b4853d0a06139c12f84330bc60f4c22a84db138110be1e380dd00c204dc1f8841d09ce1aea1e3c1370ad20e9427043bf87de159a181c26b077d0b0e64b92991fa904262b58753021104de18180dd00c20e9406583c70fd2159429e831313864214392819f04820ebc21083a5033e049406e8061026e064437d83630586228c252843b0372187430f802e878f03ac2c143bf88820f1a181c0cb11ad08ce06e8061046624ac46b42338082235a077c73717d5037606e842f01de094c1a340dd81ba10bc07680ef139214f4181865e81bb037420080eb012506be4cc899b0ef6261a06ec42f01de100411981af06ee439c3e280dd077e1b32119c7e90aca14f4218857e835f03b407780eb074a06bc2b890170e76116c02684550aa600a42c58441046510c621885710e761e5a218c401085e03bc1df87c506ee1dd401d83a50aca14f482a819f0136205c25281250d750efe20083a50862439c1df86c90ad219840cf9341017e1e5a220c5710e761a42218cd6924a23c32217c3a5062610ba119c2330d7910be075855f0fea100422c85710e761a4464a873b04661c943cb8f4d07ce243219cc3390881020e0418060873b10c41ce806086a327ec87440eba21a03ac64a80a306a10f1e3cb89cd04661bd21a8c6910f2e0d4425e846086a3272432b81a9069a3b3414d8450837310bc0dc806084af0f1c03040238c8a008a0cac3830329)) (q (ReplayFast.packedGroup 6 0x6e2064c15b0bb2135c1bb40c3818601a44578e77102d030e2b2885f033e019c05bc35d2515028e00e854101461ec48798191016e0ebc1f2885e816f007405187b1068a15040c890f30232108405b8d5502ce388a05bc17f02d234b2051c01d06ba41d43ff80a320ea038c1ae87ff03ee14a40a380bd0aa6046a051c3450146046c0c580a9815205fc0ba8d22815335540b98df481470ebc1f28816803b004c0d485830146007407589130a1202a41b98383018603e42b889d3068a064c06481410ef6063408980eb003a244c4e98345032606c406481c30ae2142405180ef016e19ec0738335138d064e28480a30002188435480ee81f303ac00e8913014607dc8d180f90eea06344368000831b0bcc28480c90282063449e89370ade183a0c6c33b038a17f20a0c877130a24442b7837881f30bcc331800101922fe407c8a430bbe1dec0e2898481f3142400080f9065a17f41da87f70ff23e0c444876310d21a1c43b81c5129903e62b78ecc818702a41c1834d01520e0c2c1856f192a038c2d481a9002603ac28480a30186023c2278df5075e05cc6aa40c3870615bc3a140a98352004c2c180eb0a12030c0a080a901f20e6423040f9814615bc2cd86fb11c102a600981a90b06213c07580a3015223dc472893911de23f41a085bf0c8102a62c18013035203ac0c980a9139a0d041d888d9129a277449740a9909e028c07580c3028203e40c985310a5e0bcc28480a901d61dec0c689ed11b21924069892d0c1a26fa0c9c0eb0a1203f44a18963138e0d041bc896881f30bcc28492ef0ade000407780f90bbe17f20a0c54720b6064a07cc1c5132221dc153898481df24d44a1893d129a290c32040c3909e03ac28485a90aba039c06185708193239449c81c51301030e1bf818d25de0d1405b88e512724c9c4c040b7800206c43bd857301f2120c993898e802702dc2c192f50d16028c882801d018604a428c852f12260e242b7835b01de066c0648955127e24dc24f8013148503be4d084ea81930074489838901d6030c051868b25ea066c00988bb03e20d142b78129072e03240778141135e26244fa86e506fa0adc752863d10b505063bd833511dd03be4dc877b136d03261a2830d058a0a3c19a861113761b944da40b7a23e0e1c3d881af03c21cf40a08fdd016e03242a0819106da0ea42b28533069635540c080831d86140c39280ef1d9507860d7814100fa3f741c385410322447c2b285330f620d2c19c8d54835f06bc0d68a46835f447c4ab4141870e1ec488f80bb12ae0e1c3d880bb1fba02dc064854103220db41d483bb223e06bc0a0897b051e25aa0d7c9091315050688f83870f6202ec7ee80b7019215040c8836d07520eec0a083b3052644a40d74141a23e0e1c3d880bb0e7a0eec2aa87f502820c1c0f0856912d9155688f83870f6202ec7ee85650a82064429980b701920eec0de885f111a155414789728aab02ec39e896d0aaa1d022b4c8b722a622f4901896e8aab15040b38083040a176418387f48a7f0a4c15489968a670ebc457819c89ef06e4465839c89d3178c7a8445b88b61a3202bc20500ae1f3c2d944078062084404243df9e6a3d5c2028f42872334946ff84071bf90c9e1938f1285ef0bdc76743279ae2101c785431f863e3cc46ba840b1e5d0c7e18f8061080e3cfa18fcd7b080635f2148c2911e690ac639a873300761b8c158877685f334b40af8d22854b0a9447442f79ab2101c76a42978b2a1312148cf43080e3602144ce4702ce3602139c1a71779008e5d482730d4e008c2a08289018a45fc08d879521020e341db8fcf084a142a144cbe504e615048828289159a460c5fd428980463062139cba904e60d045384273852e305c60a853f0a6615048828acd01d62cbc5fd828906f10156141879322ce3f0c058805522fe0f7c148856923620e2c2b38733063e09cc043830108523264200918d023e1b3488783710d4909ce7e180b122ce46c414180550ace046402d82f710e2187419383f923ba09cc17c42f78d9a227c0dc4297982a159c299402389d2008c059c5331751008e64a80d305ee45f42a0910517521bb427b80b307220a5c54e90230fee1f5c2aa8acd07220a5c3ad802317f915565a9875b152d14fe1758c188a67069c4f344f78f0a305a274c2eb18290cde19b8bbc89c3069c4ef44dd9e0e35a42098f1889673f0c3394467948a069c4d344018a8214c21bcc3790ef61c121ffc3d10a0a186a191c3ff106a0c8a1f8ce191a6a07fc70f43ab9e8e36142038f38874f104c6c042ab85562ef21acc74922010cde32489f88577158487183ab08910aae5c78649155d06d60da8a70854f1dec320429d9cda368a148c53f0f2645742b442858aaa2e3a13cc71f01f509062fc84c483df432402e811a8347043c270416d9e323c1c2028f0c811b0234327862e829b18fc424808e821b0d748264105873e089c94f41019062291c14e8aae817703f405d814d09ee089c08087b520ad040607e80bb029a13dc1138101068a49ac082410182020ebc2d2410582020ebc05d84f701fa05341a28285021a0e941208c410575040605d84f701fa053408092a7202d040611389cd01fa003c00692ed06b2445c1c3825081770d2c05d40d78d2a1a4c25d84b71c81035629980d5097613046eb40d59b7236da05dc0fd01ae) (ReplayFast.packedGroup 6 0x976204825c88c7127c76f42a7853a119423186c50a460a9a1c9c3730726145a272c0bf00b9130e01781bf0a99124e19f85270a3a464431b84e509260a9a061c255018510262048f3308063d02204c25d0812103c79744b1853a3eb2256d17b0a59127e76a84031d9d0a8e898838525510a3615189f9051a283a19bc337147909767988f3f080a3d3a05ccda104b9029605280b885770aec05c44999f9a02e21ffc3ff0171008e01180b88803100405c4497903602e202ac055017112462f580b88893112405c41e583ca02e203cc07901710ee61dc80b88917154c05c4483896202e223cc4ad017111d68ad80b88037006c05c43d987b202e2239c61b01710e361c680b888c311d405c445b8f8e02e21a7c34f017110d621a80b888a322a405c444f8e5202e2222c587017110fe28680b887cb1eac05c43d790aa02e21e7c52901710f2630980b885d70bac05c40bf817e02e21e2c5d901710f0e3ee80b887771f2405c4197832e02e21dac5bd01710ece36580b8876314ac05c43ad8c5602e21d4c3c301710e666e080b8872f47dc05c4395a2da02e21c8d10b01710e268a180b8870f420405c437fa23e02e21bec85f01710dde40b80b886eb1b6c05c43738d1202e21b6c88101710d8e82a80b886b71c0405c43459f9e02e219fc56101710cee2ba80b8866b13fc05c43338a0a02e2193c50301710c4e29d80b8861b1e4c05c43078f2202e2179c56301710b162b280b8856f160405c42af8afe02e2156c57b01710a9e2bc80b8854b15dc05c42a18a8202e214ec53d01710a6e1059131123d0a4e44f8118851f0ba41a68458850f11447914251872a02e211ec0b90c0214f417384c3005d086e962903f080d030605c85610236030408c86a7037211cc22e84550b2a165c48e91d708b5083e415889083ef41cc70541f39bba3d5c7a1846b10723d7a0f8cdcd1daa3b8423588391dc907862808f1e838702e429e85f505ea3dd434f41b1a3ce09fa0d7c0b90a7a17d419941a98172046c21484270c35066e05c853b11c5064e22280b8831f45f405c418b8172108408e8679096104e629682b30271061e05c803b0eea1b5a0a7c14f0fe9058e89e80b882b738f472084051c8905560368c96829f053c392815902aa38ec76583d7055a0b4a0aac159031e155c4e282ad1c45053e38d85a71c7500fe01f8faa82931f0c2d741419fba02e209dc8a50fc2311209ac84b017104ce1018ea8825b3b54786820f043608740008d7b0cb23d02089cc1124561b3a083cd591dbe1054283931d1dc103e674981ff1aad03b60f980ec81eb4bfc077c0470ca103b60aa92150739038e1d7825081bb003c0068041089d03660b48d68814b029404e8fce81a3031433b8764819710546ac40c98542259440c89968187122c0138ac4817b227c27987ae817306a400384968153046c6c583bc8147185c08d40a1834e261a00ec1ad116a001e003801c802708f406c4007800e004c7bc854b01421eec87987b1032202e41ba834b05160ce476040a1800e004c06185650a960d741b0836320ea0e2c1c1928f033e028406586bb03161eac07a8149079211541a282230372037419c862725aa212c76082a5029d02861c1800710c60d742b2819f023a04d4947838b20ea0d8400980c31ef2152c82a885501de468c0644013818a213c089863f02360d7433b804306d9001e00e8007115204b40998013087e16741ec84b10231004e05480c3000e22a40998513070643cc2a080130146064c91180d110ca041c18980a106d2134a054c0070a260d2a051c28b20ce18aa003c01d0aca150400380a321e6205c2d6835d01c626841b640a3800e00742a080bd0f56028c1d7907510be0f940c840a3803a001c05e80b101f21eac1a280a301d6004c2a086d10aca0ba408c859d01520f2429280ec81532234174883f015103e62a0836906c60db40c840ed89ea35bc21081671c7102a650482e9015208ec69f40a985d2059c0b98a09047638542108dee811f0a745624007802600740c9813b018615042b280a90516168c31585ed074a14e407680f90a2a001c3ba808f0fea05043a38376828313e40808163102e113c09481410106061c3dc888911d60a6c4b389610c962572047c0a9002604040b1801d051617b42a08539074a159406185a301f214548d18479068a14340ad4007803a004c054828b0bda150429c83a50aca030c0c985a30c5603e428a922306c603b4080857d000e264c8d184d30b12147a003c10102c6001c227808f0e8e0d341c881731ace35cc0d083b312fd058e1d6833f129d05060a0816282b71bec474832681f3150408086d1069a1c0437d82e911d239c46b8821112ad02a6009801d0326056c03780f90a82488c0c580c3069a02a20adc013003a064c06185410aca41d42d687b103224894796930f068a056c1ad84ff020d064e2a08565050d06361a684dc8283050412b818c82c7050423b8163031b25440d68a3c82c714d4248882d0f66061c03f894712b20f144a54141948206b44a941359fee126409a4107820e3b0c0c08d54820f05fc0c18d5a81f3007440b811d21e60d841ae85650a8216b47e180a30186004c82a885502c643f406491a301de03e41a683770e020ba408388e91d9103e68d19055079e227c80b84e71d321eba077c46508c610ec1578be70faa)))) (q (q (q (ReplayFast.packedGroup 6 0x122a141c1d3012109ce48e81e700c10796353862683a70794117842903a60d341748ec10d6a3c620e9c22f08520c9c19982690d9e1dd418686fb069a0ba413981d31e3d09ce01182731742069c00389e284e7192c5de81a7000e27ba134c00704d109960188000838307046b4425d82ce05cc6f34031806216143df8406845f08bc193811902360d3417482570092016c0b38e3284af05cc0bf8e00845f0d341748d6884170d341748ec083cb0d341748f1a82c348ac961409b841636042058f5102c20a440f2809b02e63842105c1611e8507960b08d811eae10347a1416183ca05841d38f5683cb424c144416182c23d5c0f2931d0f8a00341b992fe83cb058479e909303c905866c08f35045e095c10584a11c2205849a08e4684af135c144422f882a3d42105cfed07ee165413241e59c7e059c6bb41df867601fa09bc00b012501861058ee080bb189c03f800b0372009c23a850a8017002c030804703be0f6c09b802300ba0c4c1b1846103ca326415682f310ae144406b41df818a018400580470ed107161cf822e831b0d34336834a826f0184005833f06e61392061c7950a8a0d32056cba90e9e305a030c11b001603bc013818d073a0314445402786260a74864400b8186189c00581c50779002e12e83bd0016030c76f8ddb1e9e043c87382b708e63d4c00b86af004e2fba005c13700c202b4798855104ba002c0ef80d307ba1a844288edf1e9e081c2f385b90bfe4d4c7a940ad81a60464056825702ee382212bc0ad038a100c0bb8e811c150716056817704e502b602181c5015a09720e2ce8102d64cbc71e84031c81018606981c504ae0184753840f08063ab47408ea880c33a9c0308d4c84af095c08c42739c12103c7074257970e21ea0e2c90104ba04de31380c3826e0adc36282a10036063419f831f004613e4061413784ba04dc0c6c2ad067e098a09bc2b7077a0974036829d002e04da061c34f238a0adc3618e81031a030c8928116831b06340d0c37f21dd0636087804108c613a4048806b04fe3724000823b031a07ec755418d86fe27ca06dc4cd024a120a03fc391056e0ccc06d807f0505036e38882b680ff0e4415b833300fe098c0d080db0319068615b827307220ccc12b8299027e113c03f8263172e068472082b506fe480c1558aaf168e3d0c0ee8001038a22e214cc391056e0ccc12b8ba884e70adc19984430722095c139428384ae01fc4e84273856e0c4c1c683b7171d095e12b807f04c6069c06d89de84af095c3bd82b700fe069c38889ee84af113c03f81a713e106362708b9681b73d2c0d0802280ff0b1415b82af0626142a01dc2e90319005e3ba803b06b20a9419d801700fe036c41e825705360f3474b81b9060614b4269812504c1095e00b83592682036c00b901900fe20f421940db81b601fc00b835904ae43fc9a0843284af01fc1ac82a5050623d433941c182ea349a0c8ce0f02ea3c6206dc04100860dda03fc01706b20a943ba803b0d8a01fc06d833509a636640dc83032032003c8bd40db80fe0c34362801706b20cec15280db0322095c0e04261890616743be4257a406142a0e0c1b90382075664c8dc5008606720e0c1b900d2142c1bf82ff0dce17441df419d8742051c3964191802e1b1403f80db200a06e206dc3590a160cec15287750076075203fc01726820d6200bc07f002e0c343ba8359054a0cec36283070d820a640c8819d04e60cd40dc837f217e036c32a8401092e01ac6088929148d067613981b9066a00ec0ce8261003e02c4245419d834e06e419a806700d6039c13f830313c614b4265847d0c1207044618ecf04ae275c19e819d13b60de44d94261837200ec18192ab0052010c130427380760c0c267419d84e627620c8c07f0532005c362819104c606e20c8c07f04c61dd41ac833b002e0a943628307061a1b0414c807f03220674130c15b02be093e24f8e0e833b019c06f41918a1600ec08b819d06fe1b9c74c87210a4a0acc2a7827f032211441af865f049e0d3476081fd1c6610dc461407f802e1b1414c83590d82024c0dc84050a16200c901859300fe34c40b4818c80ff09fc0b3807f04c225ca202c0170d8a0a641ac877500760a9419d809303720cd4267863322f6149446d800f1f2d0cc60b9815f1a6d0a661ac90a106360dda105ced5080a3b3a06dcf5b05323d1a00bc62706b20cec06d8017054a1dd401d8093037236640eac83d092a003c25640db802e0d6419d82a50eea00ec204829b079a06e418184392556082c02181390cea0dfc25984010ce6043c035818f22e63f9c13f80db034e0cc43c081d51ded036e49480da88730d64181833b0eea00ec47d820a86071494181917a84170dfc1418672802f0d6419d82a50eea00ec10583f71fda167c48f801708721d2c26282b30321082e3ba803b06b20a94105801722f6133a105c35906760a943ba803b1fd6167c10588db112513162858358872739140af8e0e86b30e4c31384c506b213ae04983bc872713140498392898b0d6427586c5061a0974262837f1d3113ae1ac829b079a131412e435992060e4c6cc8313070e11841ac43938d8a0e4a259c37f096513460ba8e0c87270e741de83931b31127e70584051c111026077883c87bb3d3c76f8ddb108e3aaa1e6c6c50c4d017626883cd00ba0f742ca887f0739) (ReplayFast.packedGroup 6 0xd3415c800907a20f4c03c841707661bdc1ea84530356180c1f9813b003e0f841aa82c506a6063441b835f06ce029c42780f6827734ec17d834c824f020403c80cb053a0d14232843d0356373c1f981271a7606541a64127868a107c1a740798276032c04081cf024e020409d80cb00f2073e20d841f008203141c74163819601e605f8079097d054e14e81528277020420c85f9053a04ec0a9c02f1eea194c311413b883a10642e48923017d049e1938126801304ec004837b03fe32c2093c835097d032e093808102a6032c7ca88d3246d049e04081530196058c2ca83f3024e30441a2843d17b60a740e7819525e1073e6088345087a149c1a6834b039e2174188886f0051049e5ed8465238a242c025843d03b6076401482d50be2410c09341638102054c0658145005e1754232824b03a24bc416e816283a307441a64145853a05120a9c29d0bf210642e7802f028b10ec7ba8c110689032e04080cb083e0c9c41a8948819702fc1a7807912921244036841b088a445a041c02f04560762040c0cb26b6001404180811fc60514005805d05120cfc26484b1129200ec1a591a304f1051606580831fc6353c4a480cb1a9e020c040814505120ef20a2c33f019600141a5834d028a136c258919311d905160658d4f010602041de834b1a9e3f8c430818d028a0e840a5c0f70ada346a065c08301023f8c065815310c24d041778093104e0d2c0c681450742052a177c4c92682218419f8fe303fa0d2c1a6818d23460da4258827985220806177807304f1054e0408083001613aa0a5c0f7040105161cf818c81973f8c42b911b21e20a2400587f502a6350c19a84bb081e10546bc40838bf218942e78e811fc61232040c76d05fa3f8c14e8081001602341c984550235020617e8fe30102114c04190a9003a032c1b2838c81073f8c17e808d053a34f43e6839306ca020c6a2408185fa3f8c0a284e70102245a0a2cfe305fa05142ed84be828b051400680190dd20cfc7f182fd011a43a40a58874852b0a5429f4393803a133c285438d9d5a081448b43658196087c48b40cb81963b8217ec06d05f90d5e46f800085fb106c17e421786ae4c640008215042e35721abc00106ae35b41098d5486af08441ab40bd817a0e7209ec38d027a0d921c6c38d1b110e4626b8158863f10b418f438d9ab21ae46bf4285850a1dd415843799c4e1ae472243658e4a155c69c40cb81963b7a1acc29d0e6e3f540178019087649f21a8c36d06c50cf67708ee50d5a3baa19acd4307e212ec6c68eb903fe3a2a18dca470efe2a02189c3e1096103562b680d4860f2e5c0d3800713bd0bfe21480be85db127408c42558a16002a047c255011d08fe74f8ebf040a359a047c23f011d09366c583330635078e22884210231077606283e283930c9c0e982b5049a07720cdc6fb1172140479540ab9f860c0c055800700460ba408b811b01120d3417581410666066c17687590f5e11bc02dc05b06ed066e199811b01120d6c290819b07fe008c23c83bb1932109c20d863508de072471a8f251d8604fc0f141c982d638c471b8d951c4607241bf82ff1c71050637d84a31e3d02ae00380ab20ae1362055c0071f8605041838333056e0d3c3ba900901550c1e7e1834d09c50c0e15083c4815722fc0d281ad01550bfe74c86e70e410b4e2358dd2856727143fe42b185e607920e6c1ab098505262e381490399054e6a18153082a0fc2100c56d040108664208d5904323b82155c16909b904f61698b7b027a2792027c11d009e00a2141c0230fe9079e0f38282833b0e840ce819e83d30f8425241539a6634bc2078d34829710ec21e802f07ea00a2098c313026212aa079c5c901bb0a6c3114051a58a1f0c0e6404d80e203ca013c01d01ba009c144833f02a6052c02882a1030e10fc026837680a342840f4805105a21aec155404d809a115487485990eb90aae44890328383095c0e040278512009c14cc2a108e9009e013801d054a420c003909a85130074285402781ba0074013804d2192115487485990b22061c26984a5058a056202ec0dd101e007408d804d21d216642c890c90512061c252833b009a0d4402e428989ae0fa42ca827281bb037400e832505120d9212cc01d04b20d2a0a6cd311c8a104c71e40dda68206e200ec01d000e22fc0a680dc84c70cd413140dd866a0ccc13180dc8523046408b806d209d03761998291023603743b5429185320cd4199829103720c94020809106ca01ac1ec815b004604fc901837f069a1d544d44291866601fc00b829924060a4496c834d05d2082c087804110f600047838f1b1d42374c26a8f0c85330ccc077876b030e0c4c0ef849507b6165c278852c85230d34174847a829b0c4c1db843d029909ce07790e883cb0a8415740c183a60794148891d0232439c06081b883cf1acc35b8ee081830a4448e86a703a60ac40f2850b023207bc87380c083cb09cc0f281d305220f7c0f3891c85231a9c0e9862685073b8c35c8f5684e70c1448e81d3008e43a42cb85952166079435388950d3e063c07584a31ec107960f28305123a074c02390e90b2e165485986a705061ad41398ee685070794182891d03a6011c87485970b2a42cc3538f5b04e7225434f818f01d6128a0f2c1d303ca074c13986b5050601a445d839285070a0c00882898082)) (q (ReplayFast.packedGroup 6 0x134007800905ee123424081ab121601ac1a58317068613b2035c7eb08f501a604d810112ca08ec000404f809a003c027848c80a30bcc72b404f8c4e000c1a6804f069611b4026800f062e1204818830f1be20b9449182ed0ee61e5434e80e4809f189c236800306960134007804f00a23954034806b00ee0c5c2408df10a3501de007848c80a3189c236800306960d341d180a70b92471421e805107460bcc39a83170ee6070c13881eb0f05013e3138003069a0d2c236870300ee0bcc1d187730386013c0f5825280ef189c19387f500060134007800900d2000424682110686389c2608ed480d339543138003069a11b4007806905ca40c40278295030a357a034c7950d3a3622033d2d30919013603b806700ee189c441846d00d2003c608811b009a013c14a407780d2003c14e804701360a24362847480d318f4033801d008e42a4232922b048a482a023c423008d019e236862711060142026c06900d601a43538067009a3b8a033c00f11fd013660885d5001e02340048bdb00ce075c7ca91b905aa06e43138df1068a1a6c135804f069648bc026825c80cf003c335824708e217545ed834b069a1a743ca806710b901a60078d5880a3002400781b9009e014414a8fdf02c21232028c29d1eea248c2328009001e06e402781c3063e0234001834d058e0d2c2218069000203e40288235013e01dc04087950abe0b943f183e681030e8c3b982d7063201f612e82f880ef21e424c869d048501a696485cf24562f6c01a82290be21a743ca8067862216c2027c00f00060d341a5839f011a0ae47cd80090372013c0348464809f000c1a6834b073e003c04682b91f3600240dc85c91c2e019c84e80a7014a0cac40f80770236032480b90291abe0f1c0278431000101de007800900060d2c1a682b9073e06e40468f9b00d348ac246400380fa01a40078009010201dc00181ed03d6022c0494077801e002403b860103d6024c03b808b9106022c1088000812706e41b782168117000410a8ec080070e7c4a48921000609f42e785f70641020600788ff00d2003c04090311106022c17484bc81170ae41c193008103020403e800f001206e410b808b023601ac11084588117033c7ca4081801e002409a891900ee42e41da832710160b2c812823d003207a40dc407d801e01f447f82211ab2220c3f5407d801e35a203bc94921a62482035c07d132d01a619c800f001201a403b8ec100d6359c11f821f04223c444418e6680ef003c004891900ee385c211932c80ef003c00481b9042e25241e98f95018e08f2035c06b11fe01dc22c8c0480ef220c25e406b9e3a0b4c6b488ff043e4b4c78c40698672020476040139f163ef2007c007002601740348087001e01ac1d780fb07fe19da035c68f00d3003c43e856d1b9a3de4145405d851204da026cbf7062242ec34d40478c3a187c0a9402584661c2481540138026003c00e832701a2024a009c33f017d003e00780250026109402e4013808e003c012804d0a863e54004801300160f4c0df834b0d9206ac0f680e2808f003c012804d0a863e5405a80eb008e002400981fd00d60244014842507a606fc36481ab0c0a07b419c806902b211bc059406988fe0aea033c27f073e1d82026c025001e013402ec047018a1daa026c00f084a009414e917f070d009600780470012024c3c3808b254e10941e9827f00d206fc16683b904fe1fd406b81c524c5003e012805d0012004c2158327053a003c491846500820ebc73b83ad0f0e09fc03b804d09361f2c157404d86960ce476087f501762044719400f804a0024009800f009a019c88b8928809b0024009800f009a0d2c1cf827b044e3ad4494404d801e09fc086802500ba0024009842b064e07f475a8c110baa445c082866505c60b3403b83390e4a0e940a7400f804a01ac007804d069a0ba405b80cd06c219bc32e866901923b02066c02500d64a2a026d1930f0d003e0128787001e001c02640258012004c02e8025018a23748bf932d06fe045c1a580ab0eaa1a6c913402580ba02d41808089073e0afc0668025265903360048013019a038e0fe88dd0699033606281ed0012004c14e8465068a06ac088852301c603341288795055d033613b811680bb00240098093064a002c02e8289067e0334463806b06520d1429384ed01c741740db40cd812600240098325125201142d5810d109d004e0098427060a024c065c01d0015004e06580130276033413f858f0bf60e7c14040cd853a0ebc23283450a460bfc1e682ae80270a742e4892308ca0ebc066806b04fe004c41c82ae802701a42e491c5124610a430f8399010e124c41287f50192004a066c04105fe0242065c0cb044e038c2e48f81019a4c948f992ea81c7032c09d822b0bde038a09dc1bf059a06ba071c2271f7a09fc1ae80e2819701142e78145005e17d42fd827f075e4a9c03381a90121029e1799280810302ec4cb82a9130d01e613f839f04fa0dac1168fa9106d002604080cb082e0bf403c8009014e058a093c2290695032e04080790012029c065812708e6107c25f4127877220d2053c5f9083237c4232400980f202040048419083a0a9a004c0790102049c1e9801f07de181c004401f853a00bc21d848e8013020409383d107a601e400492531ffa0d62004c081024e0bf40658d3b0696) (ReplayFast.packedGroup 6 0x21ec36183ed0032182c0f880010ede230c0d38a89047607ca005c00b001a0c9400e848a8033002c00b8627001a00443628289004a468c07382590672024402280410031003602d81e50016005c313801d00b615ac013802513ee0eac08c811b05ee1b1404d803b018a00dc00680e900e20dfc7e3848d1186069c19b403b80160a2401291a304b20ce423d40378802128a013c241002f002c01b8027004a005c01d815a802f005c01dc29100da043c06f8376802f057c0b4800b00220a941928027051200740128061049e05b402190d7041224ec1ec88dd06fe27fc00b892907be4bf42ee84fd0d920d2c52382c1034e06fc4ce4037804a002c013814d05560a240dc811b0232027401d834b23460802012c00b004a00740f7402580b6002c0c380ef004a083c06287d0804b032c02f800b030e1cfc0288395004a096c02d83550ad61a9c02a80ef0962142c139805d0b32000c4f490a92166031446e84a301fa00dc773858d078236aa01bc0fd1df23a247b98db1006e1f7a02fc05b030e0154077800b0196142c1aa873f21660ec414e917f018a23748418795018213bc21789270e3a0d1c78f405d80b6468c0de90df0e45016e005833f03be095202ac00b04c60a5c1394051819603d200cc465011d0046007829900b9003e0088055001e230402a8051056e0064214801100be0ac402d405f80aa09a2007c05500a20adc00c84290022063c007826900b7079c02d8c11258e24a2007c055056e10a40438011001e29e401a828680b71ae419e4055810e100402f805b0ace0adc21486cf0cb6235436682eb06660c9c008800f069a459c02a88f302ba06d41598e3a80bf016c15b805108521b3c60880010d9a006410989290c020fe4105405b856e014421486cf18221b341998089010e0044007805b12524abc0358401069a050202dc2eb11720042028c0870802006400880510d7202ac13440518022003c01c8ec0809f021c2004019803200e6043803588020d3200fc40103a5006615b84290022003c78c401582920b1c1a64011856e00440448327002a00646f0810f00b5006600a801101a6045c0c58011084a3cec709803d01a610a47ae85b91dd6005400c83270112021c06d826102ea3c8c00f87bd10024d642d78f6b025602542348000803f017c2f286a1203e211c2088eb308d60c2c9578f68802b006400884250852393c00f80d3021e018c7758f5d1e7636b401a85b902be00e470980150b1620243d191cd00020b7402781d2802b16e42f28cff1a02112c223844d1eca013c00082130472473401f87bd1fe2407c429841107d616d43578014809f17545ed401f9c9e00640088429010e00d400f80fd1dd63d746f08eb30bca057c0cc82071c261fcc04b82d10699007e00883270032393c01a905d003d00d60b48f22803f393c01184c11ed90066008841f1e95004603f82990a15003e3ba807f001e006400882eb00aa0ce2008c019001e0954175832d0eea02b445c833905d20d0415c8ba1177a2efc46e8285003e187401a89d101d601ac2ae81f500220224490870b0226046a01ac5590a6e11dc0c484c7155e0e0c183878d0dba0e0200fc8dd05721b3c26390bf2409006600c877505621a7200cd1310eea0ce4174820d09320e1413583c90de61bc418d8003068219c43238aaf0c620a7c19e400f8eea0a62004c1a50141001622f89ea800700240078005003e006409a831f073a17341ea8051006a03f448c86232062000c2a4808d069601f40278f95000211040348079030901a61a582c507420634167814702a20c4a027c34b053a4ba41b180fd01ee033c07f403580ee014400c800f000a002418f83d5073a173400f8997009e01a433e891920620e6c001834b00fa3a6c6af8eff03fe1e540008f95119a00d203ec29525d20322034c99b00a3003c002800900320e7418f85cd003e0bcc48c86230006167c093404f92fe00141ba81a71281006600f8018808f361c6be84b71af5007e002829d055a001400f8009001e0e7419f8107056e1b14005831f1ef205e4034401f800a0a741b1800f000a00241ce861d063e173400f8455039a00bc0d583d507860a741e282b70e421b0c1fe808306d60d9c023848d073a0d0c932811901aa0a0a023c921249a03b200cc627001e0014004839c800b00240078047037200140278019000611441a64005809e0064001834b069a0ae40078047000a020403b83d30fc62f6c16d84bf046e0c54433830f01e2042c0078047000a0144184807d0f3a0fec34e407d84921e5200cc047001e022c25f808b00ee013c1938047003a003c00c80050d9a39fc3648217067606ac1a5831506aa07b41f08121051601f200cc04f07a60c9c023801d037e0b9c11e880b059600641f086cf06761292045c08100ee013c1e98f950116024c067823c8127199402386c88117199402386c9008e003c0df814a800b00141ab4081858a003c0238009009e24ac00e829d055e0204001934506960e841e7819f0b2212c2040c2c5009e0f4c0078047001224ac00e80810cca3e5410b835706960d541d08591033d0206023800f053a1b240df808112920d2c1f28fe1079d020624e860124960df203bc00f0e7d01ae162819c809f011c00e800f2152013610c8000808f013c023806b0e9a17ec026807680d7013c0238289067e))) (q (q (ReplayFast.packedGroup 6 0x19400180210002123401283eb096a05644648350804b01946ac880d10263fc481d90eb0d0a096c6c182f51b020d1c11d85c1058e071a001c0150032005c3588d4d00ca17cc18f800b05e20c64001804704cd00766be81831ad1005e00c8017003a34c401380251ad2002c19381190236057c693804900d63564011813f006a0dfc07488c2804f0cb406c40259ad234c40058333064e0464012815f1a4e0d2416e8067009900960128725036a361a012cd3102be349c08c8d5905d6063c86f911d1b0a0094074837f050604fc27d4025831e00da00ec017004a0ce4015802d031e00741a58026805b002c1938725036a0d2c790402b804a002c0438401001610a40e983490059009600580870056002c00b8087004a00d4013ce3302be3802012c00b0852009401381d3069a00b696d81b6804f013c00540258016003c044833b054a10a40438333064e00743999131061a063c53c8531059245fc1c581d3041604e4147811f0c660a341b885110ce1007600580870802002c199834d21fa078200bc00b06660c9c00e8025004e003c043833b03aa00b400b8e00805b002c00e8027010e00ae20082e8804f210c0e04025803a00640058025000206dc21487d2804b00740058333064e00640128027001e021c0448425067609840ea812309be064410e82071d4200ac0ac831d03920a8c01b80b91e3d00ae075806b0bc1009e1108d68804b002c193842911fe01d445991c101d60ad200ec00b007200bc08d401980f6007408d802f003200740128167002a016403d800b01fa389c0b98de9004e108c84f800126360844018803f1c8e12045fb402782ce00740b98de91c4e01ec08d8025002a016400580fd1c8a13dc10f822f1c8e0b74132401d82ce00740c08e42803b009403d839d063e005400e834a80431734005805306da0d8c1e28158803b1ac403d82f106220c64001801d263600b484f817b00863e72001c31906221ac42e6848d1f3a014c84f80211f2a000c092804305b2050c08a400388f20af400183e28033006415b401d81fa007475582251d6100660128167002a01ec0138033023600f403d811b0232016400c842100820d2c178806b0056012c246801c8067002c0138423004a059c00a91e3007a0d2c17880451c7a387401d8033003901161a582f1069a01ec3f68311072e0114028801d0086123200ec059001603f400e405180864c6a022c34d00163acc021848d063622e453c861d07f1010e2f8922a808305cc6f9403f801603f404287ad1fe2389c71e8e1d0062086c8f280571c8e110c11a91091c910066005842300f603f47138e3d007600cc04281730f5a37a47f88019045d00f60b38025004e0d0c7278e2700f6002c2118481002a016407e8867069a0d2c1cb830f007a00041088031063622e453c81bb1c8d00f62ad85f1022500ee71382051c39009e0058327004a059c00a805900f603f40dc802707ae00ec7278eeb1eba0564017821f05e20c546d68eb3005a007201dc00b066601ec07e811b1b1608bc24c802f1c4e391c72280e10a1e05cc725931b094e37a2017c00b03c608ba013c07b0372002c19986cf1b16046a012c17f02ce38cc03d81190236108412b401d8f9e18ea00cc00b058e0b8416e800108d2072c2e385c51eb6108c79c4015802a35ec08c811b02ce05cc72084211c1500560058087002a00d4786401794d204ac2008a2e802b002c00a800f06760c9c0ba81691c160754720401580163cfc00a808908c2064c00b8261023a006200bc0251e7d005600580870802005c7a386d50016005421585d7001e1be437e81f907120c3406182e91e19005e79f8017003a3c341a48319004b05ac7204017802e3c3400ec1831e7d005e00a8f411e7e16dc00580871daa0f2c754906d040e49c442988511fe21a844238dd5021e369c81a817700020b7470540159e7e002c2138f2f004a00bc70580151d52007401380170002201413682df10e60b1c7a381651c8200ec7a48319069500ee3699332802b3cfc00584271e5e00bc7058489007a00940448087001e3b542fd88b117ee00047a1823b002900be005800f004a109c7978f3f19ca21ac84f80010366171c013827520ba17ec7a28f4917ee17a41a6878b1e860b1c7a3862d090e1b4c04c4027804a002c2138ed51d5207ec00e402580763c340058427001e009c87a802f004a3d12013cf0d0076009c79f800b14d205c41d48435095e3264720403b9e1a3b540968132805f172c005800f21ea109c0138a69007617dc85588ab0daa1b14098802f04620c0201dc00b086a3cfc043819714e205f40fb80d6804f002c2158f2f1e7e021c0078485090e3d1c87a8f45004a100437d40258016003c76a830d0e923d0c355820c803b3cbc79f80251c160074243878b1e8d007600e8001001610ac0078f2f1daa00fc11a82390476369c7a1810f1c2e172436280dd0362115c230876f256e0a742548a14804b0074000800b0856003c7978f3f1daa04a4244803f047208ec6d38f43021e385c2e486c501ba06c4230876f1fb2285200ec00b08563cfc84f801982ee382a00bced5001607ec10180011e1a09b484f82df1c163d1c01e84890b8616ba008c24d0739003616185311f860e2c46880b12319002e00b800d0342005c3138027001a002c087832500221b141bf83070082) (ReplayFast.packedGroup 4 0x4bc387400f8022046c2928119000e002c0548037064e0cec152839100461ebc2d08da1190e0cc429689c507c204846f6400580160c0c003815900060064007813d02ce393c1bc832f00090066001811b0232002c179825106b61c4c90f81b901460772007c003023203a43ca800f08020d1a007d1310586000c08c80e9000e14c4137865f042e1164233400d801603cc06281a88007002c043800f0002000c7ea800d061a0a841bf853109e60314055400d8002002c04380031faa0064006917f0535003600c80010016021c0018fd50112003200cc0010016107c15083868007002c000841f0005004608d80110371005e0aa82928027046408d809d000e47a4210800b056e005c1dc83c506e61c641618d8b0d620ef436280af002619ca00bc461056e046408d809d000e47a4037842100160ad48cf815908ba362c2e9839f0e3211e422d86b10e921e540848fbd0d8a02f200ac1190346046a000c0170002006400a8e330306390a00ac019002e11842248001002a0a0c25c81691e2d006600080170032007400d90711e2d00761ba800b010e000c83940198032000400b801c8037060c2684001802e00041ce80390015000600580390001000e19f801a8003005c00c8d7d000205ac6984001802e0c7c2e68019002a002c3588d4d0be6)) (q (ReplayFast.packedGroup 3 0x6b44a2400380120006001800b05420f1400b80008007000c08c811b013a001c00280fb00e60002002c00f000a0e7c00a800b064e004c001811901d2001c0ab82bf064600442008005073e004c005800f064e000c08c80e9000e055c15f81c905d2074c1998015097a00343cf82eb0d8a066a009c00b001e0c9c0028003023203a40098000801f000c08c80e90802005400182e9001d0056001811901d200d2008c003023203a40058011003d004e1cf8fd51fae088c1b58836801f00540b74005800a000c08c800b05420f140818000800b000c08c80e9000a1b24366830d0016046408d809d001e0ccc12f80130052) (ReplayFast.packedGroup 0 0x1c00189d10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26026 : (runProg 6 (evenMask 217) (s26026,get4 s26026 0) p26026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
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
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z5320 u84 84),Z993,Z993⟩,⟨Z1818,(R Z5830 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z7240 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R Z1198 u88 88),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6264 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2797,(R (R Z7544 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z356,(R (R (R Z4543 u60 60) u96 96) u124 124),Z356,Z356⟩,⟨Z1377,(R Z5537 u96 96),Z1377,Z1377⟩,⟨Z2270,(R (R Z6627 u40 40) u104 104),Z2270,Z2270⟩,⟨(R Z2998 u124 124),(R Z7686 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4852 u96 96),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1531 93),Z5701,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6858 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R Z5339 u84 84),Z1009,Z1009⟩,⟨Z1854,(R (R Z5866 u60 60) u124 124),Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z7328,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,Z5449,Z1215,Z1215⟩,⟨Z2177,Z6388,Z2177,Z2177⟩,⟨(R Z2837 u103 103),(R (R Z7580 u40 40) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4698 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z5560 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6748,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u124 124),(R (R Z7710 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5196 u84 84),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z6975 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5366 u84 84) u96 96),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R (R Z6000 u40 40) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R (R Z7362 u40 40) u104 104),Z2743,Z2743⟩⟩,⟨⟨Z286,(R (R Z4244 u60 60) u124 124),Z286,Z286⟩,⟨(R u93 Z1293 93),Z5472,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6468 u88 88),Z2209,Z2209⟩,⟨Z2868,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z522 12),(R Z4776 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1430 12),(R (R Z5595 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6798 u40 40) u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3180,(R (R Z7770 u40 40) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5247 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R (R Z5392 u84 84) u103 103),Z1154,Z1154⟩,⟨(R Z1971 u104 104),Z6136,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,(R Z7505 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z325,Z4332,Z325,Z325⟩,⟨Z1349,(R Z5513 u103 103),Z1349,Z1349⟩,⟨Z2235,Z6543,Z2235,Z2235⟩,⟨Z2953,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z567 12),Z4806,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6826 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3234,(R (R Z7809 u40 40) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z941,(R Z5291 u103 103),Z941,Z941⟩,⟨Z1762,Z5788,Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R (R Z7151 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z997,(R (R (R Z5324 u60 60) u84 84) u124 124),Z997,Z997⟩,⟨Z1826,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1826,Z1826⟩,⟨Z2626,(R (R Z7249 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z180,Z3874,Z180,Z180⟩,⟨Z1203,(R Z5420 u96 96),Z1203,Z1203⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨Z2809,Z7554,Z2809,Z2809⟩⟩,⟨⟨Z365,(R (R Z4579 u60 60) u124 124),Z365,Z365⟩,⟨Z1385,(R Z5541 u96 96),Z1385,Z1385⟩,⟨(R (R Z2291 u76 76) u124 124),Z6648,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,Z7691,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4857 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R (R Z6862 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5345 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z5870 u60 60) u124 124),Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7336 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R Z4039 u60 60) u124 124),Z247,Z247⟩,⟨Z1219,(R Z5458 u96 96),Z1219,Z1219⟩,⟨Z2183,Z6408,Z2183,Z2183⟩,⟨Z2841,(R (R Z7597 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z459,(R (R Z4711 u60 60) u124 124),Z459,Z459⟩,⟨Z1411,Z5567,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u124 124),Z7716,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1595 93),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5371 u84 84) u96 96),Z1131,Z1131⟩,⟨Z1941,Z6016,Z1941,Z1941⟩,⟨Z2754,(R (R Z7373 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z290 78),(R Z4256 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1316,Z5489,Z1316,Z1316⟩,⟨Z2217,(R Z6484 u88 88),Z2217,Z2217⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7640 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z551,(R Z4785 u84 84),Z551,Z551⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5609 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2363 109),(R Z6806 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R (R Z7774 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z906,(R (R Z5260 u96 96) u103 103),Z906,Z906⟩,⟨Z1733,(R Z5763 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z7100,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1171,Z1171⟩,⟨(R Z1976 u104 104),(R Z6188 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2779,(R (R Z7514 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z332,(R (R Z4410 u60 60) u124 124),Z332,Z332⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨(R Z2968 u60 60),(R (R (R Z7665 u40 40) u88 88) u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4813,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1492 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3245,(R (R Z7814 u40 40) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z962,(R (R Z5304 u60 60) u124 124),Z962,Z962⟩,⟨Z1788,(R (R Z5808 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R (R Z7180 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z5330 u84 84),Z1001,Z1001⟩,⟨Z1833,(R (R Z5851 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2649 u60 60),(R (R Z7267 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1207,Z5427,Z1207,Z1207⟩,⟨Z2158,Z6364,Z2158,Z2158⟩,⟨Z2818,(R Z7567 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1392,Z5547,Z1392,Z1392⟩,⟨(R u45 Z2299 45),Z6680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3025,Z7699,Z3025,Z3025⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4886 u60 60) u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5725 u96 96) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),(R (R Z6893 u40 40) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u104 104),Z5960,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),Z7344,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4208,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1224,(R Z5463 u96 96),Z1224,Z1224⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨Z2849,(R (R Z7610 u40 40) u104 104),Z2849,Z2849⟩⟩,⟨⟨Z495,(R (R Z4723 u60 60) u124 124),Z495,Z495⟩,⟨Z1415,Z5576,Z1415,Z1415⟩,⟨(R u45 Z2331 45),(R (R Z6771 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7741 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z5224 u96 96),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u16 Z1625 16),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2521 113),Z7024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R Z5375 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1948 u40 40),(R Z6056 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2762,(R Z7489 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z296,(R Z4280 u84 84),Z296,Z296⟩,⟨Z1327,(R (R Z5500 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2221,(R (R Z6504 u40 40) u104 104),Z2221,Z2221⟩,⟨Z2893,(R Z7649 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z557,(R Z4790 u84 84),Z557,Z557⟩,⟨(R u29 Z1470 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6812,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R (R Z7798 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z927,(R (R (R Z5265 u60 60) u96 96) u124 124),Z927,Z927⟩,⟨Z1749,(R (R Z5771 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z7112 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1187,Z1187⟩,⟨(R Z2001 u40 40),(R (R Z6204 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2783,Z7519,Z2783,Z2783⟩⟩,⟨⟨Z347,(R Z4470 u96 96),Z347,Z347⟩,⟨Z1360,(R Z5524 u103 103),Z1360,Z1360⟩,⟨Z2243,(R (R Z6604 u40 40) u104 104),Z2243,Z2243⟩,⟨Z2979,(R Z7670 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z575 12),Z4821,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u16 Z2454 16),Z6836,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3261,Z7832,Z3261,Z3261⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5311 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1800,(R (R Z5814 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R (R Z7207 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z5335 u84 84),Z1005,Z1005⟩,⟨Z1847,(R (R Z5861 u60 60) u124 124),Z1847,Z1847⟩,⟨(R Z2653 u60 60),Z7314,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1211,Z5438,Z1211,Z1211⟩,⟨Z2171,(R (R Z6372 u40 40) u104 104),Z2171,Z2171⟩,⟨Z2831,(R Z7572 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4664 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5554,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6735,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R (R Z7706 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4901 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1566 29),(R (R Z5730 u96 96) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1107,Z1107⟩,⟨(R u45 Z1885 45),(R Z5984 u88 88),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2720 113),Z7348,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4232,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1281 93),Z5467,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z6452 u88 88),Z2198,Z2198⟩,⟨Z2858,Z7621,Z2858,Z2858⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4728 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z5584 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2337 45),Z6777,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7745 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5232 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5748 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z7061,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R Z5383 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,Z6108,Z1967,Z1967⟩,⟨Z2770,Z7495,Z2770,Z2770⟩⟩,⟨⟨Z310,(R (R (R Z4303 u60 60) u84 84) u124 124),Z310,Z310⟩,⟨Z1344,(R (R Z5506 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2225,Z6524,Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R Z7657 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4797 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,(R (R Z7804 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R Z932 u84 84),Z5283,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,(R (R Z5783 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1194,Z1194⟩,⟨(R u109 Z2110 109),Z6240,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R (R Z7540 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4524 u96 96) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u12 Z2251 12),(R (R Z6616 u40 40) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2994 u124 124),(R Z7675 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4835 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1504 29),Z5688,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u104 104),Z6846,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3267⟩,⟨⟨Z988,(R (R Z5316 u84 84) u96 96),Z988,Z988⟩,⟨(R Z1813 u103 103),(R Z5823 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7234 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,(R Z5321 u84 84),Z994,Z994⟩,⟨Z1820,(R Z5831 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7241,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3866,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1199 u88 88),(R Z5417 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2133,Z6276,Z2133,Z2133⟩,⟨Z2801,(R (R Z7545 u40 40) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z359,(R (R (R Z4544 u60 60) u96 96) u124 124),Z359,Z359⟩,⟨Z1380,(R Z5538 u96 96),Z1380,Z1380⟩,⟨Z2273,(R (R Z6628 u40 40) u104 104),Z2273,Z2273⟩,⟨Z2999,(R Z7687 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4854 u96 96),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5702 u60 60) u124 124),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6859 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z5340 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R Z5867 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7332 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3892,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,(R Z5454 u96 96),Z1216,Z1216⟩,⟨Z2178,Z6392,Z2178,Z2178⟩,⟨(R Z2838 u103 103),Z7582,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4699 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5561 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R Z6752 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),(R (R Z7711 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z5197 u84 84) u96 96),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1592 93),(R Z5737 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R (R Z6984 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,(R (R Z5368 u84 84) u96 96),Z1117,Z1117⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨Z2748,(R (R Z7370 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z287 78),Z4248,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1299 93),Z5476,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,(R Z6472 u88 88),Z2211,Z2211⟩,⟨Z2871,(R Z7636 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z531,Z4779,Z531,Z531⟩,⟨(R Z1435 u60 60),(R Z5603 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2360 109),Z6799,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3181,(R (R Z7771 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z883,Z5254,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5758 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z7089,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1155,(R (R Z5393 u84 84) u103 103),Z1155,Z1155⟩,⟨(R Z1972 u104 104),(R (R Z6140 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2775,(R Z7506 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z328,(R (R Z4358 u60 60) u124 124),Z328,Z328⟩,⟨Z1353,Z5515,Z1353,Z1353⟩,⟨Z2236,Z6544,Z2236,Z2236⟩,⟨Z2964,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z568 12),Z4808,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),Z5646,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6828 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3235,(R (R Z7810 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z958,(R (R Z5295 u60 60) u124 124),Z958,Z958⟩,⟨Z1763,(R Z5791 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z7154,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,(R Z5325 u84 84),Z998,Z998⟩,⟨Z1827,(R (R Z5840 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2628,(R (R Z7257 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1204,(R Z5423 u103 103),Z1204,Z1204⟩,⟨Z2152,Z6352,Z2152,Z2152⟩,⟨Z2812,Z7555,Z2812,Z2812⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4580 u60 60) u124 124),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,Z5542,Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u124 124),Z6656,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3020 u60 60),Z7694,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4858 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5715 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2494 49),Z6863,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3286 u60 60)⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u93 Z1077 93),(R Z5347 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),Z5871,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2681,(R Z7339 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z263,(R (R Z4040 u60 60) u124 124),Z263,Z263⟩,⟨Z1220,(R Z5459 u96 96),Z1220,Z1220⟩,⟨Z2184,Z6412,Z2184,Z2184⟩,⟨Z2844,(R (R Z7605 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4712 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,(R (R Z5569 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z7731,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z787 16),Z5208,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1617,(R Z5741 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5372 u84 84) u96 96),Z1138,Z1138⟩,⟨Z1942,Z6020,Z1942,Z1942⟩,⟨Z2756,(R (R Z7374 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4272 u84 84) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨Z2218,(R Z6492 u88 88),Z2218,Z2218⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7641 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z554,(R Z4786 u84 84),Z554,Z554⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R Z5614 u60 60) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6807,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3199,(R (R Z7775 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z907,(R Z5261 u96 96),Z907,Z907⟩,⟨Z1735,(R Z5764 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z7101,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,(R Z5401 u84 84),Z1172,Z1172⟩,⟨Z1996,Z6192,Z1996,Z1996⟩,⟨Z2780,Z7515,Z2780,Z2780⟩⟩,⟨⟨Z334,(R (R Z4411 u60 60) u124 124),Z334,Z334⟩,⟨Z1357,(R Z5521 u96 96),Z1357,Z1357⟩,⟨Z2240,Z6588,Z2240,Z2240⟩,⟨(R Z2969 u60 60),(R (R (R Z7666 u40 40) u88 88) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4814,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1493 93),(R (R Z5655 u96 96) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6832,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,(R (R Z7816 u40 40) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z979,(R (R Z5307 u60 60) u124 124),Z979,Z979⟩,⟨Z1789,Z5809,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7181,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z5332 u84 84) u103 103),Z1002,Z1002⟩,⟨Z1834,(R (R Z5854 u60 60) u124 124),Z1834,Z1834⟩,⟨(R Z2650 u60 60),(R (R Z7271 u40 40) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3879,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1208,Z5429,Z1208,Z1208⟩,⟨Z2159,Z6368,Z2159,Z2159⟩,⟨Z2820,(R Z7568 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4647 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1393,(R (R Z5548 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2301 45),Z6696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3037,Z7702,Z3037,Z3037⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4891 u60 60) u124 124),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5726 u96 96) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z6909 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R Z5353 u84 84),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z5968,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7345 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R Z4212 u96 96),Z276,Z276⟩,⟨Z1226,Z5464,Z1226,Z1226⟩,⟨Z2188,Z6432,Z2188,Z2188⟩,⟨Z2851,(R (R Z7611 u40 40) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4724 u60 60) u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u12 Z1416 12),Z5579,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2332 45),Z6772,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7742 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5226,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1626 16),(R Z5745 u96 96),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2522,Z7055,Z2522,Z2522⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z6064,Z1956,Z1956⟩,⟨Z2763,Z7490,Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4288 u84 84),Z300,Z300⟩,⟨Z1330,Z5501,Z1330,Z1330⟩,⟨Z2222,Z6508,Z2222,Z2222⟩,⟨(R u49 Z2895 49),(R Z7651 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,(R Z4792 u84 84),Z558,Z558⟩,⟨(R u29 Z1471 29),(R Z5626 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),Z6817,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3208,(R (R Z7799 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z928,(R Z5266 u96 96),Z928,Z928⟩,⟨Z1750,(R (R Z5776 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1191,Z1191⟩,⟨(R Z2002 u40 40),Z6216,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2784,(R (R Z7523 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4503 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1364,Z5526,Z1364,Z1364⟩,⟨Z2244,(R (R Z6608 u40 40) u104 104),Z2244,Z2244⟩,⟨Z2990,(R Z7671 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z4823 u60 60) u124 124),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1500,(R Z5661 u96 96),Z1500,Z1500⟩,⟨(R Z2456 u40 40),Z6838,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3263,Z7834,Z3263,Z3263⟩⟩,⟨⟨(R Z984 u84 84),(R Z5313 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1801,(R (R Z5815 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u49 Z2591 49),(R (R Z7219 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R Z5336 u84 84),Z1006,Z1006⟩,⟨Z1848,(R (R Z5863 u60 60) u124 124),Z1848,Z1848⟩,⟨(R Z2654 u60 60),(R Z7320 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1212,(R (R Z5440 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2173,Z6376,Z2173,Z2173⟩,⟨(R Z2834 u103 103),(R Z7574 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4668,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R (R Z5556 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z6736 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R (R Z7707 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4902 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5731 u96 96) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6952,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5361 u84 84),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5988,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7351,Z2731,Z2731⟩⟩,⟨⟨Z283,Z4239,Z283,Z283⟩,⟨(R u93 Z1286 93),Z5469,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z6456 u88 88),Z2199,Z2199⟩,⟨(R Z2861 u40 40),Z7622,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z512,(R Z4768 u84 84),Z512,Z512⟩,⟨Z1424,(R (R Z5585 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R Z7747 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5234,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5749 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7064,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R Z5385 u84 84),Z1148,Z1148⟩,⟨Z1968,Z6120,Z1968,Z1968⟩,⟨Z2771,Z7500,Z2771,Z2771⟩⟩,⟨⟨Z320,(R (R (R Z4304 u60 60) u84 84) u124 124),Z320,Z320⟩,⟨Z1345,(R (R Z5507 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2230,Z6528,Z2230,Z2230⟩,⟨Z2942,(R Z7658 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z4799,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5638,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2396 45),(R Z6822 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3228,(R (R Z7805 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R Z933 u84 84),Z5284,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1759,Z5785,Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3542⟩⟩,⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨(R Z1195 u88 88),(R Z5413 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2790,(R (R Z7541 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z352 u103 103),(R Z4532 u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R (R Z5534 u96 96) u103 103),Z1370,Z1370⟩,⟨(R u12 Z2255 12),(R (R Z6620 u40 40) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2995 u124 124),(R Z7677 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4838 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),Z5694,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6848 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3268⟩,⟨⟨Z990,(R Z5317 u84 84),Z990,Z990⟩,⟨(R Z1814 u103 103),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7237 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,(R Z5322 u84 84),Z995,Z995⟩,⟨Z1821,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7243,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1200,Z5418,Z1200,Z1200⟩,⟨Z2136,Z6280,Z2136,Z2136⟩,⟨Z2803,Z7546,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z361 16),(R Z4552 u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1383,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1383,Z1383⟩,⟨Z2279,Z6636,Z2279,Z2279⟩,⟨Z3011,Z7688,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z585 12),(R Z4855 u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),(R Z5708 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R (R Z6860 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,(R (R Z5341 u84 84) u96 96),Z1065,Z1065⟩,⟨Z1859,Z5868,Z1859,Z1859⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7334 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,(R (R Z5456 u96 96) u103 103),Z1217,Z1217⟩,⟨Z2180,Z6396,Z2180,Z2180⟩,⟨(R Z2839 u103 103),Z7585,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4700 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6753,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u124 124),Z7712,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z5200 u84 84) u103 103),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1593 93),(R Z5738 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6987,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5369 u84 84) u96 96),Z1127,Z1127⟩,⟨Z1930,Z6008,Z1930,Z1930⟩,⟨Z2749,(R (R Z7371 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z288 78),Z4252,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1304,(R (R Z5478 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2212,(R Z6476 u88 88),Z2212,Z2212⟩,⟨Z2877,(R Z7637 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z538,(R (R Z4781 u60 60) u124 124),Z538,Z538⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5604 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2361 109),Z6800,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3182,(R (R Z7772 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z894,(R (R Z5255 u60 60) u124 124),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5760,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7095 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,(R Z5398 u84 84),Z1158,Z1158⟩,⟨(R Z1973 u104 104),Z6164,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2776,(R Z7511 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z329,(R (R Z4359 u60 60) u124 124),Z329,Z329⟩,⟨Z1354,Z5516,Z1354,Z1354⟩,⟨Z2237,(R (R Z6572 u40 40) u104 104),Z2237,Z2237⟩,⟨Z2965,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4810 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6829,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,(R (R Z7811 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z959,Z5299,Z959,Z959⟩,⟨Z1765,(R (R Z5804 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z7156,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5328 u84 84),Z999,Z999⟩,⟨Z1828,(R (R Z5844 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2644,(R (R Z7265 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R Z189 u76 76),Z3876,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1205,Z5425,Z1205,Z1205⟩,⟨Z2156,(R Z6356 u88 88),Z2156,Z2156⟩,⟨Z2815,Z7556,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z370 16),Z4584,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1390,(R Z5543 u103 103),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u124 124),Z6660,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),(R (R Z7697 u40 40) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4865 u60 60) u124 124),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,(R Z5716 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6872,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z5348 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),(R (R Z5872 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7341 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z4048,Z270,Z270⟩,⟨Z1221,(R Z5460 u96 96),Z1221,Z1221⟩,⟨Z2185,Z6416,Z2185,Z2185⟩,⟨Z2845,(R (R Z7606 u40 40) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z491 78),Z4715,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1413,Z5571,Z1413,Z1413⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6767 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3105,Z7732,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z5211 u96 96),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u16 Z1623 16),(R Z5742 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),(R (R Z7015 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R Z5373 u84 84),Z1139,Z1139⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨Z2757,(R (R Z7375 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4273 u84 84),Z292,Z292⟩,⟨Z1322,(R (R Z5496 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2219,Z6496,Z2219,Z2219⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7642 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z555,(R Z4787 u84 84),Z555,Z555⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),Z5616,(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6810 u40 40) u104 104),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3201,Z7796,Z3201,Z3201⟩⟩,⟨⟨Z908,(R Z5262 u96 96),Z908,Z908⟩,⟨Z1736,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1173,(R Z5403 u84 84),Z1173,Z1173⟩,⟨(R Z1998 u40 40),Z6196,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2781,Z7516,Z2781,Z2781⟩⟩,⟨⟨Z340,Z4455,Z340,Z340⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R Z2970 u60 60),(R Z7668 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4815 u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R Z5657 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6833,Z2435,Z2435⟩,⟨Z3259,(R (R Z7817 u40 40) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z980,Z5309,Z980,Z980⟩,⟨Z1791,Z5810,Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z7185,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z5333 u84 84),Z1003,Z1003⟩,⟨Z1838,(R (R Z5857 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2651,Z7309,Z2651,Z2651⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3880,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1209,Z5433,Z1209,Z1209⟩,⟨Z2164,(R (R Z6369 u40 40) u104 104),Z2164,Z2164⟩,⟨Z2822,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4659,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,Z5549,Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z6723 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z7703,Z3038,Z3038⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4895 u60 60) u124 124),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1557 29),(R (R Z5728 u96 96) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6921,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5357 u84 84),Z1095,Z1095⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7346,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4220,Z277,Z277⟩,⟨Z1227,(R Z5465 u103 103),Z1227,Z1227⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z2853,Z7612,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4726 u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1418,Z5580,Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6773,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7743 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1628,(R Z5746 u96 96),Z1628,Z1628⟩,⟨(R u49 Z2523 49),(R Z7056 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨(R Z1144 u88 88),(R Z5380 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R (R Z6072 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2764,(R (R Z7493 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z308,(R Z4297 u84 84),Z308,Z308⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨Z2223,Z6512,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4794 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5627 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R Z6818 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R (R Z7801 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5274 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,Z5778,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R Z5410 u84 84),Z1192,Z1192⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨Z2785,(R (R Z7531 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4504 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1367,Z5527,Z1367,Z1367⟩,⟨(R u12 Z2246 12),(R (R Z6612 u40 40) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2991,(R Z7672 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4825,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1501 29),(R Z5662 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,(R (R Z6840 u40 40) u104 104),Z2467,Z2467⟩,Z3264⟩,⟨⟨(R Z985 u84 84),(R Z5314 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,(R Z5818 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2602 113),(R Z7227 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1007,Z1007⟩,⟨Z1852,Z5864,Z1852,Z1852⟩,⟨Z2660,(R (R Z7324 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,Z5441,Z1213,Z1213⟩,⟨Z2175,Z6380,Z2175,Z2175⟩,⟨Z2835,(R Z7577 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4683 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5558,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R (R Z6740 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R (R Z7708 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5193 u84 84),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1569 29),(R Z5733 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R Z6971 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R (R Z5364 u84 84) u96 96),Z1109,Z1109⟩,⟨(R u109 Z1906 109),Z5992,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z7354 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4242 u60 60) u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u93 Z1287 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2203,(R Z6460 u88 88),Z2203,Z2203⟩,⟨(R Z2864 u40 40),Z7631,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u12 Z518 12),Z4772,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1425 12),Z5586,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2357 109),(R Z6794 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3169,Z7754,Z3169,Z3169⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z7066,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1149,Z1149⟩,⟨Z1969,(R Z6124 u88 88),Z1969,Z1969⟩,⟨Z2772,(R Z7501 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z321,(R Z4308 u84 84),Z321,Z321⟩,⟨Z1347,Z5509,Z1347,Z1347⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨Z2946,(R Z7659 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),Z4800,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),(R Z6823 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3229,(R (R Z7807 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z934,(R Z5288 u103 103),Z934,Z934⟩,⟨Z1760,(R (R Z5786 u60 60) u124 124),Z1760,Z1760⟩,⟨Z2574,(R (R Z7147 u40 40) u104 104),Z2574,Z2574⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3856,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1196 u88 88),(R Z5414 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2795,(R (R Z7542 u40 40) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z353,(R Z4534 u96 96),Z353,Z353⟩,⟨Z1374,(R Z5535 u96 96),Z1374,Z1374⟩,⟨(R u12 Z2257 12),(R (R Z6624 u40 40) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2996 u124 124),(R Z7681 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4846 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1507 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),(R (R Z6856 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3272⟩,⟨⟨Z991,(R Z5318 u84 84),Z991,Z991⟩,⟨Z1815,(R Z5826 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7238,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z996,(R Z5323 u84 84),Z996,Z996⟩,⟨Z1822,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7245,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z3873,Z174,Z174⟩,⟨Z1202,Z5419,Z1202,Z1202⟩,⟨Z2150,Z6284,Z2150,Z2150⟩,⟨Z2807,Z7547,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z364 16),Z4556,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1384,(R Z5540 u96 96),Z1384,Z1384⟩,⟨(R Z2289 u124 124),Z6644,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3015,(R (R Z7689 u40 40) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z589 12),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5709 u96 96) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2492 49),(R (R Z6861 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z5342 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R (R Z5869 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z7335 u40 40) u88 88) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4038 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1218,(R Z5457 u96 96),Z1218,Z1218⟩,⟨Z2182,(R Z6404 u88 88),Z2182,Z2182⟩,⟨Z2840,(R (R Z7589 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4709 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,(R Z5564 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z6756 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),Z7715,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z5204 u84 84),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1594 93),(R Z5739 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1128,Z1128⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨Z2750,(R (R Z7372 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z289,(R Z4253 u84 84),Z289,Z289⟩,⟨Z1307,(R Z5483 u103 103),Z1307,Z1307⟩,⟨Z2214,(R Z6480 u88 88),Z2214,Z2214⟩,⟨(R Z2888 u88 88),(R Z7638 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z550,(R Z4784 u84 84),Z550,Z550⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6805,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3183,(R (R Z7773 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z905,(R Z5259 u96 96),Z905,Z905⟩,⟨Z1723,(R Z5762 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z5399 u84 84),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6180,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,Z7513,Z2777,Z2777⟩⟩,⟨⟨Z331,Z4396,Z331,Z331⟩,⟨Z1355,(R (R Z5518 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,⟨(R Z2967 u60 60),(R (R (R Z7664 u40 40) u88 88) u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4811,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1490 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6830,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,(R (R Z7813 u40 40) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z960,(R (R Z5300 u60 60) u124 124),Z960,Z960⟩,⟨Z1770,Z5807,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z7176 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,(R (R Z5329 u84 84) u96 96),Z1000,Z1000⟩,⟨Z1832,(R (R Z5847 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2647,(R (R Z7266 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z190 u84 84),Z3877,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1206,Z5426,Z1206,Z1206⟩,⟨Z2157,Z6360,Z2157,Z2157⟩,⟨Z2817,Z7565,Z2817,Z2817⟩⟩,⟨⟨Z380,(R (R Z4611 u60 60) u124 124),Z380,Z380⟩,⟨Z1391,Z5544,Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u124 124),Z6676,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z7698,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4880 u60 60) u103 103) u124 124),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6873,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),(R (R Z5922 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2687 49),(R Z7342 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4196,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1222,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1222,Z1222⟩,⟨Z2186,(R (R Z6420 u40 40) u104 104),Z2186,Z2186⟩,⟨Z2847,(R (R Z7608 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4722 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,(R (R Z5574 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7733 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5218,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1624,(R Z5743 u96 96),Z1624,Z1624⟩,⟨(R u113 Z2519 113),Z7017,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5374 u84 84) u103 103),Z1140,Z1140⟩,⟨(R Z1945 u40 40),Z6048,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2760,(R (R Z7376 u40 40) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u78 Z293 78),(R Z4277 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1323,Z5499,Z1323,Z1323⟩,⟨Z2220,Z6500,Z2220,Z2220⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z556,(R (R Z4788 u84 84) u96 96),Z556,Z556⟩,⟨(R u29 Z1469 29),Z5620,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6811,Z2382,Z2382⟩,⟨Z3206,(R (R Z7797 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z926,(R Z5264 u96 96),Z926,Z926⟩,⟨Z1737,(R Z5767 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z7111 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R Z5404 u84 84),Z1186,Z1186⟩,⟨(R Z1999 u40 40),Z6200,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2782,Z7517,Z2782,Z2782⟩⟩,⟨⟨Z343,(R (R Z4459 u60 60) u124 124),Z343,Z343⟩,⟨Z1359,Z5523,Z1359,Z1359⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,⟨(R Z2972 u60 60),(R Z7669 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4819,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),(R Z5658 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2445 16),Z6834,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3260,Z7831,Z3260,Z3260⟩⟩,⟨⟨Z981,(R (R Z5310 u60 60) u124 124),Z981,Z981⟩,⟨Z1799,(R (R Z5811 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z7204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z5334 u84 84),Z1004,Z1004⟩,⟨Z1846,(R (R Z5860 u60 60) u124 124),Z1846,Z1846⟩,⟨(R Z2652 u60 60),(R (R Z7312 u40 40) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1210,Z5437,Z1210,Z1210⟩,⟨Z2166,(R (R Z6371 u40 40) u104 104),Z2166,Z2166⟩,⟨Z2828,(R Z7571 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4663 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5550,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z6734,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R (R Z7705 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z724,(R (R Z4898 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6948,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R Z5358 u84 84),Z1098,Z1098⟩,⟨(R u45 Z1873 45),Z5980,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z7347,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4224 u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1255 29),Z5466,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨Z2855,Z7614,Z2855,Z2855⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4727 u60 60) u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u12 Z1419 12),(R (R Z5581 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2335 45),Z6776,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7744 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5231,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z7059,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5381 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨Z2768,Z7494,Z2768,Z2768⟩⟩,⟨⟨Z309,(R (R (R Z4302 u60 60) u84 84) u124 124),Z309,Z309⟩,⟨Z1336,(R (R Z5503 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2224,Z6520,Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R Z7653 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4796 u60 60) u84 84) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),(R Z6819 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,(R (R Z7803 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z931 u84 84),(R Z5277 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R (R Z5780 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7138,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R Z5411 u84 84),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6228,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,(R (R Z7539 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z350 u103 103),(R Z4520 u96 96),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1368,(R (R Z5529 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u12 Z2249 12),(R (R Z6613 u40 40) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2993 u124 124),(R Z7674 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4827 u96 96),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,Z6843,Z2473,Z2473⟩,Z3266⟩,⟨⟨(R Z986 u84 84),(R Z5315 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5338 u84 84),Z1008,Z1008⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨Z2666,Z7326,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1214,Z5444,Z1214,Z1214⟩,⟨Z2176,Z6384,Z2176,Z2176⟩,⟨(R Z2836 u103 103),Z7579,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4684 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z5559 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R Z7709 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5194 u84 84),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5734 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z5996,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z7357,Z2742,Z2742⟩⟩,⟨⟨Z285,(R (R Z4243 u60 60) u124 124),Z285,Z285⟩,⟨(R u93 Z1292 93),Z5471,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2207,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2207,Z2207⟩,⟨Z2867,(R Z7634 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z519 12),(R Z4773 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1427 12),Z5593,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2358 109),Z6795,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,(R (R Z7769 u40 40) u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5244 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z7082,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1153,(R Z5388 u84 84),Z1153,Z1153⟩,⟨Z1970,Z6128,Z1970,Z1970⟩,⟨Z2773,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z323,(R Z4328 u96 96),Z323,Z323⟩,⟨Z1348,Z5511,Z1348,Z1348⟩,⟨Z2233,(R (R Z6540 u40 40) u104 104),Z2233,Z2233⟩,⟨Z2952,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4802 u96 96),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1485 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z6825 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3232,(R (R Z7808 u40 40) u104 104),Z3232,Z3232⟩⟩,⟨⟨Z936,(R (R (R Z5289 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨Z1761,(R (R Z5787 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2575,(R (R Z7148 u40 40) u104 104),Z2575,Z2575⟩,Z3546⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3857,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1197 u88 88),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z6256,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,(R (R Z7543 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z354,(R (R (R Z4542 u60 60) u96 96) u124 124),Z354,Z354⟩,⟨Z1375,(R Z5536 u96 96),Z1375,Z1375⟩,⟨Z2269,(R (R Z6625 u40 40) u104 104),Z2269,Z2269⟩,⟨Z2997,(R Z7684 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4851 u96 96) u103 103),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6857 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3273⟩,⟨⟨Z992,(R (R Z5319 u84 84) u103 103),Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z7239,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26026 ok26026)
