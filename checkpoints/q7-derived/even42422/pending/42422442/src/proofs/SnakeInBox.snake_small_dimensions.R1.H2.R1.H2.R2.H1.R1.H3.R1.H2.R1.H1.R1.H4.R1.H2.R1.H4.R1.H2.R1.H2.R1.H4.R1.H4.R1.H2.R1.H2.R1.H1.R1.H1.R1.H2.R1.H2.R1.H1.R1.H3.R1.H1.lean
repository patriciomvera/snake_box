import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s11977 : Store4 := (node (node (node (node (node (lf 57349) (lf 1504262754990112838) (lf 3195173) (lf 1130538756333289492)) (node (lf 1286299) (lf 6241755165) (lf 3375485) (lf 135247849717787)) (node (lf 134702591025317) (lf 1892455) (lf 112161729380396) (lf 1153011673150914596)) (node (lf 4228243487) (lf 2023543) (lf 117660629778496) (lf 4228243487))) (node (node (lf 13355901063) (lf 16443416725) (lf 3178809) (lf 137999849750566)) (node (lf 125356406571173) (lf 8523604055) (lf 7527046286976412385308) (lf 1108015261108060268)) (node (lf 9076653869361651925158) (lf 16040911015) (lf 100067235512366) (lf 8781623065464292442182)) (node (lf 106115624304824) (lf 114852675792889672658288700) (lf 139651667968076) (lf 106115624304824))) (node (node (lf 1543675923) (lf 53332287348821) (lf 3457357) (lf 138001997414448)) (node (lf 128654538801323) (lf 141302345490649) (lf 109961632350236) (lf 118753161773064)) (node (lf 1548443) (lf 15906726091) (lf 138550143057966) (lf 1548443)) (node (lf 1035945575462789254) (lf 9445881521099197104318) (lf 1835104) (lf 1035945575462789254))) (node (node (lf 14429642899) (lf 2056413) (lf 3408225) (lf 1130538758749208632)) (node (lf 1369129474381430828) (lf 7315726437) (lf 95668115193886) (lf 738671708118220820)) (node (lf 8389107757) (lf 139654017663150) (lf 105565330604086) (lf 8389107757)) (node (lf 127557845983430) (lf 3449251) (lf 118757658394632) (lf 127557845983430)))) (node (node (node (lf 2483101701) (lf 5839167571) (lf 3309863) (lf 1130531059885998102)) (node (lf 990895282651873428) (lf 16980386013) (lf 3473789) (lf 1130538760896692312)) (node (lf 9002857885867424759956) (lf 7047274535) (lf 116559775957036) (lf 972868784883367974)) (node (lf 12953575599) (lf 1144050111280365750) (lf 138551351017536) (lf 12953575599))) (node (node (lf 1188989884648439812) (lf 65426915254343) (lf 3391803) (lf 137999850012710)) (node (lf 1324114369164140550) (lf 15101321431) (lf 6715398554930970476572) (lf 1130538762775740532)) (node (lf 171528109367350) (lf 9076870068535266164902) (lf 105564793733166) (lf 1071975465952673872)) (node (lf 140750441922744) (lf 9445872513900345000124) (lf 1736788) (lf 140750441922744))) (node (node (lf 10537312403) (lf 123709622509781) (lf 3391829) (lf 138003205521456)) (node (lf 11068532865973856059428) (lf 140752589668572) (lf 116558702215196) (lf 1062958370958917640)) (node (lf 2056383) (lf 13429720636300764741676) (lf 109963242962996) (lf 2056383)) (node (lf 57729796874311) (lf 70927023841345) (lf 139654889193596) (lf 57729796874311))) (node (node (lf 12282159239) (lf 1826971) (lf 3178857) (lf 1130531063107223622)) (node (lf 3691421747) (lf 7315693605) (lf 112160789856286) (lf 9076843001849941131286)) (node (lf 12953559197) (lf 7986913395) (lf 116560447045686) (lf 12953559197)) (node (lf 1679437) (lf 3178761) (lf 130852286480392) (lf 1679437)))) (node (node (node (lf 2617319431) (lf 1744981) (lf 3178801) (lf 747687708499165220)) (node (lf 4362330141) (lf 14832803997) (lf 3408255) (lf 1130534363923857512)) (node (lf 30239992635415) (lf 7986798631) (lf 9298122878036193493036) (lf 135247849717808)) (node (lf 17114325167) (lf 9372058511608756486326) (lf 138551887888456) (lf 17114325167))) (node (node (lf 1417373) (lf 103367511432038939215151174) (lf 3375425) (lf 1062940781927301158)) (node (lf 15637880999) (lf 17114587295) (lf 95667980976156) (lf 891795194289242120)) (node (lf 12953526453) (lf 1621353597059760200) (lf 116559910174766) (lf 12953526453)) (node (lf 15302492360) (lf 70927023792239) (lf 9372081013107238862932) (lf 15302492360))) (node (node (lf 14295474325) (lf 14564384969) (lf 3490135) (lf 138004682096688)) (node (lf 26941189349415) (lf 1594336947366314084) (lf 9371909845535072895004) (lf 127550328799240)) (node (lf 2056363) (lf 1135037413930598604) (lf 9371900851529957670964) (lf 2056363)) (node (lf 57729259986953) (lf 141304359002337) (lf 137998775795720) (lf 57729259986953))) (node (node (lf 14564139157) (lf 9224371956932425629850) (lf 3342697) (lf 1130537660177088582)) (node (lf 29140480991253) (lf 1908965) (lf 138549069316126) (lf 891802891542118436)) (node (lf 16980091053) (lf 9224480056519836713138) (lf 1490998) (lf 16980091053)) (node (lf 1810637) (lf 3293449) (lf 138005219033096) (lf 1810637)))) (node (node (node (lf 4765048839) (lf 14564368595) (lf 3424565) (lf 972867689868099620)) (node (lf 158336117375006) (lf 6510338135) (lf 3539327) (lf 1071986464089030764)) (node (lf 135802102669479) (lf 15638257863) (lf 139649520484396) (lf 1071965570347958342)) (node (lf 4362543153) (lf 2089211) (lf 9371900864724097204300) (lf 4362543153))) (node (node (lf 1302663) (lf 135804116066455) (lf 3547567) (lf 1130537658029604902)) (node (lf 15570763942) (lf 6510288977) (lf 7822239228152575868956) (lf 891803990382395400)) (node (lf 516123) (lf 128108541542600) (lf 9298122879135705120814) (lf 516123)) (node (lf 12027736550504451858438) (lf 115457101795695841518534718) (lf 139652339056726) (lf 12027736550504451858438))) (node (node (lf 47832447049751) (lf 680011) (lf 3490139) (lf 138005219033136)) (node (lf 16040452267) (lf 1990887) (lf 139648446742556) (lf 1044953867785797640)) (node (lf 4362575917) (lf 8523735087) (lf 138550545711156) (lf 4362575917)) (node (lf 57730333745161) (lf 1157564759124213952) (lf 108862053597192) (lf 57730333745161))) (node (node (lf 14497022100) (lf 8389402717) (lf 3252619) (lf 129752774836304)) (node (lf 64324987297813) (lf 15906676901) (lf 100067101294636) (lf 1062939679261327396)) (node (lf 4362592303) (lf 1135041812513980596) (lf 7822338327135587500096) (lf 4362592303)) (node (lf 7449747527) (lf 3277079) (lf 1130494775867523092) (lf 7449747527))))) (node (node (node (node (lf 1161938600137375748) (lf 5436448841) (lf 3227941) (lf 1153059503249293332)) (node (lf 1302683) (lf 8389369885) (lf 3391869) (lf 140754333728848)) (node (lf 134702591025301) (lf 7449944167) (lf 9298077842039919706156) (lf 9076843009546522525732)) (node (lf 8523341871) (lf 65428660084791) (lf 9371909865326282195008) (lf 8523341871))) (node (node (lf 13356032135) (lf 9003002018649834406036) (lf 3211577) (lf 891803996086911014)) (node (lf 1368103) (lf 1040479) (lf 7895981168451274506268) (lf 1130537662861443182)) (node (lf 1515577) (lf 16577781959) (lf 9297978763947629002798) (lf 9076870049835984470086)) (node (lf 1153027620231151800) (lf 114852675792889672121417788) (lf 9372081008709192351820) (lf 1153027620231151800))) (node (node (lf 10134659219) (lf 48934106603593) (lf 3408207) (lf 10402529328)) (node (lf 1417261) (lf 1153045214564942040) (lf 7896125283639350624284) (lf 108857020432392)) (node (lf 2056381) (lf 16040943787) (lf 139649654702126) (lf 2056381)) (node (lf 126458200121478) (lf 9408965512754617893054) (lf 139653010145376) (lf 126458200121478))) (node (node (lf 10671546503) (lf 1810587) (lf 3490145) (lf 1153059505665212472)) (node (lf 167129056133164) (lf 7852597349) (lf 98966650126366) (lf 9076843000750429503508)) (node (lf 8389107741) (lf 139654017630382) (lf 109963377180726) (lf 8389107741)) (node (lf 630859) (lf 3482023) (lf 138003205521416) (lf 630859)))) (node (node (node (lf 2483200005) (lf 14430150867) (lf 3326247) (lf 1062934734277804054)) (node (lf 1302559) (lf 15101304989) (lf 3506557) (lf 1153059507812696152)) (node (lf 1499191) (lf 7449927751) (lf 9371900847131911159852) (lf 108857020432432)) (node (lf 12953575583) (lf 1144050111280234678) (lf 139650862661696) (lf 12953575583))) (node (node (lf 145140366778374) (lf 48934106488855) (lf 3506491) (lf 1130522264866586662)) (node (lf 12282355879) (lf 17114603743) (lf 7379481341585722294300) (lf 1153059509691744372)) (node (lf 12416639157) (lf 1908841) (lf 109962840309806) (lf 8781695132953935151192)) (node (lf 140750441906360) (lf 9445872513899808129212) (lf 139652204838996) (lf 140750441906360))) (node (node (lf 12147925139) (lf 14564384981) (lf 3424597) (lf 138004279394352)) (node (lf 15906218149) (lf 140752589668568) (lf 9371900838335818137628) (lf 1071965570347876360)) (node (lf 1466523) (lf 139104127639725) (lf 112162266251316) (lf 1466523)) (node (lf 44535120453641) (lf 70927023611969) (lf 139654889193596) (lf 44535120453641))) (node (node (lf 14429642887) (lf 1728667) (lf 3211625) (lf 1062958374113345606)) (node (lf 12148170899) (lf 7852564517) (lf 117658348077086) (lf 747687703466000420)) (node (lf 16980123837) (lf 16577896691) (lf 117659958689846) (lf 16980123837)) (node (lf 12249124504285802504266) (lf 3211529) (lf 138004682096648) (lf 12249124504285802504266)))) (node (node (node (lf 4764803079) (lf 12544200349672429731860) (lf 3244337) (lf 90170355744804)) (node (lf 6509813789) (lf 16980353229) (lf 3441023) (lf 1099005862830047336)) (node (lf 65424633159703) (lf 6912794663) (lf 9371909854331165917228) (lf 972886377069412422)) (node (lf 17114325151) (lf 1024123) (lf 139651399532616) (lf 17114325151))) (node (node (lf 1679517) (lf 103367511432038939215151126) (lf 3408193) (lf 1071947981182058534)) (node (lf 15637880997) (lf 1843297) (lf 7527082315773431414812) (lf 891802890870751240)) (node (lf 12953526453) (lf 197919140266056) (lf 9298113871936450363438) (lf 12953526453)) (node (lf 15302557896) (lf 115457138711704186634747998) (lf 123159664394326) (lf 15302557896))) (node (node (lf 14295670933) (lf 15101272277) (lf 3277145) (lf 134150821412912)) (node (lf 34637904994343) (lf 1892581) (lf 123155772080156) (lf 129749620490248)) (node (lf 2056347) (lf 1067481769849749676) (lf 117659824472116) (lf 2056347)) (node (lf 57730333810761) (lf 141304224555201) (lf 91269867290632) (lf 57730333810761))) (node (node (lf 12349259924) (lf 1810525) (lf 3195245) (lf 1130538759688732742)) (node (lf 31339638464533) (lf 15638241445) (lf 95669054717996) (lf 7969885242734605287460)) (node (lf 16980091037) (lf 68727329169461) (lf 138550679928886) (lf 16980091037)) (node (lf 1941709) (lf 3326217) (lf 140747891277832) (lf 1941709)))) (node (node (node (lf 1237127) (lf 16443449557) (lf 3424567) (lf 1044925283906158628)) (node (lf 1351717) (lf 794719) (lf 3342721) (lf 1130534364192292972)) (node (lf 135802102669463) (lf 15638257831) (lf 9372080991117006307372) (lf 1107994367903793222)) (node (lf 70922862534705) (lf 2056435) (lf 9371909871923351961676) (lf 70922862534705))) (node (node (lf 1433735) (lf 8191327264458147414166) (lf 3162439) (lf 1153012774474874918)) (node (lf 15570763940) (lf 8657838169) (lf 100066027552796) (lf 91264834125832)) (node (lf 94905178124558540946620442) (lf 1925227) (lf 9371909855430677545006) (lf 94905178124558540946620442)) (node (lf 127008023060679) (lf 141304358953199) (lf 138552827412566) (lf 127008023060679))) (node (node (lf 10256777044238822162438) (lf 104576584825608356753915930) (lf 3539291) (lf 140754333728816)) (node (lf 16040452263) (lf 1990891) (lf 138548935098396) (lf 1062968266563715080)) (node (lf 8389140541) (lf 139654017663206) (lf 139650057355316) (lf 8389140541)) (node (lf 14564270279) (lf 141304291655872) (lf 138001997414408) (lf 14564270279))) (node (node (lf 1269787) (lf 6510321693) (lf 3449251) (lf 130852286480464)) (node (lf 93091568025198314593337364) (lf 2007269) (lf 105564659515436) (lf 1071946878650286116)) (node (lf 8523358271) (lf 1135041812513849524) (lf 112163071557696) (lf 8523358271)) (node (lf 7449698375) (lf 3490077) (lf 137998641790996) (lf 7449698375))))) (node (node (node (node (lf 1196166) (lf 6510223437) (lf 3162407) (lf 85222217875478)) (node (lf 1269907) (lf 15101305045) (lf 3416479) (lf 1130531064315183192)) (node (lf 6936804533563976614036) (lf 7986815079) (lf 9371864818334892130348) (lf 891803991053746214)) (node (lf 8523341855) (lf 69826975031351) (lf 1572928) (lf 8523341855))) (node (node (lf 145136138895364) (lf 1761367) (lf 3309881) (lf 1130512369261789222)) (node (lf 1324114369164197927) (lf 778271) (lf 94568469331996) (lf 1130538762373087342)) (node (lf 35737953558581) (lf 16577781927) (lf 7822284274044454305838) (lf 1044953867785797712)) (node (lf 1153027620231151800) (lf 141304224719085) (lf 117661971955796) (lf 1153027620231151800))) (node (node (lf 7748434236364146507923) (lf 53332287348809) (lf 3457359) (lf 16844980272)) (node (lf 59926672416811) (lf 123709958095064) (lf 112160655638556) (lf 972886377069330440)) (node (lf 1564851) (lf 1941613) (lf 100067638165556) (lf 1564851)) (node (lf 1646665) (lf 2105473) (lf 2064508) (lf 1646665))) (node (node (lf 12282224791) (lf 1827027) (lf 3514795) (lf 108862053679174)) (node (lf 167130062790702) (lf 7047258149) (lf 105563719991326) (lf 738672807629848598)) (node (lf 12953559221) (lf 1144045712696983726) (lf 112162400469046) (lf 12953559221)) (node (lf 614411) (lf 3514795) (lf 138004279394312) (lf 614411)))) (node (node (node (lf 1105927) (lf 14295916691) (lf 3457325) (lf 1071941933532561430)) (node (lf 10551960982613777399830) (lf 14832804045) (lf 3359103) (lf 1062977065811017832)) (node (lf 31339772698647) (lf 7449927719) (lf 117659287601196) (lf 972886377069330480)) (node (lf 17114341567) (lf 1112522164304265398) (lf 116561655005256) (lf 17114341567))) (node (node (lf 145140366778372) (lf 47834326425623) (lf 3522875) (lf 1044926383417786406)) (node (lf 1035927981531652230) (lf 15101321375) (lf 7895990175650529263644) (lf 1153059509825962102)) (node (lf 12953526455) (lf 197919140266084) (lf 109962840309806) (lf 9076897090125446414440)) (node (lf 14295867593) (lf 9335178535360133824700) (lf 138552693194836) (lf 14295867593))) (node (node (lf 14295408787) (lf 123709622509769) (lf 3359063) (lf 138004547862576)) (node (lf 1062952877763674276) (lf 140752589652184) (lf 117658213859356) (lf 1107994367903711240)) (node (lf 2056371) (lf 139104127590573) (lf 9371864822732938641460) (lf 2056371)) (node (lf 57730333745223) (lf 70926889394241) (lf 130852286586990) (lf 57730333745223))) (node (node (lf 12416376981) (lf 2056395) (lf 3228009) (lf 1071965573368102982)) (node (lf 1089971177462849682) (lf 15906709733) (lf 123155906297886) (lf 90165322580004)) (node (lf 12685058205) (lf 16577880275) (lf 117659958689846) (lf 12685058205)) (node (lf 1679563) (lf 3227913) (lf 138005084798984) (lf 1679563)))) (node (node (node (lf 2617434119) (lf 102762974726248130400632852) (lf 3309873) (lf 891802896575283236)) (node (lf 6510092319) (lf 16980353181) (lf 3473791) (lf 1130538761970434152)) (node (lf 93696104730989123407855654) (lf 16040927463) (lf 1409068) (lf 1044943972181082182)) (node (lf 1581121) (lf 1040507) (lf 116561923440716) (lf 1581121))) (node (node (lf 1679533) (lf 135804250415303) (lf 3506497) (lf 1130534359494672422)) (node (lf 12349391012) (lf 6510321745) (lf 98966515908636) (lf 90165322481672)) (node (lf 1515701) (lf 197919140249672) (lf 117659421818926) (lf 1515701)) (node (lf 15302557900) (lf 115457138711704186634616894) (lf 1753174) (lf 15302557900))) (node (node (lf 1237015) (lf 14564368585) (lf 3359067) (lf 138005084799024)) (node (lf 61026184060967) (lf 1990885) (lf 1277980) (lf 130849266335752)) (node (lf 9224227824150015983770) (lf 1957999) (lf 9371909858729212428340) (lf 9224227824150015983770)) (node (lf 48933703852041) (lf 141304291885280) (lf 137999849668616) (lf 48933703852041))) (node (node (lf 14496743572) (lf 6510321749) (lf 3285391) (lf 1153059506604736582)) (node (lf 64325255864357) (lf 16443613413) (lf 98967589650476) (lf 972867685371740196)) (node (lf 9298023808193998979228) (lf 139104664330421) (lf 138550679928886) (lf 9298023808193998979228)) (node (lf 5436432455) (lf 3490059) (lf 140754333728776) (lf 5436432455)))) (node (node (node (lf 1368199) (lf 14564368533) (lf 3473719) (lf 1098968479434702884)) (node (lf 1315106069726666756) (lf 8523620447) (lf 86871887822876) (lf 1099008061853302892)) (node (lf 135801968320663) (lf 16577847527) (lf 98967723868206) (lf 8560262136579375169606)) (node (lf 8657575985) (lf 2056427) (lf 1671244) (lf 8657575985))) (node (node (lf 1433759) (lf 9076798002144061571222) (lf 3293511) (lf 1153059504457252902)) (node (lf 3154485291) (lf 8657838161) (lf 105563585773596) (lf 108856349163528)) (node (lf 1564861) (lf 7449976939) (lf 1425454) (lf 1564861)) (node (lf 117661167575174) (lf 9445881521099734106334) (lf 139652339056726) (lf 117661167575174))) (node (node (lf 10671546515) (lf 1827037) (lf 3318163) (lf 1130531062167699512)) (node (lf 1071961176664260774) (lf 133056612319460) (lf 139648446742556) (lf 1071975465952673800)) (node (lf 4094074925) (lf 1144045712696983726) (lf 9372080995515052818484) (lf 4094074925)) (node (lf 15638012103) (lf 3195139) (lf 10402529288) (lf 15638012103))) (node (node (lf 237595) (lf 8389369941) (lf 3187075) (lf 138004682096720)) (node (lf 103916265447573) (lf 16443547813) (lf 109962706092076) (lf 1098968476817162276)) (node (lf 4228309039) (lf 1103514964915290292) (lf 116561118134336) (lf 4228309039)) (node (lf 12322920488879407054918) (lf 3490079) (lf 1130531059751780372) (lf 12322920488879407054918))))) (node (node (node (node (lf 1409359877) (lf 6510223433) (lf 3211559) (lf 137998776008726)) (node (lf 10478164998020038606868) (lf 15101305037) (lf 3441021) (lf 1062968269717995608)) (node (lf 9002857885867424759972) (lf 7047274567) (lf 116559775957036) (lf 7969885243834116915238)) (node (lf 12953575607) (lf 1144050111280365782) (lf 139650862661696) (lf 12953575607))) (node (node (lf 1188989884648439812) (lf 48934106587207) (lf 3359035) (lf 91269867634726)) (node (lf 1324114368627269638) (lf 8523603999) (lf 94568469331996) (lf 1153059509289091182)) (node (lf 171527639580724) (lf 15503777959) (lf 105564793733166) (lf 1062968266563715152)) (node (lf 140750441922748) (lf 141304224653533) (lf 117661971955796) (lf 140750441922748))) (node (node (lf 46732801187861) (lf 1549291054346960968) (lf 3539279) (lf 118757658394672)) (node (lf 59926672416805) (lf 1153045214564942040) (lf 116558702215196) (lf 1044943972181000200)) (node (lf 1564827) (lf 68726792233005) (lf 105565196386356) (lf 1564827)) (node (lf 48933703852103) (lf 70927023841377) (lf 2080894) (lf 48933703852103))) (node (node (lf 14429708439) (lf 2056415) (lf 3195235) (lf 138001997496390)) (node (lf 1466419) (lf 7852630117) (lf 105563719991326) (lf 7305658333195195957270)) (node (lf 12953559213) (lf 1990771) (lf 116560447045686) (lf 12953559213)) (node (lf 15705145547) (lf 3547567) (lf 129752774836232) (lf 15705145547)))) (node (node (node (lf 1543577607) (lf 14430134419) (lf 3457327) (lf 1130534358420930582)) (node (lf 999903581552459926) (lf 16980353237) (lf 3383707) (lf 1130533264412213352)) (node (lf 65424767508519) (lf 7986798663) (lf 117659287601196) (lf 118753162035248)) (node (lf 12819292319) (lf 1144050110474928310) (lf 1638472) (lf 12819292319))) (node (node (lf 1197998185629564939) (lf 65426780905495) (lf 3350935) (lf 1130531060959739942)) (node (lf 15637733541) (lf 14967038111) (lf 95667980976156) (lf 747680004065902600)) (node (lf 1515703) (lf 1621353597059760200) (lf 112161863598126) (lf 9445840982098098176110)) (node (lf 14228750536) (lf 2089087) (lf 139652204838996) (lf 14228750536))) (node (node (lf 12147990677) (lf 15101272279) (lf 3424599) (lf 130852286480432)) (node (lf 1433647) (lf 843877) (lf 117658213859356) (lf 118753162035208)) (node (lf 1400987) (lf 139104127393965) (lf 116560312827956) (lf 1400987)) (node (lf 48933166964745) (lf 1729453183866765376) (lf 85222217662472) (lf 48933166964745))) (node (node (lf 14564139159) (lf 1663131) (lf 3309929) (lf 1130534361642156102)) (node (lf 1482805) (lf 16443580645) (lf 1294366) (lf 828752496758816804)) (node (lf 16980091061) (lf 16577880243) (lf 9298122883533751631926) (lf 16980091061)) (node (lf 15906611405) (lf 3260681) (lf 135250333057032) (lf 15906611405)))) (node (node (node (lf 4764917767) (lf 12544308438262509879316) (lf 3375413) (lf 1130512369127571492)) (node (lf 6510092317) (lf 1826911) (lf 3506559) (lf 1153059508886437992)) (node (lf 93696104730989123407855638) (lf 16577798375) (lf 138550008840236) (lf 1062958370958999622)) (node (lf 4362575921) (lf 2072827) (lf 9298113888429124780108) (lf 4362575921))) (node (node (lf 13691617436) (lf 135804250415255) (lf 3522881) (lf 1098969578946330662)) (node (lf 15570616484) (lf 70925010280529) (lf 9371756723147742019612) (lf 972867685371379720)) (node (lf 1581241) (lf 15638257865) (lf 117659421818926) (lf 1581241)) (node (lf 5839069255) (lf 115457138711704186097745982) (lf 138552827412566) (lf 5839069255))) (node (node (lf 47832446984211) (lf 15101272265) (lf 3391835) (lf 135250333057072)) (node (lf 11142328850567662002218) (lf 1925351) (lf 138548935098396) (lf 135247849717768)) (node (lf 4362575925) (lf 7449960495) (lf 1474612) (lf 4362575925)) (node (lf 57729796874249) (lf 141304291885248) (lf 16844718088) (lf 57729796874249))) (node (node (lf 14497022102) (lf 6510321741) (lf 3482023) (lf 138004279394384)) (node (lf 64325255864341) (lf 1941733) (lf 9371756731943835041836) (lf 1044925280483409956)) (node (lf 4362592311) (lf 1135041812513980628) (lf 139650191573046) (lf 4362592311)) (node (lf 6376005703) (lf 3522827) (lf 738675560972320788) (lf 6376005703)))) (node (node (node (lf 1630343) (lf 134704738771093) (lf 3506487) (lf 1153059504323035172)) (node (lf 1315106070263537668) (lf 778327) (lf 6420241642551826022428) (lf 1130537662727225452)) (node (lf 7010591510958326464662) (lf 16040911047) (lf 7896026214343152943150) (lf 8707836089169320017990)) (node (lf 96718788228421268288241712) (lf 2072701) (lf 138552156323916) (lf 96718788228421268288241712))) (node (node (lf 11678236806) (lf 1777753) (lf 3342663) (lf 108862053597232)) (node (lf 11745468587) (lf 106390194929471084095537232) (lf 105563585773596) (lf 5369102344)) (node (lf 1548467) (lf 16040960235) (lf 139649654702126) (lf 1548467)) (node (lf 126457260597382) (lf 9445881521099733975230) (lf 9372081014206750490710) (lf 126457260597382))) (node (node (lf 12282159251) (lf 1810643) (lf 3375457) (lf 1130534360702631992)) (node (lf 35737416622125) (lf 1876069) (lf 94568603549726) (lf 1108013059601661960)) (node (lf 8389107765) (lf 131407344877742) (lf 105565330604086) (lf 8389107765)) (node (lf 15638143177) (lf 3219847) (lf 16844980232) (lf 15638143177))) (node (node (lf 253979) (lf 8389369933) (lf 3219847) (lf 138005084799056)) (node (lf 101716973625493) (lf 1876133) (lf 7822338316140471222316) (lf 1107975676206120996)) (node (lf 8523341879) (lf 1135041811574325428) (lf 117660629778496) (lf 8523341879)) (node (lf 1504262754990161994) (lf 3244321) (lf 1130534358286712852) (lf 1504262754990161994))))))
set_option maxRecDepth 524288 in
private def p11977 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bac37d80d5014e0ec6202847d07d200921c8c2df01c50e1e03681c50dee0ce617883388707073c35a4311891e109c09d405b80b600941fc847507dd01b637b806d01570c64055406d8dee0c44036436786d60e1a188c01b0de2007437586b5001a1b9418886b50de20c4c3c686f486af10ec23e83e900550c463c580290dca0fcc217843f045e1bfc18b831307e2117420480a70f121bb406780d505b60f3a173c2db06bd01b603686b485bf104420241f1844a0e2a089c113045e04a43c2843c83db0bb40ee819f83e606c2072c1f103da09c2055c2f101c901b637b80ab00d90666009830e823b0e941eb40ab85be02ac18c80e481570b3c378801301560c6c18a83170dd61bec24d878b004e0fc422e84090332029a055c6f105ce0b7c0cf80ab0dd6004c16f86ed023a07cc3c181b0823b0b3c1f8845d0812029c06783108157047437a86f1002602aa0cfc2df033d0b9e39c86f905ce1bf416f86f106ce0c5c1ab849a86cf004c37c82e70dfa0b7c1ab86f500560fcc217843f061e1bfc1b582cf07e60fc4217845d087e10240dc8789044a08ac1c886ea86af077c10d81b285a311fc23382d086770ec42e3406d8dee1ce4036431181aa043437d402d86221d8a015c02b000200b2072c1dd067101b637b80e500da1baa086c33f06bd01b6378831300260434377833b000e1e2c37086f50eca08ac036433b8626004c01383eb07e60fc423f842f08ba119c21f8409037204a405380cf06ce1bfc1c182d106760d5c37d831506bd0d9e18980a7019e0d9a086c6f10626004c08686e5082a001c39a86e0882b0c4c009802707d60fcc1f8847f085e1174233843f081204a4053810f019e1052072c6f701ca047605886ee81cb1bdc18d86f10026039417684250dea02ae01583f3085e10fc05580ad0efe0ce2055c30f0dfe0c6c08e86e5045606e418586fb067e02ac1af44258dee0c6c07282ed033d105637f8367862e1e2416d836705a20d5c1e7c35f0df50e461c6811d0dc9039637b873901c901b603686e48333035437640e58df21bdc37880e5072104a618980a881cb0f3c37580e501621bbc009878b004e0fc422e84250216066409440e5879e1bac18d80b10dde02b406786ed00261e2c01383f108ba1054072419983321bb21e7c0130f16009c1f8845d08120fcc217843f06260f3c37f822f01521b94087806f0ddd1e2e003878a879f0c4c009802b07e20f3c22e810b081202a23c5c6e10e03087417881df03650f3e18b8700821b043405483cf08091e2618980a90372042c112838c87231bd437880130df21e24375831307221e2c372878d84561d963b281b88f171bc43c486eb0936046c18b801300561c0618983eb07e60fc423f842f08ba119c21f84090372029c11280cf0f15126e37886f500261bfc3b2830e879f11f41f4802a87231bc43c486eb06261bd400986ef00560fcc1f8842f08ba10fc24d8409061e06e405480a70dfe089408580cf0dda035437d839107760ebc380819b05760f3a3c5c38d05b60d9c1af82d1067a1bea3c4c0b106361bd437880130dde00ac1f983f1085e117421f8415061e1bfc3c486e5023a02b406786ed01cb0664072478980aa01da187c30f045206e23c3c1930562023a3c2c45d08110e4618e839105b60d923c1c1c500551e0606a80a68eff078437686b5019e07140ee86f10026066401583f108ba1054072474d80461d323bec1130ee508be187822f03711dee39b80130ef311bc014877788ba0fc23bac18d02611dce184801501511dc600f81be8edf0a143b6c2a905890dfe03382af04790dee1bf82d506f51036244847708191dae16282ab07ae0b2a39bc3070661035e05e80d689330bfc050447b81ae0e5439b438f885e11c21b7c15506de03b21c5c38b05b20e3a166c285050e06d2165c2cd04ba0b2a216c499027610e42164117822e124c20dc47b08351da615682c48ecf0eec1ad47658eb600aa3b1c10f015106260c481a08ec300640dc475f86420b72200c40108fe0faa236c46d082711e4209441188fa10423aec0270eb710ec23e83e8889711ec225436d85ba0e6c1b68270833f077c19c417982f2067a21bc47d0875108618a833887bf049c202847d08410f7615881930781063e0c7843682c305841a383a2811f020c04743ab867e06ae1cb83a907560dac17a82dc835306ac09e81a88007000c1ef83dc8eb310c422f430386060cca3abc2e501391d561b5811b0719108e3a8842287870e641e14753841609c239cc1dd0e7107be17b81ef03691d4623f84008e9f0dac1c64739863206fa229c47508a5111639c84448e9b0c9c0df4291809a0012044c29101111d2e0b481a688a30e5c1d5444d891e11321f1c3e30889113e232845087c30f842274419883211ec2434749817e03723a3c31d07111d1621884808e8704dc0d0434f872e05c41a783ac8e7b05dc39e4741841208ca219c48308651cfe0b6804f0e611cf607481168e7704bc03b443781060194047436385f606ca1b0c47d08090b5e1b082d706c50f9e24c819f07ce10da39bc737076d1ce623b84948e6f1254207c477081d1cd6021800489071214241448d892e0ff623283fc8863123c2464131826205940d043fb891a123c21843e587ca0fea044c08100a20222399c2db05ae020c047806700ca0e32398c0810111) (ReplayFast.packedGroup 6 0x8941b5864f0eaa0cfc3af80b4828f046431f858f0283072c3214119810a07b40ee40a78282098c1ad8119028d02160ee8085038a067a042c21d03ba021404082f703e6067c0da80370186032c30d80a708e218b2053c0090022009c1f583e90ea20d8404e82cf05d6029c34980cf043611240f0421d83ba07cc10e840b010200dc061826f04b61d5a137c1dd010200dc06585e70c22004401383e906c209bc202440b843a0774040861703e600dc061842f04df033c224421d83ba09bc004800703e6020401b80cb0bee0bdc0cf81b5043a0782137c26f03ba02043328013004e0fac3a881f3006e030c3ab863084df19ac3a881dd04de0204134826304d60bdc0f9819f036a00dc0f0821b0186032c3ab840b0c3a004c18382e3004e0e3c21c466b87d600aa30bc0810c2d18c60f98081006e032c020462784de0204134826304d60dc420546178012184c1b8c0cb029707cc01b414784d2051c0a5826b06e20e941df435d867e0eec1ae460b863a0d7a0eec1dd0cf1179e042861683bb021400281dd0036182a0eec5e7093618c400f866b0c4e044c350802b0b1e126c318801f0cd6189c0fc8699063a0c4c00683e90eee0d8421b846f015206e40ee810b044a1a343a7832f05c61a72313c48f0bce072c00f866a8c2f008c002449b803a123a0eec08303ba077c335868706261084053860b019e115a224c01f093510f6321867b0876189a201c64303f218fa08cc11903550e4606a8391087510062248402829f053c0a38400876300441d8843a8803037424d43318282051c0d0430d80261d740cc4305802610f216fc305066108a62ac83c90ab500a61148028804b100401240e381aa0c3400880e305be029a24dc083007d123e0428004891b077405b44878026009a242c29d072a01f413d83de83d709dc0f5437d85b20b4c1be447f855e019c047447d82e60ea21a9c29508f90a9e14a82a685eb0a5417a416184ee119c0b042f5809e0a9a16dc28905560f4416442a782e61cc211ec2a9049e0b1207dc37301f50616154824f047a097c162407f854e06141c2807e842b085424340f185ea0b6c1a9407f80b20ee4246807e810f03c4043447d82e6114213fc27f02c1112e0b9808888330dcc20c41eb83c607aa20ac2ab078508562258214830f061c20a447982be0dcc1d04477850e0b12163c2ab07a20b1a20cc15f08320e82106c20d008911d6152807e88e7078c0ff4471803a0012236c0d10229119e245846587f20afa231c2ad031d10b61ca838501d210b222cc2a303c6116222ec359076d116e1c285b48833106407d4459876e11140ff43f187e2125a216c42d0771111e1ac81b70e45090e15181b7070a090c1048230879f0e141da437b81d20c42190c13703510ad60c6874a84e3113c24b41e783ce09c20d2c21f06f5005e0c3812d0349005615a80150032005c3574015856a1ae400a86b0856b003c00880130dcd00a600881cf062600a43ad81b8824f108c07a812684b7100401541e580361cd20cbc313014d04ee0e8844081330074190402f83ca00bc1e7844704b604ec0ff82b5032e026222bc01b007d06fe00f81be85b70b6c1be445582d20682173c2d905cd114e17f81b281f30bac07c80250802027a214c02b0eee10a2224c41301c510f618381d100120b9421e434386860302181c02b0eee11bc181444188de1ddc015443d8ef20cba21dc30d0f01108e07a82eb013d049e211812688730724197442f81c611b4199442b80c20112214c46f0665099613282c4884f00641898780884b1d141db44218456071c0dc432181b60c840564415825a0682110c2210369104617b81b4848f114c12341b185e206c21b3c2f108410cd618b836686670cd416783328817185430b8270880b0c2405341c1864e07021ffc2e1065d00b6008802c82270064089416187260582043c07d010d0236092873c80ff01fc04643b9872a0ee21dac39507690ece1ca83b287430e4c1d043a387260e8a1dbc395076d00be21c802e87e311941f843cf88ca0f3a1fcc46508c50fde23b844087bf12141ef43dd890a0f721f9c48f07e50fd623c83fe84b7116c12d43f388aa096a1f8c45904b50f7e22b825a827710ac09d43dd885204ea017c3f7005d0f3e1fa802e849309243b74129803204a20ccc1cf03310116042804486e30e6c1b843bd87320ef21dfc399077d0f061cc83c087530e5c1d443ad872e0eb2010c32300410e1e1cc83dc869f0a4c1a7435780ba00120dfc31f037d067e17b819e864b10bc205406d890a112202dc2e30661010635a804100da0764015806d03b20fcc217847100b60b3c19a4239800e00a2117c01f0385010602086f483b70b8c39b4119867e1d9a02dc33300d90106036832b0176010403786e4808301040ed8041038a1ad4007806d065602ec05b86f1060e016c11781b90dfe0894192811906ad010635a806d065602ec05b804102160e1c11c438f871e0fca1c3c00f00da0c1c0e8805b045e06e437f8225064a0d5e3a786fd05c601c437080070ef5016e03681d106ad010600780710dc2001c02083870de2008c19381c1044a016a1c3c06d03a204bc2b142398e9a1bc2036c6f7015601b2010c021047207021c1c47f08e500b608783df005901b6378806d070e0e0c37a43878dda1bdc35a80130f160e1c180831b062a)) (q (ReplayFast.packedGroup 6 0x175c008846906c2009c0858437001a178c01785db0056074c2ef402b864a042c02185f10bae05440a4831f01ba17ac01580d5037614b2021c39b0732077a017c39900320734187830b03e217c2006c01b000e02e42eb801108d20d8400685f10efa01bc2e8402b8bae05440a4839901ba17ac06a8543070a14da013c0a50252033c06a85db004e17aa006c00d0216046c3b985d0801b0e6c1cc800d0e8e176c21385ea8023001c05c801b06120cb417180130bd9001e003836108d2006c18480b907360e5c07b832d06a2075c19940078022006c00381c503ae0744322843b0cfa06fc3334027873a0e6419f401387360e5c07b4007803602e41ce826d0736054c1338261072e0bfc00980070056091c32c80db004d00ae003839b072e19040ed802781ee1952003c32508d210dc0038651063e0c7432086590efa0664303806f0c91001e322846f0eee11ac1c182ff00220c241ce826d02a6099c130802b0932030c01380070bf600bc32682e1067a07e41a482d10c8207a412380cb0cb20da432a402b81fe08e42fd40138022006c18480b9016610ec009802b020203fc35185ff05c6001c197838f061900ae008843b05fe0c24054810b073a09b40a9826704c20e6402186a5048e19bc01583e9086e07c41854043802210ec19283810efa0ca4307801f002200bc34d80050282010c23785ff0eee08e2009c01b0026033c1cc82d681ef0404131401b81ee02e405985e50c5e0044325801b0d2210ec20483910eee030c01380070bfa03fc24c401b817202cc07b862f06ca0c9405986690bca0c7434a81130c12006c088806f0d09006e00d80070e6a17f207bc0b90166179407b81090cd103de19280b9016618bc2f2864b01ee0c7c24c869101fe17f400383b08213072c33b40f7864a0c7c34880c300220e4432540b981720cac19d8325062e0cdc18a858f029a052409082f30442114c07b835f0ce503de0a681490242050c0e781cb06b6068c34183570e02086c084819b06ba18842fc80f70c71066e32c86010d5203de0cd80f70a8d0d5e344835d0c550cae195833b0bca0c942ea85d702a205240a68317062a04842f880dd06ae17aa110c39d0736088219dc32507320cac32e8317062a198432f835b0676198a195c32b01710d9618f832486bf05440a480dd0c8218941ab866e86bb043c1cb83990ac215d41e4857686b7050c0a48397073206841eb419d87360e640ce421f843e0dda1abc10f01aa14821a8c2e30cfd0d0e0fc867686030c04192433f863e0d92192c39d07360bfc16e431387fe016c34f430782d60c1a04ec0c701390c36008802686170c4c3b0430787a60ea2098c133026206a40c683d4842b03441b9821485ef0f2c2e04119801204620b6c04d02d9065e0c1819681d705fc216404b809603aa176c32705b90bae29982410a7107ce0f98410841f09dc13a857881d7083c07542df85e206ca16ac3850b010b3e2de82410b5d03ae075842a858f024c04a84be8587139c04b849c85731c4c39281d10d9d09be1378580856f09e413b82750b2d09be120857c84d7097c022426981d208d2131c2fd06f1096e1f3809a84b3056c09280d104ab10cc0bc411780b2045a0fbc17f03ed091e191836c846b02f40ae83dc846705f41bd41f7854207da115c18b0e85069e0c58167034d088618c82dc82ab055406cc0d9068508761c380570e66182a08bc17f070a045c04d40fb808e03ea108c283008e1062106c2d306f107fe177837882df05bc1ba828f075906260b281888193103406441f7870a0ee20f6c28d0ea507ae0ff82590465077e191838883bb062c09841c186b21cba0dcc4810862026a0cec3170711065e151845c80c7018c1ab416d80ba08320a7c2b1031d052e0258004828f0b54169838c81f30ac40c983c28017002c07c414186120ffa08cc1cf090d04460e7830c81c30c1c21c407b853201ea06dc2e305bd034e10281ea813705fc04d40d184fa11e2066c289058d00be17c802e81970bec11040b5852a11f2053c023038102860c5847e81370a841e74085827a0332040c16d011101ee120874080af0ac40c983be805f032c050401380221012006c2350715000e001848f003e176400985e10036173c115801d0ba60c4c134826b047600340ee82630bba071c0fc8421022617a421f85ef064a0c740cb80cf06ba0b0c2f982b70b65004e0ee819f03ba0bdc0f982550369000e00181c5033e0772001c49b000604640ee80130136189a009c1190006188c00880b503ba021417686150012009c1f48361087619b419f831503e60d4405382dc80070774042800300120bb40098041033e077c0f98619036a084415c802b048e0fba009c1dd01020dc2001c0db016a126c009807b0282053c00d802707d60fa41f68361086e0fd421e81b903f207dc2e686330c1a065c094822d01a60344088805700b200bc00140db83ba0214176833f01b607cc1a840db810a0c540ee833f0026009c1f583e907da1d441b0841306be033c0cb80cf03ba02d406d81470186032c0708611033a027431d82eb074a18da0a3c0810295029e18a833f014d050618583130c6502d60a3808503be191c32181dd023218fc0a08013010a0bb4040861703e600dc06180cb0c26009c18683eb07d2195c3a88437062e027416782eb084206e432986050806) (ReplayFast.packedGroup 6 0x12720e2c58109ce024c25f8073810200cc0258251035d017e2738093097d013e027805f00e50586022816109c2024c258819d8266013c0ccc45700e505b6027806100e5058602284e1012a14a2006c493070a0f8400640d985b20832022c0450aad030615881930182036439980f8808b01140ee858481c7079c0e0400d84f601f41048241001a038c11840e1840e091415f40d781ae1292028c1e3090a089c0fe404580a2011428e405182a201140cc819d008a025c14d816d00a212d42ad854b0aa6112c0cb8277040a03842a7405180a2065c24884b50a96120c01881c480a305b414d84b70a9a15542ae8031040a13dc0b08043047e0904091855100a201e20b6c163096e05b4259419d8066011404b84b483330f2c2ad418181be12920aec09709b9011604b804509a905160ed819881b7066406d84c2808b011439f40c984f6067203dc385013609c403d408785060e4c0ae80c904fe1204245831107ca021a081c18108e903261a380c904fd023e36882b9039a1b0a031c077020601d2022c06304be097404781450072054c0a5804483ef0d640fb40eb82ba02f407541418496082c0d68140842706dc24841f783ee1114054418f83c60d6410940eb86b203aa08dc12f023504660c782970231080606882010901084e1ca820907e207da101c17b04b508062188196816b0f6c05a41ff8562064c10e40f1852a1cfc22580b586a603c405a41fb845a08020fac1b904fd02a614f81e3040602a20f8c285044507a60cb84b083cf0b542b041df840a003a0edc09b032e12a20ddc20508c900ee0dd85c6800b00ec00241c58ab209fc27a41bf8b0a0bdc2e341bb878e17120dbc183072a09a20d2c54104fe13ca0b6c18302d9056e10281a481e706842e040e38546038a006c241001901a60ac80f28087056c034400f8086065a005c00f0015069614d847283470e9c1a581e6834316141e685c482cf059c0d5419d84ea13220a0c067055e05041bf411783c20bc40da406b85a606d2030c06b00c20012024c29b040a045a013c05d0092009a0cdc25708ed06660cb84d082f3065c2dc417387f6065a0b6c359040a11620b3c34108a104fe019814c8113022409f81548097013c025800500d601d20b1c1630092054a0b1c06708fe051409e80390e6209ac002405b8536016a034c27f01be095202fc05f00d200120aac16d02a700e4002415180c61e1a0a6c173052a028a0a4c1290921050e1548476828308ec1918770817f064405f413b849a0444165813985120f5a094c06d0425049e1e282ca82430a241d6411f8092001208dc06500e600e41484119830611ea00dc2530035045e13c846701a1044e14983ac822309343b64027804e023a087c02f018e1002085c047013d03ae15080ea81f7058c07d40bf87a202fa084c2570ed1041e0748116820b095c1654101850a094c3b4407f86b201fa07fc0e9024a084207ac319045d032e15680ca81e7037c0bc40e3872a07d40fc83df09220eca05fc2ab05120efc1e0831d07561142042c0bf010a1d2206ec01f0379032e14382c8814707cc0da82fb0759027e104802984fa0852003c02906b6001a016c0c7072100ae06380e28053001c1cc8397026e0f5a010c53506b216e2003c007005219d42fa81cb0d05001e0108697000e00ac058863c8057008434b839d073600ac353831501fd00ae1aa80a302a2052432d80dd01aa14aa014c39d0736008434b831901fd00862c7868303ae17d2003c021000e02ea010c663000e187c2fa8143029a00ac34580210d5a00a4355810701ea152401681cf01e618f2014c0210d5a17d4015868b000e187c004839d07360bbc16e8221063619d4014863c804300840ce402b804200ac0ce86ac8057198c0848021000e0e741cd8143029a032c0838545021e040431e40218bea008404f86750056001c30f86630012042c09382fb0d5503ce33a82f10055027e010839d07360414003861f060a17d2010c10b0cc6001c30f85f5001205241cc814d0c7a048408f80210cea04a420384090ea21ddc21181190d561a2c0798237013e0cd417286968197001c1cd8143072e05340654109800e187c1cd839701de03d40ff86aa81970bbc06581fe81e7001c30f839701de03d407986ab034a180a082c69702030c6c07fc2f105b900361508395041209d415f845f086211341da83b3046204e400640f785560ef2076c26104ce0b22070c2410085036e3a2827e8197087c08240b982ce08aa057c13708a902a60db81fc814b03b40aa409d832611fa02dc20502c1010e3ac82be805f0ba404e402784ba1cc200dc2850589004e0d481a102d60f52008c289060d00360fd83f2800f001c00681c50e9a00340088007015e176c33481d70ccd003600d8011000e02bc00682fd005610a4334400d800e004c00683450602006c0088007015e00bc334400d8602006c0088007004e0bfc015800d0ce100be220831280570e741cd82ec804f004400380af073a0e6c334868f064e0be416e401b8022001c2ed8013864e0c92008c00700220e741cd82ff0ebe17ac0fc85de8023004400380af073a0e6c17f875f06861a42008c1d102760cca006c44100b5001e00385d500360034312862903ae0c9418f83030c69003600385d50172006c31480130c720b8c0e8844101c1001e00d8309000e))) (q (q (ReplayFast.packedGroup 6 0x12c013804300420124028c44b0299012e0068049012a13a2024c0330041010e00684f08053003426f40218042003402f4021801a0162009c36f01f100360a8802100860034009811b0051004e00680130042046c2b2402989f2009e13f834709120fdc06940218086004c00680490112009c01e80450052012c0108536809701f4289859b00ca14ea014c4a301b612b2013c04304f20e7c1c98013001a022414c803d008a03a40af802902fe026c248849509060f8c025807d07ba014401381a480a314bc05e85008053010c01e80450026150c01485a10a3205f405e807d010d012e262827f094d010e021800d023615c2021c043001a16d4024c0390522019c12580748087004c0248043007a09ec04d849507c6124414c804b0a02009c279404b808a01f40db853c8087003404484db001a022402180d7097d0126021858b01ae172a021c013001a02240bb8043070a026c2498495012e106c1f1803d008a03a409281150092127c0ab820301aa056c250404982b2013c2584043812e00a6006808909b9009e1ac81df040a0a640284013801a00cc01e80450236050400985370b7a15b4010c4cf0a1e01f40104013801a046c0a0838b002600f40228033004e010c0c180290976065c27c807d001a00f40228393092208d40738154805309e41c2809b092206b402481b7005213f2024c07d0d02081c2604043801a00cc01e80450236004c0a08027053615dc13c839301d205f426e851900fa08d423081ad01c2164a013c38b0a86009c290807d02be09e41c980e902fe0e1404d84f30922120c1ee83a3018a1c440d682070a5900a612281c4804f0a64112827900e6125c1fc81ad01c212aa009c00d0026009c0a085ba804f00f40098541008a00cc2e584db0aea01f40c1839501d2026c24882350a2d004e013800d007a0acc16b80290086012c06b83db00260122025c0d707b6004c2c14043805200f416b82b3044a010c06b804987160f6c07140438052035c2c54029801a00f40228033056606541ed80290026025c2674013872e0a340418012805305740148097097500a60ab8029012e0602013c03d0a79004e157847f00ce092c105823b06fe07b409e832302cd003e0ab8028801b0544006816300660a6c01e800f0026010c024818b02d2009c0a9404984de083c29281df0af1010e2d78013801a00f402281630086012c024801300920034021804b04ea00f4022829b006609040ef81970922120c068859e8093010c0068163059e00cc2d0803d00920112025c03d02c614dc01e804500960904045404b807a00cc2974043827e0032007c00d007a01140b1829b0066003c298804b056e016c021818903be13fa021c5a7017a037c02180810ad1016e2d8850b0b320b3c02d400f801a00f40228163053600cc04f80690312012c0074069813e003401e804502c60a6c01980df017a012c03b8069014a0d6408c856c814b0b3c0524077817a037c13a824100ee02940ef80810ac902962d080498092172a04fc00d007a01140b18033009614dc120852f011701242a0404b832a0034019804b056602d2021c0df02ae049401485b100861662007c2750116065c0078491040a120c06885028117146c024850480d3037c092825900d205cc2df407781be090413a8157024a00a412c80690b4606ec21a4073828a076c2564065817a05f4043404f81be00a609282028043084c0cb400d81920544039808b01ae0032009c2010b750036027807d007a00340c582b3004204b400940218b5602840528044801b013c01e80450142011c00680650052008411f873a8043060c14d8077041200841db8491090603442db407780ee065a014c0a1013d0036023829b00fa027c0c1800d048200841db8491090603442b781b70a21003614d807d001a15ac286821302f100360238209005200342b9409f813e09042dc409f8b92027c2dc40a58a0e159c07585a480ef011c0a4404f82a200f429880a5007a011402380a10a7e013c096806501de08fc03b40ef8a6a011410480290a81013e14d80ef04820bac28f8021009e0342077c535008e082400680290a45029601e80a1014a14c42a1829b0a6e0034290408b80e6022c0a8803d01ae131c26c81970922120c02280d109ad035e0b5822a814b05ac0c3408b807a12c2040c359023101fe17380a480e701cc03dc0970b090036006809a80e7054401e84bd09b205ec0f48495081e12bc0c0835901ad016604a82c2809703bc025803d0089012e02584ee809f05fc212404b812a012c027808100b201ec019807300b615ea03dc23f025501ce04a804b09f5016602581e7012a1622027c2c700971dd40f3807300f601fc04080950b1215f40278033012a13ec2b080590af61604025823f00b501fe03980950b1501ee163807383ce01cc04582b300f60672039c16503ce024c04580ef056604cc03d816100e6061c0b6819900fe12e20ccc053033101fe049807f099505b607780730126137402c84ba80f704cc0b681a880b3016403d41e785ea0772095c04b04dd013e095804e8313143c120850882db06241ec413183961c72039c16d00e601140f382b30261079e275809305ea13320b6c073008a13bc049813302da13520eec09309a907360f28076838b0a74103800e80e701140e2809509d6071404b809500e6) (ReplayFast.packedGroup 6 0x115c067801500ae00b400080190086009c359810f0d91006602b8041013a00d400c86ba802b026c04b804506720c6c1b3819f00ca005438786cf0e4e1c240158040802b026c04b819f005e017c01880c7021e000402340098136025c022833906360d9c0348085033e00540168065001200bc02f8047018e00c635b80310de5011e1c881f90e0d002638786cf0e4e0024020402d80ae011c020809d006a1b5435d802d0da5027638b86c30e3200ac38240478086009c02386cb0d6600b4364409b80fa01240d7409780d2021406e408d81420274048401185e20042028c08903de0232006c05100190016002800c802f005c006409583e20032049c18500190046008800c807b00f400640398072003200dc01b0019024609d800c811f0444006408d847a0032045c76b00190226124800c810f1da4006408585520032041c2c100190206129800c80ff093c006407d850a003203dc257001901de155800c80e70ab4006406d85960032034c2c50019013e145800c80930a1c006403b80920032014c02900761b5a025c04b0b09001e0068007078a03b2017c0570d8200c4386402580ea047c00f804e80130024012802e80cf04d4007404f808a0bc402740658dba1ca401180310e5602ac390405f8db600c438f405d826e016202dc0b10166021202cc4530175015e02b86bf006a1c2a02bc02700861af2028c2ab08ed01362c3857f0aae1394083855e808707542c7403b83a2163a01ac1cf0b1d00c60e5858e805307242c74027838e163a011c1d70b1d003e0ca800e80270a3c0144011859a00ea002c32700460aa40e1400380a200d41a781710146000c006803d008600440268004802300d40b88003069e0144006803d00860eb41a6803b01461da41d483d1002200c4029800f0025000e0288171075a0d1400183a9069e003416080a30432009a01ac05102e2015c10d80350145015e006803100a205c401a80a306ea015c11e800f0b09015e00683d30595013e01981b4808b0784022858e8093064420a404781ba1ae2022c0450092011c02786c480ab171c22d857080a30a24006404f8092072436c4049808a011c0e981c70d8d011e0eb81d50261011604782b903b2073c38a404384461044090403d84be099201dc249022206ca009c4e5054a049c2ce84bd0a4e13942c3857f00fa0a040f18395002500e61658139058900a602983750445005e12681428027065c2488495092e0f7c1f183fd0085003e007800d801a1702007c00f05b6003c01d80c302ea012c231803d0f0e030402e8012801f16d4025800f0b8e0a24084803d08c600e4022400f809600f4231803b02b200a4080804700fa003c2ad85cb0a8615dc2d780bd024a03a41198050801f00ec0258463007a011c0808049007a003c1e280cb002d003e01e82ad08c6056402a8477047e015c027800f0a81015e2ba810b0ad1015601e801680930ab423182290ab215142a781f50136152c249819b07c2090c2a4404782b2137425a84db097612c41e4804e8027064c1cc8083002500ee006803b008e134c2e1800d01220544276401380fe004a023c0470076012426a805500ae05442e540578b8e00f41568463003607fc2b885a9078a03fa028c41701f5011e01d84b50ab602440a884e28077003401d85c080870a84081835903f500ee0248042802f0ab400d8463008e118c0ab8017099212ec01d84da808f0f141e4810500a1005e03e846300ae1da41398059001e14842b48197008e082400b8490801f01f40ab817b072a04940748385001e026c1088491092614c41ee841b08d90166150859f0aea15040c785ac80af08fc12b80510506015c29085650ac615a41ac804700b5015e09280e9042214c42c681f70b2901462cf85750a8207dc2c84043875e0f5c02184d500a2015604884ee80a30ebc231803d071615c429e82d708b60702024c515001a1704024805104a603342e340518b8e00340b885c1017e05c414483d108a20ea41a5837d0356043407b40498092012e277809109a9012600685c1051200e4231803d021216d4022c1bd075e0b5c1c5858f0ae214f422d8446808717142c283c90b8d00ee1b9827d03720e8200bc27d06e601b410b400d802e0032014c3950726172a00bc3c5007600a400b8044805300cc014403b808a0f1401d818d0e96005e26a80170142010a00bc0170b69011615981bf0092011404b803309a9012602280170b6a0acc07983c5013a00a402c4045808a00cc00b8581013a017a022c0170b02027415980f3078a017c014c03101e1005e00b803d009200a200bc05100960f14022801702d600ea022c04909aa0154022804280ab012426a804300a214f42b8804b0092135403e83c5034e145407585c680a30f14028809303fe13ba028c04909a9012e0248299078a0aec15e80510796025c04a82c309b2011402b83870f0e053c1c0835500aa15c4025808c80a30124028805e80b7082405481290885014615983c503fe06fa025c41d083e0f8c22781ea809301240188033078a03c2024c03b078a0ad40d04043812613ba006c0430126012427780b90019012603d8043801a00c426a4027872e068a010c1cd00f100360108027031a02bc006402983ba13ba013c02700420acc1ea8320804f00340198050801b077400684ee8043161404a8029012a)) (q (ReplayFast.packedGroup 3 0x16c01f400d80c2002c0008019001a03d408b40198016008409a812f03ca01b41e28123000e00e41eb8073054e019c0264007826e007403d8007010206a4198801900b9007609b802080270074040803d00250076029808100f204cc03e808a802b013c019808f002900460088044802b01ac117400b80f6020416f807b01020164040807b08a601c4037808100fe01ec16f8363036604bc1698147016e007404c80a7015a002c01d80548017005437486e30e5a1b7c00587028033020c16f821901ca06c200ac0290d9a008c38d4009800605bc24c4001813601a40428097008a021c0cf836706720c6c01080b30012) (q (ReplayFast.packedGroup 2 0x8bc08e80d900121232001c00b0002001c006807d035a022c2258003006d003600580010042001c0068075001e018c0a580fd003e045c0f980490226022a008c00b000e01cc0a88038801f002c00680250022003c00385848023002c000800d004a01b40108007011a005c02880930122004401b83bb003e) (ReplayFast.packedGroup 1 0x16001c00180050002004402280150095001600580010006011400f803d00da001c009801b01120a4403b8005012a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11977 : (runProg 5 (evenMask 217) (s11977,get4 s11977 0) p11977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h56 h60 h76 h80 h88 h98 h103 h104 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u72 := (R (R (R (R (R Z4898 u8 8) u56 56) u60 60) u120 120) u124 124)
  have u84 := (R (R (R (R (R Z5412 u20 20) u56 56) u60 60) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s11977 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u39 (R Z2003 u7 7) 39),Z3489,Z6228⟩,⟨(R u109 (R u93 Z654 93) 109),(R u45 Z2338 45),Z3873,(R Z6621 u104 104)⟩,⟨Z1348,Z2575,(R (R Z5478 u60 60) u124 124),(R Z7545 u104 104)⟩,⟨(R u29 Z1567 29),Z2999,(R (R Z5740 u60 60) u124 124),(R u29 Z1567 29)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z2182 98),Z3581,(R Z6404 u88 88)⟩,⟨(R (R Z934 u66 66) u81 81),(R u45 Z2394 45),Z5093,Z6682⟩,⟨Z1408,(R u113 Z2614 113),(R (R Z5529 u60 60) u124 124),Z7778⟩,⟨(R (R Z1653 u80 80) u88 88),Z3181,(R (R Z5815 u60 60) u124 124),(R (R Z1653 u80 80) u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z2243,Z3675,(R Z6460 u88 88)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2467,(R (R Z5154 u60 60) u124 124),(R (R Z6822 u68 68) u88 88)⟩,⟨(R u93 Z1487 93),(R u113 Z2713 113),(R (R Z5584 u60 60) u124 124),(R u93 Z1487 93)⟩,⟨(R Z1815 u97 97),Z3261,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R Z1815 u97 97)⟩⟩,⟨⟨(R u76 Z542 76),(R u109 Z2316 109),Z3759,Z6528⟩,⟨(R (R Z1222 u8 8) u20 20),(R u49 Z2523 49),(R (R Z5232 u60 60) u124 124),(R Z7207 u104 104)⟩,⟨(R u29 Z1509 29),(R (R Z2837 u103 103) u120 120),(R (R Z5660 u60 60) u124 124),(R u29 Z1509 29)⟩,⟨(R (R Z1869 u68 68) u104 104),Z3333,(R Z6002 u68 68),(R (R Z1869 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z2084 45),Z3505,Z6272⟩,⟨(R Z720 u80 80),(R u109 Z2358 109),Z3877,Z6648⟩,⟨Z1356,(R u49 Z2579 49),(R (R Z5491 u60 60) u124 124),(R Z7605 u104 104)⟩,⟨(R u93 Z1581 93),(R Z3047 u124 124),(R (R Z5750 u60 60) u124 124),(R u93 Z1581 93)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z2197,Z3591,(R Z6420 u104 104)⟩,⟨(R (R Z960 u17 17) u20 20),(R u109 Z2409 109),Z5103,Z6704⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z2626,(R (R Z5539 u60 60) u124 124),(R Z7799 u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),Z3207,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R (R Z1657 u80 80) u88 88)⟩⟩,⟨⟨(R u76 Z486 76),Z2269,Z3708,(R Z6468 u88 88)⟩,⟨(R Z1120 u6 6),(R (R Z2485 u80 80) u104 104),(R (R Z5175 u60 60) u124 124),(R Z6851 u68 68)⟩,⟨(R u93 Z1492 93),(R Z2757 u56 56),(R (R Z5614 u60 60) u124 124),(R u93 Z1492 93)⟩,⟨Z1824,Z3268,(R (R Z5871 u56 56) u120 120),Z1824⟩⟩,⟨⟨(R u76 Z546 76),(R u109 Z2321 109),Z3793,Z6580⟩,⟨(R u29 Z1255 29),(R u49 Z2529 49),(R (R Z5282 u60 60) u124 124),Z7386⟩,⟨(R u93 Z1529 93),(R u49 Z2895 49),(R (R Z5690 u60 60) u124 124),(R u93 Z1529 93)⟩,⟨Z1924,Z3351,(R Z6014 u68 68),Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2136,Z3545,Z6350⟩,⟨(R u16 Z780 16),(R u109 Z2362 109),Z3882,Z6660⟩,⟨Z1374,(R u49 Z2590 49),Z5497,(R (R Z7665 u88 88) u104 104)⟩,⟨(R u93 Z1594 93),Z3051,(R (R Z5786 u60 60) u124 124),(R u93 Z1594 93)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z2210,Z3614,Z6430⟩,⟨(R u84 Z1024 84),(R u109 Z2424 109),(R (R Z5112 u60 60) u124 124),(R Z6770 u68 68)⟩,⟨(R u84 Z1450 84),(R (R Z2652 u20 20) u60 60),(R (R Z5569 u60 60) u124 124),(R u84 Z1450 84)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z3216,Z5852,(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u76 Z498 76),(R u76 Z2277 76),Z3722,(R Z6480 u88 88)⟩,⟨Z1149,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5182,(R (R Z6857 u68 68) u104 104)⟩,⟨(R u93 Z1497 93),(R Z2781 u120 120),Z5637,(R u93 Z1497 93)⟩,⟨Z1828,Z3293,(R Z5968 u68 68),Z1828⟩⟩,⟨⟨(R u76 Z607 76),(R u109 Z2328 109),Z3800,Z6592⟩,⟨Z1315,(R u113 (R u98 Z2551 98) 113),(R (R Z5310 u60 60) u124 124),(R Z7531 u104 104)⟩,⟨(R u93 Z1535 93),Z2942,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u93 Z1535 93)⟩,⟨(R u98 (R u70 Z1968 70) 98),Z3357,(R Z6024 u68 68),(R u98 (R u70 Z1968 70) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z2164 98),Z3566,Z6374⟩,⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R u45 Z2383 45),Z3886,Z6674⟩,⟨Z1395,(R u113 Z2604 113),(R (R Z5507 u60 60) u124 124),(R Z7772 u104 104)⟩,⟨(R u16 Z1623 16),(R u109 (R u93 Z3147 93) 109),Z5801,(R u16 Z1623 16)⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),Z2235,Z3620,Z6440⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R u16 Z2453 16),Z5131,(R Z6809 u68 68)⟩,⟨(R u29 Z1475 29),(R (R Z2675 u120 120) u124 124),Z5575,(R u29 Z1475 29)⟩,⟨(R Z1789 u33 33),Z3237,(R (R Z5859 u56 56) u120 120),(R Z1789 u33 33)⟩⟩,⟨⟨Z531,(R u45 Z2306 45),Z3739,(R Z6488 u88 88)⟩,⟨(R u71 Z1190 71),(R u113 Z2512 113),(R (R Z5189 u56 56) u120 120),(R Z6863 u68 68)⟩,⟨(R u29 Z1502 29),(R u39 Z2807 39),(R (R Z5650 u60 60) u124 124),(R u29 Z1502 29)⟩,⟨Z1838,(R Z3313 u124 124),(R Z5994 u68 68),Z1838⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R u45 Z2332 45),Z3854,(R Z6610 u104 104)⟩,⟨Z1327,(R u113 Z2555 113),(R (R Z5451 u60 60) u124 124),(R Z7541 u104 104)⟩,⟨(R u29 Z1555 29),(R Z2994 u124 124),Z5718,(R u29 Z1555 29)⟩,⟨(R u39 Z1983 39),Z3427,Z6184,(R u39 Z1983 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u39 Z2031 39),Z3491,Z6232⟩,⟨(R u109 (R u93 Z660 93) 109),(R u45 Z2339 45),Z3874,(R Z6628 u104 104)⟩,⟨Z1349,(R u49 Z2576 49),Z5479,Z7555⟩,⟨(R u29 Z1568 29),Z3015,Z5742,(R u29 Z1568 29)⟩⟩,⟨⟨(R u65 Z130 65),Z2185,Z3582,Z6414⟩,⟨Z936,(R u45 (R u39 Z2396 39) 45),Z5096,Z6692⟩,⟨Z1413,(R u113 Z2615 113),Z5530,Z7792⟩,⟨(R Z1654 u88 88),Z3182,Z5816,(R Z1654 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z2244,Z3682,(R (R Z6462 u88 88) u104 104)⟩,⟨Z1095,(R Z2482 u104 104),Z5159,(R (R Z6848 u68 68) u104 104)⟩,⟨(R u93 Z1488 93),(R u113 Z2720 113),(R (R Z5585 u60 60) u124 124),(R u93 Z1488 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z3263,(R (R Z5867 u60 60) u124 124),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨(R u76 Z543 76),(R u109 Z2317 109),Z3762,Z6532⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R u49 Z2524 49),(R (R Z5244 u60 60) u124 124),Z7281⟩,⟨(R u29 Z1510 29),(R (R Z2838 u103 103) u120 120),(R (R Z5669 u60 60) u124 124),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z3335,(R Z6004 u68 68),(R u45 (R u39 Z1873 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z2110 109),Z3506,Z6274⟩,⟨Z724,(R u109 Z2359 109),Z3878,Z6652⟩,⟨Z1360,(R u49 Z2587 49),Z5493,(R (R Z7652 u88 88) u104 104)⟩,⟨(R u93 Z1582 93),(R Z3048 u124 124),(R (R Z5751 u60 60) u124 124),(R u93 Z1582 93)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z2198,Z3595,Z6424⟩,⟨(R u84 Z967 84),(R u109 Z2411 109),Z5105,Z6708⟩,⟨(R u76 Z1442 76),Z2628,(R (R Z5547 u56 56) u120 120),Z7819⟩,⟨(R (R Z1658 u80 80) u88 88),Z3208,(R (R Z5849 u56 56) u120 120),(R (R Z1658 u80 80) u88 88)⟩⟩,⟨⟨(R u76 Z488 76),(R u76 Z2272 76),Z3710,(R Z6472 u88 88)⟩,⟨(R u70 Z1140 70),(R (R Z2486 u80 80) u104 104),Z5177,(R Z6852 u68 68)⟩,⟨(R u93 Z1494 93),Z2769,(R (R Z5622 u60 60) u124 124),(R u93 Z1494 93)⟩,⟨Z1825,Z3274,(R (R Z5872 u60 60) u124 124),Z1825⟩⟩,⟨⟨(R u76 Z547 76),(R u109 Z2324 109),Z3794,Z6582⟩,⟨(R u93 Z1286 93),(R u49 Z2531 49),(R (R Z5300 u60 60) u124 124),(R Z7493 u104 104)⟩,⟨(R u93 Z1530 93),(R u113 Z2921 113),(R (R Z5694 u56 56) u120 120),(R u93 Z1530 93)⟩,⟨(R Z1948 u6 6),Z3352,(R Z6016 u68 68),(R Z1948 u6 6)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2158 u34 34),Z3547,(R Z6354 u88 88)⟩,⟨(R u16 Z781 16),(R u109 Z2363 109),Z3883,Z6662⟩,⟨Z1380,(R u49 Z2591 49),Z5498,(R Z7769 u104 104)⟩,⟨(R u93 Z1595 93),(R u45 (R u29 Z3115 29) 45),(R (R Z5787 u60 60) u124 124),(R u93 Z1595 93)⟩⟩,⟨⟨(R u72 (R u70 Z288 70) 72),Z2212,Z3615,Z6434⟩,⟨(R u84 Z1030 84),Z2435,Z5118,(R Z6797 u68 68)⟩,⟨(R u76 Z1451 76),(R (R (R Z2653 u20 20) u56 56) u60 60),Z5570,(R u76 Z1451 76)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z3232,(R (R Z5854 u60 60) u124 124),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u76 Z501 76),(R u76 Z2281 76),Z3729,(R Z6482 u88 88)⟩,⟨Z1153,(R u113 Z2506 113),(R (R Z5184 u60 60) u124 124),(R (R Z6858 u68 68) u104 104)⟩,⟨(R u93 Z1498 93),(R Z2783 u120 120),(R (R Z5640 u60 60) u124 124),(R u93 Z1498 93)⟩,⟨Z1835,Z3306,(R Z5978 u68 68),Z1835⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z2329,Z3811,Z6596⟩,⟨Z1321,(R u113 Z2552 113),(R (R Z5428 u60 60) u124 124),Z7532⟩,⟨(R u93 Z1536 93),Z2965,(R (R Z5703 u56 56) u120 120),(R u93 Z1536 93)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z3359,(R Z6026 u68 68),(R u98 (R u70 Z1969 70) 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u98 Z2176 98),Z3575,Z6378⟩,⟨Z883,(R u45 (R u39 Z2384 39) 45),Z3892,Z6676⟩,⟨Z1396,(R u113 Z2605 113),Z5508,(R Z7774 u104 104)⟩,⟨Z1624,(R u109 (R u93 Z3150 93) 109),Z5806,Z1624⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z2237,Z3642,Z6446⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R u16 Z2454 16),(R (R Z5135 u60 60) u124 124),(R (R Z6810 u68 68) u104 104)⟩,⟨(R u29 Z1483 29),Z2681,Z5576,(R u29 Z1483 29)⟩,⟨Z1799,Z3242,(R (R Z5860 u60 60) u124 124),Z1799⟩⟩,⟨⟨(R Z536 u12 12),(R u45 Z2312 45),Z3741,(R Z6492 u88 88)⟩,⟨(R u71 Z1193 71),(R u113 Z2515 113),(R (R Z5190 u60 60) u124 124),(R Z6864 u68 68)⟩,⟨(R u29 Z1504 29),(R (R Z2834 u103 103) u120 120),(R (R Z5651 u60 60) u124 124),(R u29 Z1504 29)⟩,⟨(R u98 Z1846 98),(R (R Z3315 u120 120) u124 124),(R Z5996 u68 68),(R u98 Z1846 98)⟩⟩,⟨⟨Z618,(R u45 Z2333 45),Z3861,(R Z6614 u104 104)⟩,⟨Z1330,(R u113 (R u98 Z2556 98) 113),(R (R Z5461 u60 60) u124 124),(R Z7542 u104 104)⟩,⟨(R u29 Z1557 29),(R Z2995 u124 124),(R (R Z5722 u60 60) u124 124),(R u29 Z1557 29)⟩,⟨(R u39 Z1989 39),Z3456,(R Z6188 u88 88),(R u39 Z1989 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u39 Z2032 39),Z3498,(R Z6246 u88 88)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2356 109),Z3875,Z6632⟩,⟨Z1354,(R u49 Z2577 49),Z5480,(R Z7597 u104 104)⟩,⟨(R u29 Z1569 29),Z3018,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u29 Z1569 29)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z2189,Z3586,Z6416⟩,⟨(R (R Z958 u17 17) u20 20),(R u45 (R u39 Z2397 39) 45),(R (R Z5098 u56 56) u120 120),Z6696⟩,⟨Z1414,(R u113 Z2616 113),Z5535,(R Z7797 u104 104)⟩,⟨(R Z1655 u80 80),Z3195,(R (R Z5839 u56 56) u120 120),(R Z1655 u80 80)⟩⟩,⟨⟨Z455,Z2247,Z3684,(R (R Z6464 u88 88) u104 104)⟩,⟨Z1099,(R (R Z2483 u80 80) u104 104),(R (R Z5162 u60 60) u124 124),(R Z6849 u68 68)⟩,⟨(R u93 Z1489 93),Z2734,(R (R Z5595 u60 60) u124 124),(R u93 Z1489 93)⟩,⟨Z1818,Z3264,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1818⟩⟩,⟨⟨(R u76 Z544 76),(R u109 Z2318 109),Z3763,(R Z6570 u104 104)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R u49 Z2526 49),(R (R Z5264 u56 56) u120 120),(R Z7312 u104 104)⟩,⟨(R u93 Z1527 93),(R Z2839 u103 103),(R (R Z5677 u60 60) u124 124),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z3337,(R Z6008 u68 68),(R u45 (R u39 Z1886 39) 45)⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z2116 109),Z3531,Z6278⟩,⟨(R Z750 u7 7),(R u109 Z2360 109),Z3880,Z6654⟩,⟨Z1368,(R u49 Z2588 49),(R (R Z5495 u56 56) u120 120),(R Z7653 u88 88)⟩,⟨(R u93 Z1583 93),(R Z3049 u124 124),(R (R Z5771 u60 60) u124 124),(R u93 Z1583 93)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z2204,Z3596,Z6426⟩,⟨(R Z988 u81 81),(R u109 Z2412 109),Z5109,Z6712⟩,⟨(R u76 Z1445 76),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z5548 u60 60) u124 124),Z7840⟩,⟨(R u98 Z1749 98),Z3209,(R (R Z5850 u60 60) u124 124),(R u98 Z1749 98)⟩⟩,⟨⟨(R u76 Z489 76),Z2273,Z3716,(R Z6476 u88 88)⟩,⟨(R Z1143 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z5179 u56 56) u120 120),(R Z6854 u68 68)⟩,⟨(R u93 Z1495 93),Z2778,Z5624,(R u93 Z1495 93)⟩,⟨Z1826,Z3280,Z5939,Z1826⟩⟩,⟨⟨(R u76 Z594 76),(R u109 Z2325 109),Z3795,Z6586⟩,⟨(R Z1304 u81 81),(R u113 Z2549 113),(R (R Z5304 u60 60) u124 124),(R (R Z7504 u88 88) u104 104)⟩,⟨(R u93 Z1532 93),(R u113 Z2933 113),(R (R Z5695 u60 60) u124 124),(R u93 Z1532 93)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z3353,(R Z6020 u68 68),(R u98 (R u70 Z1957 70) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2159,Z3550,Z6366⟩,⟨(R u16 Z787 16),(R u109 Z2365 109),Z3884,Z6668⟩,⟨Z1382,(R u113 Z2602 113),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R Z7770 u104 104)⟩,⟨Z1606,(R u45 (R u29 Z3121 29) 45),(R (R Z5799 u60 60) u124 124),Z1606⟩⟩,⟨⟨(R u72 (R u70 Z289 70) 72),Z2223,Z3618,Z6436⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R u16 Z2450 16),(R (R Z5124 u60 60) u124 124),(R (R Z6798 u68 68) u104 104)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z5573 u56 56) u120 120),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z3234,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩⟩,⟨⟨Z512,(R u76 Z2283 76),Z3733,(R Z6484 u88 88)⟩,⟨Z1155,(R u113 Z2508 113),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R (R Z6859 u68 68) u104 104)⟩,⟨(R u93 Z1499 93),Z2787,Z5642,(R u93 Z1499 93)⟩,⟨Z1836,(R (R Z3311 u120 120) u124 124),(R Z5980 u68 68),Z1836⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R u45 Z2330 45),Z3823,Z6600⟩,⟨Z1322,(R u113 Z2553 113),(R (R Z5440 u60 60) u124 124),(R Z7539 u104 104)⟩,⟨Z1552,Z2991,(R (R Z5705 u60 60) u124 124),Z1552⟩,⟨(R u39 Z1978 39),Z3368,(R Z6028 u68 68),(R u39 Z1978 39)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u98 Z2177 98),Z3577,Z6390⟩,⟨(R (R Z906 u17 17) u20 20),(R u45 Z2385 45),(R (R Z5070 u60 60) u124 124),Z6678⟩,⟨Z1406,(R u113 Z2612 113),(R (R Z5518 u60 60) u124 124),Z7776⟩,⟨(R u16 Z1626 16),(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u16 Z1626 16)⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z2238,Z3649,Z6448⟩,⟨(R u29 Z1044 29),(R u16 Z2455 16),(R (R Z5144 u56 56) u120 120),(R (R Z6820 u68 68) u88 88)⟩,⟨(R u93 Z1484 93),(R u49 Z2682 49),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R u93 Z1484 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z3258,(R (R Z5861 u60 60) u124 124),(R (R Z1813 u97 97) u103 103)⟩⟩,⟨⟨(R u76 Z539 76),(R u109 Z2313 109),Z3756,Z6512⟩,⟨(R Z1196 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5191 u60 60) u124 124),(R Z6865 u68 68)⟩,⟨(R u29 Z1505 29),(R Z2835 u120 120),Z5652,(R u29 Z1505 29)⟩,⟨(R u98 Z1847 98),Z3319,(R (R Z5998 u68 68) u104 104),(R u98 Z1847 98)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2335 45),Z3866,(R Z6616 u104 104)⟩,⟨Z1345,(R u113 Z2557 113),(R (R Z5470 u60 60) u124 124),(R Z7543 u104 104)⟩,⟨(R u29 Z1564 29),(R Z2996 u124 124),(R (R Z5735 u60 60) u124 124),(R u29 Z1564 29)⟩,⟨(R u39 Z1998 39),Z3465,Z6212,(R u39 Z1998 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u39 Z2035 39),Z3500,(R Z6248 u88 88)⟩,⟨(R Z696 u6 6),(R u109 Z2357 109),Z3876,Z6634⟩,⟨Z1355,(R u49 Z2578 49),(R (R Z5490 u56 56) u120 120),Z7598⟩,⟨(R u93 Z1580 93),(R Z3046 u124 124),(R (R Z5749 u56 56) u120 120),(R u93 Z1580 93)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z2191,Z3589,(R Z6418 u104 104)⟩,⟨(R (R Z959 u17 17) u20 20),(R u45 Z2398 45),(R (R Z5099 u60 60) u124 124),Z6700⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R u113 Z2617 113),(R (R Z5538 u56 56) u120 120),(R Z7798 u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),Z3198,(R (R Z5840 u60 60) u124 124),(R (R Z1656 u80 80) u88 88)⟩⟩,⟨⟨Z478,(R (R Z2268 u12 12) u60 60),Z3688,(R Z6466 u88 88)⟩,⟨Z1108,(R Z2484 u80 80),(R (R Z5174 u56 56) u120 120),(R Z6850 u68 68)⟩,⟨(R u93 Z1491 93),Z2754,(R (R Z5605 u60 60) u124 124),(R u93 Z1491 93)⟩,⟨Z1823,Z3267,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1823⟩⟩,⟨⟨(R u76 Z545 76),(R u109 Z2320 109),Z3767,(R Z6572 u104 104)⟩,⟨Z1254,(R u49 Z2527 49),(R (R Z5265 u60 60) u124 124),Z7323⟩,⟨(R u93 Z1528 93),Z2893,(R (R Z5689 u56 56) u120 120),(R u93 Z1528 93)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3339,(R Z6010 u68 68),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u109 Z2122 109),Z3540,Z6280⟩,⟨(R Z773 u80 80),(R u109 Z2361 109),Z3881,Z6656⟩,⟨Z1369,(R u49 Z2589 49),(R (R Z5496 u60 60) u124 124),(R (R Z7660 u88 88) u104 104)⟩,⟨(R u93 Z1591 93),(R Z3050 u124 124),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R u93 Z1591 93)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z2209,Z3613,Z6428⟩,⟨(R u84 Z1019 84),(R u109 Z2421 109),(R (R Z5111 u56 56) u120 120),(R Z6766 u68 68)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z2651 u20 20) u56 56),(R (R Z5556 u60 60) u124 124),Z7851⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z3211,(R (R Z5851 u60 60) u124 124),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u76 Z497 76),(R u76 Z2275 76),Z3719,(R Z6478 u88 88)⟩,⟨Z1148,(R u49 Z2490 49),(R (R Z5180 u60 60) u124 124),(R (R Z6856 u68 68) u104 104)⟩,⟨(R u93 Z1496 93),Z2780,(R (R Z5635 u60 60) u124 124),(R u93 Z1496 93)⟩,⟨Z1827,(R (R Z3289 u56 56) u60 60),(R Z5966 u68 68),Z1827⟩⟩,⟨⟨(R u76 Z601 76),(R u109 Z2326 109),Z3799,Z6588⟩,⟨Z1307,(R u113 Z2550 113),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R Z7514 u104 104)⟩,⟨(R u93 Z1533 93),(R u113 Z2934 113),Z5696,(R u93 Z1533 93)⟩,⟨(R u98 Z1967 98),Z3355,(R Z6022 u68 68),(R u98 Z1967 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2161 u34 34),Z3563,Z6368⟩,⟨(R u16 Z793 16),Z2382,Z3885,Z6672⟩,⟨Z1383,(R u113 Z2603 113),(R (R Z5506 u60 60) u124 124),(R Z7771 u104 104)⟩,⟨(R u16 Z1620 16),(R u109 (R u93 Z3141 93) 109),Z5800,(R u16 Z1620 16)⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z2225,Z3619,Z6438⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z2452,Z5126,(R Z6799 u68 68)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R u84 Z2664 84),(R (R Z5574 u60 60) u124 124),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u39 Z1770 39),Z3235,(R (R Z5858 u56 56) u120 120),(R u39 Z1770 39)⟩⟩,⟨⟨Z528,(R u76 Z2286 76),Z3735,(R Z6486 u88 88)⟩,⟨(R Z1172 u7 7),(R u113 Z2511 113),(R (R Z5188 u56 56) u120 120),(R (R Z6861 u68 68) u104 104)⟩,⟨(R u29 Z1501 29),(R u39 Z2803 39),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u29 Z1501 29)⟩,⟨Z1837,(R (R Z3312 u120 120) u124 124),(R (R Z5984 u68 68) u88 88),Z1837⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R u45 Z2331 45),Z3830,(R Z6608 u104 104)⟩,⟨Z1323,(R u113 (R u98 Z2554 98) 113),Z5442,(R Z7540 u104 104)⟩,⟨(R u29 Z1554 29),(R Z2993 u124 124),(R (R Z5706 u60 60) u124 124),(R u29 Z1554 29)⟩,⟨(R u39 Z1982 39),Z3370,Z6178,(R u39 Z1982 39)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2178,Z3578,Z6400⟩,⟨(R (R Z907 u17 17) u20 20),(R u45 (R u39 Z2393 39) 45),Z5088,Z6680⟩,⟨Z1407,(R u113 Z2613 113),Z5526,Z7777⟩,⟨Z1628,Z3158,(R (R Z5814 u60 60) u124 124),Z1628⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z2242,Z3651,(R Z6458 u88 88)⟩,⟨(R u93 Z1070 93),Z2456,(R (R Z5145 u60 60) u124 124),(R (R (R Z6821 u68 68) u88 88) u104 104)⟩,⟨(R u93 Z1485 93),(R u113 Z2708 113),(R (R Z5583 u56 56) u120 120),(R u93 Z1485 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z3260,Z5862,(R (R Z1814 u97 97) u103 103)⟩⟩,⟨⟨(R u76 Z541 76),(R u109 Z2314 109),Z3758,Z6520⟩,⟨Z1203,Z2522,(R (R Z5219 u60 60) u124 124),(R Z6872 u68 68)⟩,⟨(R u29 Z1507 29),(R (R Z2836 u103 103) u120 120),(R (R Z5659 u56 56) u120 120),(R u29 Z1507 29)⟩,⟨(R u98 Z1858 98),Z3320,(R (R Z6000 u68 68) u104 104),(R u98 Z1858 98)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R u45 Z2337 45),Z3868,(R Z6620 u104 104)⟩,⟨Z1347,(R u113 (R u98 Z2558 98) 113),Z5474,(R Z7544 u104 104)⟩,⟨(R u29 Z1566 29),(R Z2998 u124 124),(R (R Z5739 u56 56) u120 120),(R u29 Z1566 29)⟩,⟨(R u39 (R Z2001 u7 7) 39),Z3471,Z6220,(R u39 (R Z2001 u7 7) 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11977 ok11977)
