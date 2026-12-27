import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 891797948437413910) (lf 57349)) (node (lf 6241361941) (lf 139651064332414) (lf 9076590800270807924758) (lf 6241361941)) (node (lf 864792845495992488) (lf 9297870667660967264284) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820701) (lf 105564793733166) (lf 6241820701) (lf 6241820701))) (node (node (lf 13355835527) (lf 3178821) (lf 1130512370469748792) (lf 13355835527)) (node (lf 127005338443943) (lf 105558217089088) (lf 9445804913718660546598) (lf 127005338443943)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 100063075106870) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722761) (lf 3277175) (lf 1153051255569743899) (lf 9597722761)) (node (lf 8707709976289488486564) (lf 138551552344176) (lf 9076770970644182138950) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 7896161313535881281566) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485231) (lf 138552693194836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985504407) (lf 85768349966364) (lf 9003074034455920082956) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 9297942723055982067736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 16912810108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 972862741059141644) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1204359) (lf 3490077) (lf 891802896575283236) (lf 1204359)) (node (lf 8191210140077751713934) (lf 94568939520044) (lf 9445705825730765193238) (lf 8191210140077751713934)) (node (lf 1564851) (lf 94568469331996) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 11677728814) (lf 17114587351) (lf 17114587351))) (node (node (lf 10268778629) (lf 3490125) (lf 1130522266879852612) (lf 10268778629)) (node (lf 101716705222823) (lf 1144019869408149568) (lf 9076689893756261417008) (lf 101716705222823)) (node (lf 141300197728433) (lf 783718704742776862) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577798375) (lf 1144019866924712000) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3506559) (lf 7969669054559328321544) (lf 12013723795)) (node (lf 105015240155303) (lf 7084252369413516525592) (lf 9445804952201567518828) (lf 105015240155303)) (node (lf 100344827939107644646129676) (lf 138549069316126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111225898279995991999184944) (lf 17046683760) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 9445561706144642564110) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 864774696439644184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 810742498443296812) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 1130500273023090702) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 1130531060959739942) (lf 4630618117)) (node (lf 1351843) (lf 95662612439086) (lf 8707745998485074772004) (lf 1351843)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 9371810779537410097204) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 1044943975603830854) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 7516815395) (lf 8560172056890246201400) (lf 6789194545579406164104)) (node (lf 1728707) (lf 6715398556030482104350) (lf 1728707) (lf 1728707)) (node (lf 1621357445551784008) (lf 12885819456) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117108257235091) (lf 819744752580083736) (lf 8707745983091911983112) (lf 117108257235091)) (node (lf 62126769446957) (lf 7895918115857467949080) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 864790095776448564) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1130494775062216712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945329673) (lf 89620801650718) (lf 8707601874500905631764) (lf 48929945329673)) (node (lf 101717107859607) (lf 1134990677303197720) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564360344) (lf 963864884029259820) (lf 14564360344) (lf 14564360344)) (node (lf 70926889525345) (lf 698140415546802196) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1130522265537675312) (lf 1006706695)) (node (lf 99517413499013) (lf 12080144436) (lf 9445525690541763067942) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 105563585773596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315726437) (lf 7822284278442500816950) (lf 7315726437) (lf 7315726437))) (node (node (lf 1215997190170861578) (lf 3260777) (lf 1153059507812696152) (lf 1215997190170861578)) (node (lf 24741897609229) (lf 1135024762163740739) (lf 8781541999571487998020) (lf 24741897609229)) (node (lf 1630279) (lf 864777994974527518) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 14227767372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 1135014318682636312) (lf 8707529812508821061644) (lf 7822230220957683957892)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 1376328) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310323383) (lf 1071941932593037320) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119309428007049) (lf 95668787241006) (lf 9003074038853966594068) (lf 119309428007049)) (node (lf 35737953558553) (lf 10201464856) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 810743595539005486) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 1044920335634071572) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 1130531059885998102) (lf 155655)) (node (lf 846763051944411276) (lf 878297596391964716) (lf 7969876227838769135638) (lf 846763051944411276)) (node (lf 864792845361676440) (lf 963862689703706652) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353237) (lf 95663954690094) (lf 16980353237) (lf 16980353237))) (node (node (lf 7305658333200028598407) (lf 3293509) (lf 1062950677531951160) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 105564055797824) (lf 8707691961886615994416) (lf 100617059360903)) (node (lf 17114325167) (lf 9371909845535072895004) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 12214730806) (lf 1892455) (lf 1892455))) (node (node (lf 1171593) (lf 3375485) (lf 1108016360619688046) (lf 1171593)) (node (lf 8707709976289488437388) (lf 16913031292) (lf 9003074066341757288518) (lf 8707709976289488437388)) (node (lf 12101532535098123534404) (lf 9298113863140357341214) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911023) (lf 1135024762163822678) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 10940022812) (lf 9002677718788222386190) (lf 118209782161559)) (node (lf 134702322573461) (lf 98966247473176) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 7084333445201925619756) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852565098911132447113276) (lf 1062934733606715404) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335435) (lf 3178785) (lf 1062939682415673380) (lf 1335435)) (node (lf 4362330137) (lf 94565516730412) (lf 7231871364596804927524) (lf 4362330137)) (node (lf 1466539) (lf 783712101901647900) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 138550143057966) (lf 17114587295) (lf 17114587295))) (node (node (lf 756688309476966532) (lf 3473749) (lf 1130533261996294212) (lf 756688309476966532)) (node (lf 128105521160359) (lf 117660831105096) (lf 8781623053369664536624) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 92369580851230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 116561118134336) (lf 16040911047) (lf 16040911047))) (node (node (lf 29138736029715) (lf 734172511369134104) (lf 8707601867903835865096) (lf 29138736029715)) (node (lf 131403384971407) (lf 7895909108658213191704) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663119) (lf 94569274867756) (lf 1663119) (lf 1663119)) (node (lf 1990771) (lf 129752774959212) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 819744752982736926) (lf 8707745986390446866446) (lf 13745439023113)) (node (lf 31339772796951) (lf 864774698855563288) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106505241) (lf 7084369473998944649260) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099734106334) (lf 1130511268139532302) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 1130534359494672422) (lf 9463472261)) (node (lf 1351717) (lf 95665028186147) (lf 8560181053094384680996) (lf 1351717)) (node (lf 8389107757) (lf 819740898920677404) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 12080218164) (lf 1925351) (lf 1925351))) (node (node (lf 11610988683) (lf 3473761) (lf 1071965573368102982) (lf 11610988683)) (node (lf 8560118009301034123400) (lf 138551552344140) (lf 8560181064089500958776) (lf 8560118009301034123400)) (node (lf 55531042086981) (lf 95668115193886) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542568) (lf 139650862661696) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339658901) (lf 89620398800920) (lf 9445615746041636225032) (lf 99516339658901)) (node (lf 1369155863667154988) (lf 783718704340123672) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 64327135043605) (lf 12080971828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1130504670667014152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5973155865) (lf 86868935335966) (lf 9445525680646158417940) (lf 5973155865)) (node (lf 135801968418983) (lf 116558433779736) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 1135001672419475500) (lf 761883) (lf 761883)) (node (lf 141304359002305) (lf 1130494775867523092) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 1062946277337956400) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 864791188510081078) (lf 7969876236634862157862) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 963856087936204828) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 9298023804341949300790) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171595) (lf 3309933) (lf 1130534363923857512) (lf 1171595)) (node (lf 59926403915789) (lf 786499) (lf 8707836088069808390212) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 864777997390446622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590573) (lf 786508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 107213659275292) (lf 7969786150348663422988) (lf 30238650343447)) (node (lf 12282388627) (lf 94568200896536) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1376332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280234678) (lf 1153059502443986952) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878684850667656) (lf 11275624520) (lf 7969732112650693017622) (lf 972878684850667656)) (node (lf 1405158271937331224) (lf 139648178307096) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 7084369475098456277038) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 1130534358286712852) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 1130534358420930582) (lf 286739)) (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 7969885235038023893014) (lf 8117414155484147122316)) (node (lf 516123) (lf 1134999475544096796) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 954858784957300782) (lf 1826911) (lf 1826911))) (node (node (lf 9740205143286557491204) (lf 3227975) (lf 1130538758749208632) (lf 9740205143286557491204)) (node (lf 8486322024707362447522) (lf 107215269527616) (lf 9445561724836340236336) (lf 8486322024707362447522)) (node (lf 4362575929) (lf 1144000075715575836) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 12885491776) (lf 7047274535) (lf 7047274535))) (node (node (lf 1450121) (lf 3473789) (lf 1153059509691744372) (lf 1450121)) (node (lf 61026184060967) (lf 1144052854756982908) (lf 9003074076237361938520) (lf 61026184060967)) (node (lf 1925323) (lf 9298122870339612098590) (lf 1925323) (lf 1925323)) (node (lf 62129856946225) (lf 139652339056726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488007) (lf 1144003926019784732) (lf 7231862345302922264590) (lf 100615985488007)) (node (lf 134702591025317) (lf 819738700165857304) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 783720899605282860) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 1107970729880502284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 1130500274633703462) (lf 7158066364012550996100)) (node (lf 6509797401) (lf 1135001675037114412) (lf 9445525689442251440164) (lf 6509797401)) (node (lf 2056363) (lf 783712103512260636) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695256) (lf 819754094670823476) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 13624254603) (lf 3424599) (lf 1098986071620747332) (lf 13624254603)) (node (lf 128104984289445) (lf 589891) (lf 9003074054247129382960) (lf 128104984289445)) (node (lf 1597507) (lf 6641602572536254922782) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 963875880890449984) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 7231916385199915925512) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 9297861658262689251352) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1958111) (lf 810743601713020974) (lf 1958111) (lf 1958111)) (node (lf 16577880275) (lf 698136016694919176) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410071) (lf 89620801454110) (lf 7969885230639977381902) (lf 3825410071)) (node (lf 65424633258023) (lf 963853888912949272) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 7822284272944942678060) (lf 53332287234073) (lf 53332287234073)) (node (lf 9408965512754617893054) (lf 1130522263255973902) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 1153059504457252902) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 11678277678) (lf 9445705833427346587684) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 100066027552796) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 98963563479092) (lf 1990891) (lf 1990891))) (node (node (lf 11611119757) (lf 3162467) (lf 1130538759688732742) (lf 11611119757)) (node (lf 11745468587) (lf 116555749425219) (lf 9076861034940148318264) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 810734800788160542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 14362001480) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 954846689523949592) (lf 9445624753240890982408) (lf 117110136316053)) (node (lf 106114751783081) (lf 92369178066968) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974708232082422267924) (lf 12215189558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975260727) (lf 1130512367248523272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 101715094462613) (lf 13087522846) (lf 8560172037099036901396) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 963853890657894424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 963864884700430380) (lf 680011) (lf 680011)) (node (lf 141304291885248) (lf 1130504671472320532) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 1098975076504469552) (lf 4764917767)) (node (lf 1368103) (lf 954863182198366262) (lf 9076680881059448520742) (lf 1368103)) (node (lf 8523341879) (lf 963856087936237596) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 12214403126) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 3375473) (lf 1130538761970434152) (lf 11745353871)) (node (lf 97318390243469) (lf 138551552344160) (lf 9003074065242245660740) (lf 97318390243469)) (node (lf 15503777927) (lf 86867861635102) (lf 15503777927) (lf 15503777927)) (node (lf 138554371817644) (lf 16912449612) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 7305793435686459179020) (lf 47832447049751)) (node (lf 29140480991253) (lf 6715398552731947221016) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 117659019247702) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 738675560435449868) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 11275624560) (lf 8781397859094644441110) (lf 253979)) (node (lf 101717107974297) (lf 6420178592157042720796) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 819750796135940142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1153059503249293332) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 747687708499165220) (lf 1204357)) (node (lf 855771350710796430) (lf 94568939356204) (lf 8707836062781040951318) (lf 855771350710796430)) (node (lf 1548467) (lf 7822194192156302082076) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 117659421818926) (lf 8523604055) (lf 8523604055))) (node (node (lf 1188989885655097348) (lf 3375437) (lf 1130512371275055172) (lf 1188989885655097348)) (node (lf 97318121824421) (lf 1135012670153392192) (lf 8707746005082144538672) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 138548935098396) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798663) (lf 105559559340096) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 3383707) (lf 8707529810309797806088) (lf 3422740499)) (node (lf 61026049777679) (lf 756690509505986584) (lf 9445840970003470270552) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 1134993975838244894) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695729) (lf 16912449632) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 107213659291678) (lf 9445480641351349747726) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 100065759117336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 810742496027377708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70927023792239) (lf 738675560569667598) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 891803996086911014) (lf 2483101701)) (node (lf 1297089471254331416) (lf 864786796906020910) (lf 9445561718239270469668) (lf 1297089471254331416)) (node (lf 4362575925) (lf 810733699934355484) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 7896071253637961613364) (lf 827459) (lf 827459))) (node (node (lf 1155085) (lf 3359067) (lf 1153059506470518852) (lf 1155085)) (node (lf 101716705222793) (lf 116553870311491) (lf 9076897059339120836656) (lf 101716705222793)) (node (lf 680003) (lf 774706003769131038) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 105560633245760) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83418980840614172431630340) (lf 783715955561054232) (lf 9445561702846107680776) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 6420178589958019465240) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 95668786692142) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 698140414741495816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677893641) (lf 954852741804097566) (lf 9076770939857856561166) (lf 1677893641)) (node (lf 93696104730988573316399126) (lf 954846689524023320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374647448) (lf 9371810775139363586092) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841345) (lf 1071941932995690510) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 1130511270421233712) (lf 13221666949)) (node (lf 125905692598437) (lf 954862082686738484) (lf 6789194543922755797030) (lf 125905692598437)) (node (lf 16980091061) (lf 7822284264148849655836) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 12080513076) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 3342691) (lf 1062968269717995608) (lf 25840603750411)) (node (lf 15772016811) (lf 1135023662652096579) (lf 9445840952411284226104) (lf 15772016811)) (node (lf 116561454579844) (lf 7084369466302363254814) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941613) (lf 16912449608) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 9445777875628221857800) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 6715389545532692463640) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237829) (lf 105564391473216) (lf 121510599237829) (lf 121510599237829)) (node (lf 13798700558169410289718) (lf 1044920334828765192) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007063) (lf 1144003926154002462) (lf 8560262109091584475156) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 83570400690200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1144008871808598060) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 891797948303196180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1153059505128341552) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 13087719478) (lf 8560262118987189125158) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 1144000075715411996) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 963870383332311094) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3482023) (lf 1099008061853302892) (lf 11745222795)) (node (lf 103915460010125) (lf 1335408) (lf 9445804930211334963268) (lf 103915460010125)) (node (lf 40136939708425) (lf 86867861667870) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 1135023662652194900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421443301523) (lf 878307490923020316) (lf 7969885229540465754124) (lf 87421443301523)) (node (lf 64325255864341) (lf 7822203197156533583896) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 138549740404832) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 882790748511567884) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 138549740724348) (lf 7969786155846221561878) (lf 1269907)) (node (lf 106115288703145) (lf 7895918118056491204636) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 864786790799114286) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 1130500273559961622) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 1130512368188047382) (lf 90117)) (node (lf 4093878285) (lf 783720896249823267) (lf 7969822184643240591382) (lf 4093878285)) (node (lf 864792845495992472) (lf 774711505353801756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 9371810776238875213870) (lf 8389369933) (lf 8389369933))) (node (node (lf 11208417415) (lf 3195205) (lf 1130522266074546232) (lf 11208417415)) (node (lf 100616656707719) (lf 107215269232704) (lf 7231952435987167510576) (lf 100616656707719)) (node (lf 12819292319) (lf 963856088607408156) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 12214599734) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879440525) (lf 3449251) (lf 1153051255569866860) (lf 11879440525)) (node (lf 8707655931444491223180) (lf 139651063988336) (lf 9445705852119044259910) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 954849988864278558) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 139652204838996) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 107212853477404) (lf 9076861010750892507148) (lf 118208171548823)) (node (lf 101716973740197) (lf 9371729699350954491928) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 17047027838) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419772) (lf 1130522263121756172) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 3522845) (lf 1130512369127571492) (lf 1335431)) (node (lf 2080612377) (lf 94564442988588) (lf 8707908120375079010326) (lf 2080612377)) (node (lf 1564843) (lf 9297933718055750565916) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1135002771931267118) (lf 14967038111) (lf 14967038111))) (node (node (lf 11342520453) (lf 3375445) (lf 1044942876092203076) (lf 11342520453)) (node (lf 97318121824393) (lf 1144019866924638272) (lf 9445624775231123537968) (lf 97318121824393)) (node (lf 141300197695665) (lf 864783498035593246) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257863) (lf 7896161332227578953792) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707538817509052563464) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 702645109585575960) (lf 9076897092324469669996) (lf 97318524477583)) (node (lf 12249124504285601103884) (lf 139648580960286) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132323242032) (lf 1144052852273938544) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 7305793436785970806798) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 7822284261949826400280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 98967589650476) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953199) (lf 1130504671069667342) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 1062940781927301158) (lf 2483200005)) (node (lf 1368227) (lf 107214061273134) (lf 8781532974780047196196) (lf 1368227)) (node (lf 4094074909) (lf 9297969746852769595420) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 12080185396) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 1130531063107223622) (lf 9887797112474035109892)) (node (lf 8560118009301034123428) (lf 13087146060) (lf 9002893914660080746552) (lf 8560118009301034123428)) (node (lf 1613893) (lf 783713201681711134) (lf 1613893) (lf 1613893)) (node (lf 15638249700) (lf 1135012667536048192) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516339626131) (lf 864780748853870616) (lf 8781532959386884407304) (lf 99516339626131)) (node (lf 1369129474381430828) (lf 711652310450946072) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327403610181) (lf 98967321378868) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 792718755695558664) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846101) (lf 86867861594142) (lf 9002758786880050085908) (lf 48932092846101)) (node (lf 135802102669479) (lf 1143997876692156440) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 94564443062316) (lf 778333) (lf 778333)) (node (lf 70926889525313) (lf 1130485979774369812) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 1044931880975925296) (lf 1543577607)) (node (lf 125906229502117) (lf 13087703092) (lf 7231952430489609371686) (lf 125906229502117)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 7896071254737473241142) (lf 7852597349) (lf 7852597349))) (node (node (lf 1215997190170861574) (lf 3309929) (lf 1062977065811017832) (lf 1215997190170861574)) (node (lf 26941055082509) (lf 10939662432) (lf 9076689904751377694788) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 7822284265248361283614) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129722466349) (lf 1135023662652096588) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309060) (lf 711654507528044572) (lf 6789140486433576091660) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 7895981166252251250712) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 138549740404808) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 1130534357481406472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828746454143238280) (lf 107214062026798) (lf 9076861015148939018260) (lf 828746454143238280)) (node (lf 35737953542169) (lf 1134990677303492632) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 810743596881182766) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1130531059751780372) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 1062934734277804054) (lf 548871)) (node (lf 990878240020267148) (lf 810742495423397932) (lf 8560172038198548529174) (lf 990878240020267148)) (node (lf 499763) (lf 92369446502428) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 95665028431918) (lf 14832803997) (lf 14832803997))) (node (node (lf 1122313) (lf 3342661) (lf 1130533261190987832) (lf 1122313)) (node (lf 127005875364007) (lf 105559559266368) (lf 8781478938181588418608) (lf 127005875364007)) (node (lf 17114325151) (lf 85769423945756) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 138550679928886) (lf 7449944167) (lf 7449944167))) (node (node (lf 1450127) (lf 3391869) (lf 1130538762373087342) (lf 1450127)) (node (lf 1433647) (lf 17046986878) (lf 9076861042636729712710) (lf 1433647)) (node (lf 1663051) (lf 9371900839435329765406) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 14362214486) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488019) (lf 10469531676) (lf 6124994650483552600078) (lf 100615985488019)) (node (lf 103916265447589) (lf 9371756720948718764056) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 783720898263105580) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 1130533258238197772) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3244321) (lf 1071946881670430756) (lf 1597579)) (node (lf 6509813785) (lf 107213927350316) (lf 7969741127546529169444) (lf 6509813785)) (node (lf 1466523) (lf 783712102170083356) (lf 1466523) (lf 1466523)) (node (lf 6510338137) (lf 139649654702126) (lf 6510338137) (lf 6510338137))) (node (node (lf 1006739467) (lf 3539285) (lf 1071964473856475204) (lf 1006739467)) (node (lf 128104447402121) (lf 7516782627) (lf 9076770958549554233392) (lf 128104447402121)) (node (lf 1153027620231151792) (lf 11275583518) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 9298113881832055013440) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 878287699444989976) (lf 7231871349203642138632) (lf 29139004465171)) (node (lf 131404458746023) (lf 702645111196188696) (lf 131404458746023) (lf 131404458746023)) (node (lf 1827015) (lf 94569274900524) (lf 1827015) (lf 1827015)) (node (lf 7986913395) (lf 130852286586990) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 864780749256523806) (lf 8781532962685419290638) (lf 31337759301653)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 7896026213243641315372) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106302) (lf 891797947900542990) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 1130537658029604902) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 95668451278894) (lf 8707755005684329529380) (lf 10773132750418740527108)) (node (lf 8389107741) (lf 819740899189112860) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 954862083492184116) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3490145) (lf 1130534361642156102) (lf 95118293049483)) (node (lf 8560118009301034107016) (lf 139646433067075) (lf 9445624779629170049080) (lf 8560118009301034107016)) (node (lf 46734412128261) (lf 7084360459103108497438) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638249640) (lf 9372081002112122585152) (lf 15638249640) (lf 15638249640))) (node (node (lf 117108525703317) (lf 83567984533528) (lf 7969885227341442498568) (lf 117108525703317)) (node (lf 97318524526761) (lf 864783497632940056) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632900) (lf 864791195288076342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 882790748243132424) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 107212987826206) (lf 8707691946493453205524) (lf 48932092846089)) (node (lf 135801968418967) (lf 9298113859841822457880) (lf 135801968418967) (lf 135801968418967)) (node (lf 778323) (lf 954857685445673004) (lf 778323) (lf 778323)) (node (lf 17249059068) (lf 792718756500865044) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 1130533260654116912) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 100066497462326) (lf 8560172046994641551398) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 10469572636) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 9371810780636921724982) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 3162479) (lf 1099005862830047336) (lf 10671480967)) (node (lf 90673421238059478307651620) (lf 1597536) (lf 9076770969544670511172) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 105563719991326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554371817700) (lf 138546787385420) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 47830836387863) (lf 878296495806578716) (lf 9445525676248111906828) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 9297933715856727310360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 139649252048972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 698136016963354636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850651272) (lf 13087604808) (lf 6494001593950499291158) (lf 972878684850651272)) (node (lf 1405158271937314840) (lf 9372080980121890029592) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 819750794525327406) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 1130537656821645332) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 1130537656955863062) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 878307491996762156) (lf 8560181045397803286550) (lf 1302559)) (node (lf 417835) (lf 6641602571436743295004) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 116559910174766) (lf 6510338135) (lf 6510338135))) (node (node (lf 1188989884648439812) (lf 3293511) (lf 1153059505665212472) (lf 1188989884648439812)) (node (lf 8486285992611741450374) (lf 12886237248) (lf 7305793455477668479024) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 10469900316) (lf 4362543153) (lf 4362543153)) (node (lf 7986864231) (lf 1144019866924679232) (lf 7986864231) (lf 7986864231))) (node (node (lf 96766553849992) (lf 3506557) (lf 1153059509825962102) (lf 96766553849992)) (node (lf 61026184060943) (lf 1144052852273938499) (lf 9076861052532334362712) (lf 61026184060943)) (node (lf 1663115) (lf 9371909846634584522782) (lf 1663115) (lf 1663115)) (node (lf 62129856913457) (lf 917600) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532423) (lf 1144021518205829148) (lf 7969732108252646506510) (lf 118208171532423)) (node (lf 134702591025301) (lf 7896026202248525037592) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 783720900679024684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 1153059502712422412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1130504672680280102) (lf 1089541)) (node (lf 6510092317) (lf 1135014320024813612) (lf 7231952429390097743908) (lf 6510092317)) (node (lf 2056347) (lf 783712104586002460) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 100067638165556) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3490135) (lf 1130537660042870852) (lf 11476787339)) (node (lf 101716168319113) (lf 1597512) (lf 9076861030542101807152) (lf 101716168319113)) (node (lf 565315) (lf 7084324430306089467934) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 117660629778496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 107213659242520) (lf 8707655911099364409352) (lf 29139004465157)) (node (lf 8781505959783715651726) (lf 9371648634557661675544) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958031) (lf 819750800967778350) (lf 1958031) (lf 1958031)) (node (lf 16577880243) (lf 1130481580922486792) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893719) (lf 89620801486878) (lf 8560181040999756775438) (lf 5972893719)) (node (lf 65424633159703) (lf 10201137176) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 7896071249239915102252) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105473) (lf 1044920335231418382) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 828759098861748272) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 9076861023945032040484) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 9371765730346996776988) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 12080382004) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3195235) (lf 1153059506604736582) (lf 95118293049477)) (node (lf 11611234443) (lf 14228414548) (lf 9445795916415010439224) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 810734801861902366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 786504) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 954870333587488792) (lf 8560262102494514708488) (lf 99516339626117)) (node (lf 11879702697) (lf 92369178198040) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726246480931749908) (lf 105564391145536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975162423) (lf 972852292208517128) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 119307280507029) (lf 1134996726899245086) (lf 7969885233938512265236) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 94565516967980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249059008) (lf 882786895388696596) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1130537658700693552) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 100066497658934) (lf 9445615762534310641702) (lf 10846928735012479320070)) (node (lf 4228243487) (lf 85768350040092) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 12214435894) (lf 15906709733) (lf 15906709733))) (node (node (lf 1302671) (lf 3408241) (lf 1153059508886437992) (lf 1302671)) (node (lf 130304007577765) (lf 139648916504672) (lf 9076861041537218084932) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 10603790366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 17046683724) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84022336846697872777953286) (lf 819740898585133084) (lf 7969876222341210996748) (lf 84022336846697872777953286)) (node (lf 64324987412517) (lf 7084333434206809341976) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 14362673238) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 747682759690207244) (lf 1040507) (lf 1040507))) (node (node (lf 221203) (lf 13087604848) (lf 6789194535126662774806) (lf 221203)) (node (lf 106115288719529) (lf 6641539521041959993372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 819750797209681966) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 738675561106538518) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 792723704772952100) (lf 1335429)) (node (lf 999886538786652302) (lf 107213927055404) (lf 8781623039076013375510) (lf 999886538786652302)) (node (lf 1548459) (lf 7895981168451274506268) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9298122879135705120814) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778631) (lf 3391821) (lf 972885277557686299) (lf 10268778631)) (node (lf 101716168335525) (lf 1135012667535679552) (lf 9445615768031868780592) (lf 101716168335525)) (node (lf 141300197744825) (lf 139648446742556) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798631) (lf 105560633081920) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 6124994647185017716744) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 6346382606463792283672) (lf 9076861061328427384936) (lf 91277957943850287122169894)) (node (lf 12249052438445024641036) (lf 1144001175227203614) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 70926084186161) (lf 17046683744) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 774708756708950046) (lf 7969786151448175050766) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 9297978751853001097240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 7822230229749414133804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634747966) (lf 747682759824424974) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1130512369261789222) (lf 4630585349)) (node (lf 1297089473536049176) (lf 878307492130979886) (lf 7305793448880598712356) (lf 1297089473536049176)) (node (lf 4362575917) (lf 7822230220953321111580) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 864790090944610356) (lf 843843) (lf 843843))) (node (node (lf 24740957888523) (lf 3391835) (lf 972886377069330459) (lf 24740957888523)) (node (lf 128105521225897) (lf 10939531340) (lf 9445831940813982957616) (lf 128105521225897)) (node (lf 1614019) (lf 774706004842872862) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040712) (lf 12885688384) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840616371656237060) (lf 878297595049787416) (lf 7305793433487435923464) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 6641539518842936737816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 95668786823214) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 1130485978969063432) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825410069) (lf 954849988058832926) (lf 9076861011850404134926) (lf 3825410069)) (node (lf 101717107957927) (lf 963853888912982040) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647448) (lf 94563100852268) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023743073) (lf 1130534357884059662) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 891809493645049904) (lf 13221798021)) (node (lf 99517145063557) (lf 98966986031156) (lf 7969786164642314584102) (lf 99517145063557)) (node (lf 12684992669) (lf 7896071240443822080028) (lf 12684992669) (lf 12684992669)) (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603))) (node (node (lf 9961448981879698046982) (lf 3178857) (lf 1130533263338471512) (lf 9961448981879698046982)) (node (lf 8633859947400709554314) (lf 1144030862041055299) (lf 7969885260326791331908) (lf 8633859947400709554314)) (node (lf 125357547602052) (lf 819741998700740638) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478797) (lf 17046683720) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 9003074032256896827400) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 7084324427007554584600) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 1135012670488936512) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310421719) (lf 1130531058946473992) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094446217) (lf 1144021518340046878) (lf 9002983966861419020308) (lf 101715094446217)) (node (lf 1515577) (lf 10201333784) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 11543642156) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 1130512368053829652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 882806692436803640) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 1135007169977540662) (lf 8781623047872106397734) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7896161312436369653788) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 117659958689846) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3277173) (lf 1130537662727225452) (lf 10671480967)) (node (lf 130304812884133) (lf 917571) (lf 9445831951809099235396) (lf 130304812884133)) (node (lf 57730333745223) (lf 86868935409694) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438291503) (lf 1144030862041153620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615582834835) (lf 89620667236380) (lf 8560181039900245147660) (lf 100615582834835)) (node (lf 64324987297813) (lf 7895990173451506008088) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 139649252048992) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1130511268005314572) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 138551552704636) (lf 8707655918795945803798) (lf 1269899)) (node (lf 106115288703129) (lf 711654509474201628) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 7822284274044454305838) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 1130504671606538262) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 1130522263792844822) (lf 155653)) (node (lf 6241361933) (lf 783720904101576748) (lf 8707691947592964833302) (lf 6241361933)) (node (lf 833265998702641304) (lf 783718704608559132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241755165) (lf 954858784151896110) (lf 6241755165) (lf 6241755165))) (node (node (lf 13355901063) (lf 3227973) (lf 1044936279022436408) (lf 13355901063)) (node (lf 127005875314855) (lf 954868679756505152) (lf 7305739412282139934768) (lf 127005875314855)) (node (lf 17114325175) (lf 963856089681149980) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 1135007169977778230) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171597) (lf 3187075) (lf 1153059509154873452) (lf 1171597)) (node (lf 8707709976289488486540) (lf 16912769148) (lf 8707908146763358076998) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 954849989938020382) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 117655261151318) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615582834823) (lf 89620667564060) (lf 9445795892225754628108) (lf 100615582834823)) (node (lf 101716973740181) (lf 810731502253277208) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1144052855092527228) (lf 122610110881991) (lf 122610110881991)) (node (lf 114852675792889672658288700) (lf 1044920335097200652) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3408159) (lf 972867689868099620) (lf 1597575)) (node (lf 4362330141) (lf 107213927219244) (lf 9076861016248450646038) (lf 4362330141)) (node (lf 1564827) (lf 9371720694350722990108) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 1144009971320225838) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325701) (lf 3391829) (lf 1130531062973005892) (lf 92919001325701)) (node (lf 128104984289447) (lf 1144021520621748288) (lf 8560262124484747264048) (lf 128104984289447)) (node (lf 869299194305118384) (lf 963862689837924382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 954868680561950784) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 107212852977692) (lf 9076473698983914684424) (lf 1220629)) (node (lf 131403519221927) (lf 702645109854011416) (lf 9445831973799331790956) (lf 131403519221927)) (node (lf 1663175) (lf 783720904437121068) (lf 1663175) (lf 1663175)) (node (lf 13577380161132323209264) (lf 139654889193596) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1253401) (lf 810737553727979550) (lf 7969876223440722624526) (lf 1253401)) (node (lf 1499191) (lf 7896071238244798824472) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9297969755648862617644) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358887647) (lf 882790748645785614) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 1130533259983028262) (lf 4630683653)) (node (lf 1400995) (lf 95668451147822) (lf 9445615761434799013924) (lf 1400995)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 954862082686812212) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3408225) (lf 1062958374113345606) (lf 9887797121270128132100)) (node (lf 8560081976655523119240) (lf 622659) (lf 9445615772429915291704) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 783713203023888414) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542568) (lf 1144019866925006912) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670547) (lf 864774695835664408) (lf 9002893888271801679880) (lf 117108525670547)) (node (lf 1369155862660497452) (lf 86871619387416) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972254741) (lf 954862088324022324) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 1130500272620437512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410057) (lf 107212987695134) (lf 7231916391796985692180) (lf 3825410057)) (node (lf 135802102669463) (lf 954846690329395224) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 94565516804140) (lf 761939) (lf 761939)) (node (lf 70926889394241) (lf 738675560972320788) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 1130531061630828592) (lf 2617319431)) (node (lf 125906229436549) (lf 1144013269854871604) (lf 9445561719338782097446) (lf 125906229436549)) (node (lf 4362592311) (lf 9371810766343270563868) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 864791190456238134) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480971) (lf 3342697) (lf 1130533264412213352) (lf 10671480971)) (node (lf 59926672416805) (lf 13087146080) (lf 9445624786226239815748) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 7896071241543333707806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 14362001484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 878288799225069596) (lf 7969732107153134878732) (lf 1237015)) (node (lf 12282405043) (lf 774702705234247704) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 139649252048968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365782) (lf 1130537656016338952) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972861642219094152) (lf 105564391891008) (lf 9445831925420820168724) (lf 972861642219094152)) (node (lf 1405158271937331252) (lf 1143997876692451352) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 810743597954924590) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 1062934734143586324) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 1130533258909286422) (lf 155659)) (node (lf 990895282651873428) (lf 819749694678155308) (lf 8707745990788493377558) (lf 990895282651873428)) (node (lf 499739) (lf 92369446633500) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 11677564974) (lf 16980353181) (lf 16980353181))) (node (node (lf 40133852209159) (lf 3162439) (lf 1130534360702631992) (lf 40133852209159)) (node (lf 127005875298439) (lf 107215269396544) (lf 9002839867066505691184) (lf 127005875298439)) (node (lf 1581121) (lf 10469769244) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 139650191573046) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155209) (lf 3416479) (lf 1153059509289091182) (lf 1155209)) (node (lf 26941189349391) (lf 17046683715) (lf 9445795924111591833670) (lf 26941189349391)) (node (lf 7181279307) (lf 963857188119035934) (lf 7181279307) (lf 7181279307)) (node (lf 1144045712696983726) (lf 1135024762163953750) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532435) (lf 13087506460) (lf 6493929531958414721038) (lf 118208171532435)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 7822203208151649861676) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 1071941932861472780) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3178789) (lf 1153059504323035172) (lf 1335443)) (node (lf 6510092319) (lf 11544059948) (lf 6789194542823244169252) (lf 6510092319)) (node (lf 2056371) (lf 7822203199355556839452) (lf 2056371) (lf 2056371)) (node (lf 8657838173) (lf 9372080992216517935150) (lf 8657838173) (lf 8657838173))) (node (node (lf 9597722763) (lf 3359063) (lf 1130534361507938372) (lf 9597722763)) (node (lf 101716705222821) (lf 13087146056) (lf 9445705840024416354352) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 1134999475678314526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781959) (lf 9371900858127027437632) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 734173610880778264) (lf 7305658325498614562824) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 702645112269930520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958087) (lf 94569275064364) (lf 1958087) (lf 1958087)) (node (lf 16577896691) (lf 698134917183275016) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346069) (lf 864777994370547742) (lf 9002893891570336563214) (lf 48929945346069)) (node (lf 65424767508519) (lf 9298023787849274884120) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 819749696624312364) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099733975230) (lf 1130512367651176462) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 1107976778201088038) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 95665028358190) (lf 8560262117887677497380) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 7822239228152575868956) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 116560312827956) (lf 1892547) (lf 1892547))) (node (node (lf 10537246853) (lf 3514795) (lf 1098987171132375110) (lf 10537246853)) (node (lf 1400875) (lf 139651063988300) (lf 8560262128882793775160) (lf 1400875)) (node (lf 97926681115943860034904130) (lf 810734799445983262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638233256) (lf 622664) (lf 15638233256) (lf 15638233256))) (node (node (lf 99516071190661) (lf 107212584878104) (lf 8560181037701221892104) (lf 99516071190661)) (node (lf 106114751783085) (lf 92369177870360) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 963870387090407478) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 1130511267736879112) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84628054252196339615170568) (lf 10940039198) (lf 7305793440084505690132) (lf 84628054252196339615170568)) (node (lf 135801968320663) (lf 9371900836136794882072) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 954857686519414828) (lf 778315) (lf 778315)) (node (lf 141304291885248) (lf 1130500273425743892) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 1071953478740197424) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 107214598111286) (lf 8707745999584586399782) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 1144000075715379228) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 963870381587365942) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 3285391) (lf 1130537662458789992) (lf 11745222791)) (node (lf 90673421238059478307651596) (lf 138549404860512) (lf 9445777908613570691140) (lf 90673421238059478307651596)) (node (lf 15503909063) (lf 9298023791147809767454) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 917580) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832447000599) (lf 783715955829489692) (lf 7231952416195958210572) (lf 47832447000599)) (node (lf 1482805) (lf 9371720692151699734552) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 116559507619924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050110474928310) (lf 698139315498287116) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269787) (lf 11275624524) (lf 7231871356900223533078) (lf 1269787)) (node (lf 106115288719541) (lf 756691609286066204) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 819750794793762862) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 1130538756333289492) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1130538756467507222) (lf 1106053)) (node (lf 2080563215) (lf 94568939323436) (lf 8707754997987748134934) (lf 2080563215)) (node (lf 94905178124558540946620442) (lf 7084324429206577840156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 9298113871936450363438) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 891820488761327684) (lf 9740205143286557491204)) (node (lf 8486322021408760414342) (lf 12885450816) (lf 7969876242132420296752) (lf 8486322021408760414342)) (node (lf 70922862534705) (lf 1134992876326748188) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449927751) (lf 954868679756578880) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3539325) (lf 7231763262812585050120) (lf 1204243)) (node (lf 25841409253391) (lf 1144052856904466556) (lf 9445795934007196483672) (lf 25841409253391)) (node (lf 15772246155) (lf 86868935573534) (lf 15772246155) (lf 15772246155)) (node (lf 70926084202545) (lf 138546787516512) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782210711) (lf 92369916772382) (lf 7231871352502177021966) (lf 118209782210711)) (node (lf 103915996881045) (lf 819738701508034584) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 95669054717996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 698139315632504846) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3309861) (lf 882796796832153638) (lf 872488965)) (node (lf 6510092313) (lf 1144008871808360492) (lf 7305739405685070168100) (lf 6510092313)) (node (lf 9224227824150015983770) (lf 95667980976156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 864790089602433076) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3539287) (lf 1130538759554515012) (lf 13624270987)) (node (lf 128105521160357) (lf 139651063988296) (lf 9445795912016963928112) (lf 128105521160357)) (node (lf 581699) (lf 774706002426953758) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 9298122889031309770816) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 774702703288090648) (lf 9445525674049088651272) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 756691609017630744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 95668786495534) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 698139315229851656) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 86866519416862) (lf 8560262105793049591822) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 1134990677303164952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441764505) (lf 864785692898099244) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023841393) (lf 1130531059349127182) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 1130504673351368752) (lf 13221601413)) (node (lf 99517413531813) (lf 878307492533633076) (lf 9445795905419894161444) (lf 99517413531813)) (node (lf 12685058221) (lf 864776895194464284) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1135006070466150452) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3228003) (lf 1044953871208480856) (lf 774704907278172292)) (node (lf 15772000427) (lf 14227767363) (lf 9445804923614265196600) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 98966650126366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 917576) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 89620398997528) (lf 8707836055084459556872) (lf 117108525670533)) (node (lf 12953460911) (lf 11275534360) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400518164) (lf 954868685393788992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 972862740790706184) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 1134993975838007326) (lf 8560181044298291658772) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 9298122867041077215256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 11543511084) (lf 1827037) (lf 1827037)) (node (lf 17249042624) (lf 882790749048438804) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1107982275759226928) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 100062001127478) (lf 7969885243834116915238) (lf 10847144912193109418018)) (node (lf 8523341871) (lf 85769423781916) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 116560447045686) (lf 16443580645) (lf 16443580645))) (node (node (lf 1433743) (lf 3441009) (lf 1071986464089030764) (lf 1433743)) (node (lf 103915728511117) (lf 139646433230915) (lf 9445795923012080205892) (lf 103915728511117)) (node (lf 48933166964805) (lf 954849988058906654) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554371768492) (lf 117661971955796) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 84023517438318590189256710) (lf 864780749122306076) (lf 8560172032700990390284) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 783709902878392344) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 11275206752) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 792718755963994124) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 1376419) (lf 7231916392896497319958) (lf 1286299)) (node (lf 106115288719513) (lf 7084261378811794538524) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 100067235512366) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1130494776001740822) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 828752501791981604) (lf 1597573)) (node (lf 999903581552459926) (lf 954857684640227372) (lf 9002983967960930648086) (lf 999903581552459926)) (node (lf 1548443) (lf 774704904257503260) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9371909855430677545006) (lf 8523603999) (lf 8523603999))) (node (node (lf 11342520455) (lf 3440973) (lf 972885282054144068) (lf 11342520455)) (node (lf 92919941079177) (lf 1135014321366990912) (lf 7969885249331675054128) (lf 92919941079177)) (node (lf 141300197744817) (lf 9372080982320913285148) (lf 141300197744817) (lf 141300197744817)) (node (lf 6912794663) (lf 12885524544) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3441023) (lf 7231799291609604079624) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 6420169582758764707864) (lf 9445795942803289505896) (lf 91277957943850287122169870)) (node (lf 12249124496039062568972) (lf 10604118046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 70926084153393) (lf 1144052852273938528) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7896026205551489900690) (lf 774706001822973982) (lf 9445525677347623534606) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 9371765728147973521432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 7896017206044386557996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 1130494775464869902) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1130522264866586662) (lf 1409392645)) (node (lf 303139) (lf 107214061240366) (lf 7969876235535350530084) (lf 303139)) (node (lf 4362575901) (lf 810733701276532764) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 864790092018352180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3440987) (lf 972886381565771846) (lf 42333143932939)) (node (lf 128104984289417) (lf 6443073603) (lf 7305793459875714990136) (lf 128104984289417)) (node (lf 1630403) (lf 94568603549726) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 1135012667535917120) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 7969876220142187741192) (lf 86321931657363)) (node (lf 62125695688749) (lf 7084261376612771282968) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 11678318638) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 738675560167014408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893717) (lf 963857187447791646) (lf 9445795893325266255886) (lf 5972893717)) (node (lf 101717107957911) (lf 83570400526360) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647448) (lf 954857684640268332) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023743041) (lf 1130538755930636302) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 1130512369932877872) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 98962489499700) (lf 9002803832771928522790) (lf 125906229469349)) (node (lf 16980091053) (lf 864776896805077020) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 139650057355316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1215988393071165446) (lf 3211625) (lf 1130534362850115672) (lf 1215988393071165446)) (node (lf 1417261) (lf 14362001475) (lf 8560181070686570725444) (lf 1417261)) (node (lf 1026937276495052932) (lf 819742000042917918) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 116554675683404) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 9076861008551869251592) (lf 7822230220957885309074)) (node (lf 12953460905) (lf 774702703623634968) (lf 12953460905) (lf 12953460905)) (node (lf 134704738771141) (lf 117659019165768) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421687) (lf 1062934733338279944) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280490633) (lf 94569275613228) (lf 8707908119275567382548) (lf 119307280490633)) (node (lf 35737953558581) (lf 1134990677303361560) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1135001672419770412) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 972862741596012564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1130511270958104632) (lf 10134610055)) (node (lf 100617059377319) (lf 107215269199936) (lf 9076861025044543668262) (lf 100617059377319)) (node (lf 12953575583) (lf 954848889352650780) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 9298122883533751631926) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 3342709) (lf 1108015261108060268) (lf 11745222791)) (node (lf 130303739076749) (lf 1597552) (lf 8560262136579375169606) (lf 130303739076749)) (node (lf 48933166964745) (lf 10603823134) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143666995246) (lf 14227996756) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 107212853313564) (lf 8560262104693537964044) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 783709904489005080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1376368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 891797947766325260) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 139649252352126) (lf 8781442895090918227990) (lf 1286173)) (node (lf 101716973658265) (lf 711654510547943452) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820749) (lf 7896071250339426730030) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 882790749182656534) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 1044920335768289302) (lf 90119)) (node (lf 85837127663780156267462668) (lf 783720897659125804) (lf 7305793441184017317910) (lf 85837127663780156267462668)) (node (lf 864792845495894168) (lf 864783497901375516) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369885) (lf 11677532206) (lf 8389369885) (lf 8389369885))) (node (node (lf 13356032135) (lf 3260741) (lf 1130531062167699512) (lf 13356032135)) (node (lf 127004935774343) (lf 954870336271843392) (lf 8560118009296671146032) (lf 127004935774343)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 1144014369366736950) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11879440521) (lf 3219847) (lf 1130537662861443182) (lf 11879440521)) (node (lf 8707709974640019669132) (lf 16912449603) (lf 9445777909713082318918) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 116558836432926) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 14362083414) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879239) (lf 107212853608476) (lf 7231790287708884205582) (lf 118207768879239)) (node (lf 134702591025331) (lf 810731503327019032) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881943) (lf 6641611587432091074604) (lf 122610110881943) (lf 122610110881943)) (node (lf 114852675792889672121417788) (lf 1130531059214909452) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1044925283906158628) (lf 1204363)) (node (lf 6509813789) (lf 94568939651116) (lf 9445795897723312766998) (lf 6509813789)) (node (lf 2056383) (lf 6715398554930970476572) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 11677859886) (lf 1826975) (lf 1826975))) (node (node (lf 11342651529) (lf 3424597) (lf 1062957274601717828) (lf 11342651529)) (node (lf 101716168335497) (lf 13086851144) (lf 8707836077074692112432) (lf 101716168335497)) (node (lf 9445602264933595545776) (lf 92369580720158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577847527) (lf 954868681635692608) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496403) (lf 10939334723) (lf 7231862342004387381256) (lf 15944596496403)) (node (lf 131403384971431) (lf 7822122132363240767512) (lf 9445831974898843418734) (lf 131403384971431)) (node (lf 1958091) (lf 864785697729937452) (lf 1958091) (lf 1958091)) (node (lf 13577380161132188991536) (lf 96767426125872) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1677910037) (lf 810734798842003486) (lf 8560172033800502018062) (lf 1677910037)) (node (lf 31339772796967) (lf 864774697781821464) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 9371756731943835041836) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358887615) (lf 882783600545136654) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 1071947981182058534) (lf 4630814725)) (node (lf 1466531) (lf 95663954616366) (lf 7969885242734605287460) (lf 1466531)) (node (lf 4094009373) (lf 7084369465202851627036) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 98962489573428) (lf 1876131) (lf 1876131))) (node (node (lf 10537246859) (lf 3440993) (lf 1130533262130511942) (lf 10537246859)) (node (lf 8560118005452542083208) (lf 138546787221571) (lf 7969885253729721565240) (lf 8560118005452542083208)) (node (lf 42336097181701) (lf 783713204097630238) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108541542568) (lf 138551351017536) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 9076680864566774104072) (lf 86321931657349)) (node (lf 1369155863667154990) (lf 774711505085366296) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327403610133) (lf 98967321575476) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 828747552714588168) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972893705) (lf 89620801781790) (lf 8707655917696434176020) (lf 5972893705)) (node (lf 100617327796375) (lf 954846691403137048) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 11543347244) (lf 761931) (lf 761931)) (node (lf 70926084087873) (lf 747682760227078164) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 1062946279485440048) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 864791194952532022) (lf 7305793449980110340134) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 954848888547246108) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 105565330604086) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222795) (lf 3244397) (lf 1071984265065775208) (lf 11745222795)) (node (lf 59926672416781) (lf 1335392) (lf 8560262135479863541828) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 864777996316704798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016382146554406048989228) (lf 7516979276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 92369916755996) (lf 6789194529629104635916) (lf 17044108140563)) (node (lf 12148170899) (lf 774702706307989528) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 11275075660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365750) (lf 1130538755527983112) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 972878684850667668) (lf 107215269986368) (lf 7231862349700968775702) (lf 972878684850667668)) (node (lf 1405154423445291032) (lf 138548666662936) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 98967723868206) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1071941933398343700) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3391763) (lf 1071941933532561430) (lf 286731)) (node (lf 990895282651873420) (lf 864785697394393132) (lf 9076680872263355498518) (lf 990895282651873420)) (node (lf 1007677) (lf 11275567132) (lf 1007677) (lf 1007677)) (node (lf 138553297895580) (lf 1144009971320061998) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 1188963496369373188) (lf 3211591) (lf 1130537659237564472) (lf 1188963496369373188)) (node (lf 6715398561535624495238) (lf 105564055928896) (lf 9076626843361478115376) (lf 6715398561535624495238)) (node (lf 4362592313) (lf 1134992876326617116) (lf 4362592313) (lf 4362592313)) (node (lf 7047274567) (lf 963875879145504832) (lf 7047274567) (lf 7047274567))) (node (node (lf 1450125) (lf 3441021) (lf 1130538762775740532) (lf 1450125)) (node (lf 26941189316623) (lf 17047249022) (lf 8707908156658962727000) (lf 26941189316623)) (node (lf 5167996939) (lf 117658348077086) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946281) (lf 138552827412566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 1135014318951071772) (lf 8781325797102559870990) (lf 118209782145171)) (node (lf 101716973625493) (lf 819738699897421848) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 7895990184446622285868) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 1098963530625744908) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3195173) (lf 792724804284579878) (lf 1597587)) (node (lf 4362313753) (lf 13087637548) (lf 7969786163542802956324) (lf 4362313753)) (node (lf 1400987) (lf 7895990175650529263644) (lf 1400987) (lf 1400987)) (node (lf 8657838169) (lf 7896026217641687826484) (lf 8657838169) (lf 8657838169))) (node (node (lf 11476770955) (lf 3408215) (lf 1098986069003108379) (lf 11476770955)) (node (lf 97318121808009) (lf 1335368) (lf 8781713125362212110384) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 6420241643651337650206) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 963875879816708160) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 711652308504789016) (lf 8707610875103090622472) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 85772107743256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1630351) (lf 94569275195436) (lf 1630351) (lf 1630351)) (node (lf 16443662515) (lf 1130480481410842632) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 878307491057238046) (lf 9445615749340171108366) (lf 1677910025)) (node (lf 65424767508503) (lf 9371810764144247308312) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972287513) (lf 100067101294636) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099197104318) (lf 972862741193359374) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 1130538757541249062) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 107214061568046) (lf 8707836070477622345764) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 819740900531290140) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 117659824472116) (lf 1892515) (lf 1892515))) (node (node (lf 11610988677) (lf 3539297) (lf 1130537660177088582) (lf 11610988677)) (node (lf 3154485291) (lf 116554675683395) (lf 8707908139066776682552) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 7896017198347805163550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 14227767368) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 954852741401444376) (lf 8707754990291166740488) (lf 117108257235077)) (node (lf 11879702701) (lf 92369177903128) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 100066833203254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 891797947497889800) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 10603749406) (lf 7969876226739257507860) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 963853889584152600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 116559775957036) (lf 778267) (lf 778267)) (node (lf 141304291885248) (lf 828747553519894548) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 1130534360165761072) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 100060658950198) (lf 8781532975879558823974) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 954848888547278876) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 100063074910262) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171591) (lf 3342703) (lf 1108013062084804712) (lf 1171591)) (node (lf 97318390292621) (lf 138546787385411) (lf 8781713136357328388164) (lf 97318390292621)) (node (lf 14430036103) (lf 9371810767442782191646) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 138546787516492) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650327059) (lf 878297595318222876) (lf 8707691942095406694412) (lf 30238650327059)) (node (lf 31339638579237) (lf 6641611576436974796824) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 14228455508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372058511608756486326) (lf 698140415009931276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 11275624544) (lf 7305658333195195957270) (lf 237595)) (node (lf 101717107974313) (lf 6346391615862070296604) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 7896026214343152943150) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 1153002877057458196) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1153059503383511062) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 107213927022636) (lf 8560262110191096102934) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 774704902915325980) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 963865984212058158) (lf 6510338079) (lf 6510338079))) (node (node (lf 1188989885655097350) (lf 3424585) (lf 891820486613844036) (lf 1188989885655097350)) (node (lf 8486322024707295297670) (lf 13087801408) (lf 8560172052492199690288) (lf 8486322024707295297670)) (node (lf 8657575985) (lf 1144000075715706908) (lf 8657575985) (lf 8657575985)) (node (lf 7449927719) (lf 963875879145537600) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3359103) (lf 7231790284410349322248) (lf 1543675923)) (node (lf 34637770711055) (lf 5829873772398985314328) (lf 9445831962804215513176) (lf 34637770711055)) (node (lf 59928551661581) (lf 10603986974) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 139646433362016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782145159) (lf 92369580482590) (lf 7969741115451901263886) (lf 118209782145159)) (node (lf 134702322458773) (lf 819738702581776408) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 810742495758942252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 698140415144149006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1130511269750145062) (lf 1409359877)) (node (lf 1297071879068287000) (lf 1144021519279570988) (lf 8707691955289546227748) (lf 1297071879068287000)) (node (lf 1548349) (lf 9371729701549977747484) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 7822284277342989189172) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 1153029265336860699) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 116553870311459) (lf 9445804919216218685488) (lf 128104447385737)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 9371909865326282195008) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980732527781374738436) (lf 878296495538143256) (lf 8707691939896383438856) (lf 83418980732527781374738436)) (node (lf 8781505959233624260750) (lf 6346391613663047041048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 95668786528302) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 1130484879457419272) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 107212987531294) (lf 8781623034677966864398) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 1143997876692123672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376788) (lf 105564659515436) (lf 14564376788) (lf 14564376788)) (node (lf 70927023841377) (lf 1062934733740933134) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 882802294390292528) (lf 11074183301)) (node (lf 95119098552453) (lf 98961147322420) (lf 9445831934216913190948) (lf 95119098552453)) (node (lf 12685058205) (lf 864776895462899740) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 1144013269855109172) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3309923) (lf 1130531064315183192) (lf 1171471)) (node (lf 11745452171) (lf 14228676692) (lf 9445831945212029468728) (lf 11745452171)) (node (lf 125358554259650) (lf 9297969747952281223198) (lf 125358554259650) (lf 125358554259650)) (node (lf 9224444023324234301610) (lf 139646433361992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 107212585041944) (lf 8707908112678497615880) (lf 117110136348821)) (node (lf 106114751766697) (lf 6641602569237720039448) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307530389) (lf 105564391342144) (lf 119311307530389) (lf 119311307530389)) (node (lf 65427854778423) (lf 1130522262853320712) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 119307280507017) (lf 1135014319085289502) (lf 8707754996888236507156) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 9371909843336049639448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1135001672419639340) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 1130511268542185492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 1130538758212337712) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 12215148598) (lf 8560181054193896308774) (lf 10847144907794593103878)) (node (lf 8523341855) (lf 10469605404) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 963870382258569270) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3457393) (lf 1130534364192292972) (lf 10671480971)) (node (lf 130304007577741) (lf 139651063988320) (lf 9003083072441500418116) (lf 130304007577741)) (node (lf 57729259987013) (lf 963857187447865374) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 14227865684) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 864776894858919964) (lf 8707745985290935238668) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 783709903146827800) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1376352) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 828747552983023628) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1597608) (lf 7305703369191469744150) (lf 1302683)) (node (lf 101717107875993) (lf 711654508132024348) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 9297978763947629002798) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 792718756635082774) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 882795697320525860) (lf 1138823)) (node (lf 999903581552459918) (lf 963864884029186092) (lf 9076770944255903072278) (lf 999903581552459918)) (node (lf 2056381) (lf 774704905331245084) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 95665028595758) (lf 1827031) (lf 1827031))) (node (node (lf 92919001325703) (lf 3457357) (lf 972885279906660420) (lf 92919001325703)) (node (lf 128104447402149) (lf 1144019866924613667) (lf 8560181059691454447664) (lf 128104447402149)) (node (lf 141300197728441) (lf 774711505488019486) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 1135012667535753280) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3473791) (lf 7305586267904576503816) (lf 12013707411)) (node (lf 97318524510375) (lf 6715317487938654404632) (lf 9076870070726705397868) (lf 97318524510375)) (node (lf 12249124504285601153036) (lf 1134993975838375966) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 16912449648) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7896026202252887867526) (lf 878296495940796446) (lf 7231952417295469838350) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 864774696171208728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 810742497369554988) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 792718756098211854) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 1044926383417786406) (lf 2483134469)) (node (lf 319523) (lf 95662612267043) (lf 8560172045895129923620) (lf 319523)) (node (lf 8389140541) (lf 810733702350274588) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 105565196386356) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3473755) (lf 1130522267014070342) (lf 42334217805837)) (node (lf 128105521160329) (lf 13087014988) (lf 7969876246530466807864) (lf 128105521160329)) (node (lf 1663171) (lf 9297933719155262193694) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800392) (lf 1144019866924875840) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 8560172030501967134728) (lf 99516071190675)) (node (lf 62126769446959) (lf 711652309108768792) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 819754099502661684) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 747682759421771784) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 963877533244899358) (lf 9445804900524521013262) (lf 31337759285257)) (node (lf 105015777091751) (lf 10201169944) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376728) (lf 11543314476) (lf 14564376728) (lf 14564376728)) (node (lf 70927023611969) (lf 1153059502846640142) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3408183) (lf 972874286937866288) (lf 1105927)) (node (lf 125905424130181) (lf 12080930868) (lf 9076590809066900946982) (lf 125905424130181)) (node (lf 16980091037) (lf 864776897878818844) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 864791189114060854) (lf 1876069) (lf 1876069))) (node (node (lf 1215997189164187654) (lf 3228009) (lf 1130538760896692312) (lf 1215997189164187654)) (node (lf 26941055131685) (lf 14362894422) (lf 8707755023276515573828) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 100066161770526) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930637) (lf 116555749425228) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230218758660702340) (lf 1134996726496591896) (lf 9445795890026731372552) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 774702703892070424) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 119311307415701) (lf 11275206728) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310323415) (lf 1130533257969762312) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007061) (lf 107213927809068) (lf 9003056024455457079316) (lf 119309428007061)) (node (lf 31339772813337) (lf 1143997876692320280) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 138550008840236) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1130522263658627092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 891813891691561016) (lf 11208351879)) (node (lf 96218610196615) (lf 105564055633984) (lf 9445795906519405789222) (lf 96218610196615)) (node (lf 17114341567) (lf 116558702215196) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 9371909859828724056118) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745353871) (lf 3252619) (lf 1130538762238869612) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 138549404860528) (lf 8707836089169320017990) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 1134993975838081054) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 1135023662652325972) (lf 17114718443) (lf 17114718443))) (node (node (lf 87421443301511) (lf 89620667432988) (lf 8707836057283482812428) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 95667712540696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 138549740404848) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926889558125) (lf 1130512367516958732) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946329101) (lf 139649252048963) (lf 9002803823975835500566) (lf 1946329101)) (node (lf 106115288604825) (lf 86871887822876) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369941) (lf 864786792409727022) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 1130511268676403222) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2304420548d8cc21af2a45c6bd29134fd446d5487862209daa42c6510e85520e259866d0a86134aa01c875112a139a2cdc4bd280516662cc85df0b3552062da853b0b2d51fe39686810cb951f62a284d2a80b1a042ae9404a69712ec9a5400580c605dc0028094a8f706bc04a54798766518a472c87511ca1ae25d8c1b70aea2ec2a3bc6990af613a2a3ad45b00ce238c04a947391821feaa38c1d700ee02a21ebc6ad00f613ca1eac3d508420f5aa37c069042a05d2a36c6750d914fbe11e93eea8c708fca31546b81e60672a34c23f061e09dc06d9467907a202e47f880aa8cb006400a8198a8c71a440378278a8c308fc08b81ab075609e440dc177107e0e8e476881a873f0e8c20c839ea70f021c9c345698296182c2b4539789124e5a0d0c6770d8506760d0802103391d36120805304cd1d1e08e81588deb1d3432187468de31bd432086f0a8bf0bb4a2ec911109323e4424545b8d1e1af2a2cc68504dd515e39694558d021d1207bc0f700610a5e2418487052d514e24083cea8a304740cd544f8c821c329a0c31d0ee64d02a25c87511c9211ea2588468fb31f6446d424f847a00fc174824ea89b04740af476d8c3e17c23b4c72d0e91192e3b4864b0ed94ff620a93fd1211512e486891aa8770514a1d54498486511e35782968a4711ec29154458836108c1ab84aaa887248c439c41510fe21caa20c3b7287f2474430c90310c150f635387a30ecd137e25d868109be182c2b1932aa877182c995421f890e087aa1cc7670eca0f342ca420f83ea083aa1bc24505a600c2a1ac067281d50ce99783ff02b150c61d68278a85f11ec252542d80ce00e4a07542b8fe61f663ec888d09cd50a6011865ca84f1a74273c4b509cd509625a807309d123ee41988ed11f5508e20e842f05fd508612186ab0cb9507e13c941da68e1fcaa0dc093105f20bca0cc9070fe9215647f8854a82f1aeca0ac27728274d1c46d5411920a2142a07c4b509ce024ca06c88d120a1fcaa05c2d1065950262a59407921e229e48188a6a6731dc499c54058976500e02784dca8031cd42f847318cba1de439885f0a7ff1a7c36253fd923221a29fdc46709314fe621f878289a312cc26853f7896a138a9fac90511194fce11e824e8f071dc43c147818ee21e029f8c69f0d854fbe1ba8667008609429f6c6650a021af29f5c3e71072241443153e98e821e429f3c11d02b54f96314848b0f5d4d36241934ca7c71ddc31087630f59171e22486e50f0d08760fb821c8a470b441a683328a3b14742e38522a7c317d42d58630a7bf180c36f9338a7bb11fc3d753db9e261e4e3da8f1a895f12bc75f8eb90f6a3af2257c4af1e2e1ee478a44af8f7a1f0c78e41638eea1e443c9872d0cf619720aec15d0032058a256c4af082e12b29ecc05909b11f7629f852f0b291f6e00987dd0fb54f5e99888c2a7ab0d349b653d389121ec29e8c67709ad4f3e33c829f0d8d4f3612183c105520a529e5c7130d161afa9e4c667049d4f1612193c4a75b12f49d653c783122eca9e2c2a107820a523d5c4850f554f0e2b085baa783162427953ab84861a9415282928017002c00093aaa77f12f435184f2a77b0d941e848b780b2158c0af4865a76221923f0c90511b516ce3f088b70b654eee08e819e8f631ddc3d8486791da219a9dcc4bb09bd4ede25d824100b600c2409c907102523ae48288eaa76b3eec7dc85f0a7671a1402d84da9113230444453b1920e20ba9d7c72d0ed54eb62c584f2906f047402b839702bd1f9e3f38836816f07ec05b432186420c7c21a53ab8cca1af49bc84d2a75314bc2968332a74f1ddc14b86ab0d5e1ec29d2c243052d4e8e08e8198a743116c106539f82aa0514018539d8282053c018539b8a5e416a106c60b04194e661ff844f06ae129210fc62703ee03fc10f53978eee189438587aea72b090c3588296a727114425553918a7615b29c7c885100723fc401538d88a612aa9c0c60b029615ba473c1f527012056476881490bb23fc47347f18fe221729c5c7750f254e264838882a70f1ac414a48ad923222b29c2c81f11894e0e4868846916722b448c89089163233445947eb8fd622c29bbc1f526ed4e06228820ea6ff0d44253537d889e4d929bbc60d26ed1eae3bb87aaa6f7002c000866509a21af49bcc883120e23729bbc45f041d4dd636886eca6e70d449b5537191e21c8a48bc8591206243a485c2d1065d23de35086c28d9b18fc3b346cb8d9618fc36648f38d4e1d9a3f4c90b0dc21fa4479872691e3245c48c88f08fdb1fb447b5357888e4d5a9b7d33112114db622784a4a6d70ffc252536987f64cb29b3c245048e10d29b2c2d106094d8e0f2838503d14d3e232934e903f243440f5361a6a612629afc25508aa0bfa42bc90d10ad4d7625f84c10be14d6e29c8580a66f4cdc39353598dc20bb29abc6070dc21e1a9aac36505a2115421a5353a66a21e29a8c45702924caa9a7c363076d4d360fb818104394d2e34084dca69320b49a3c90510714d164919343893221f63f8887c91a31f64468863ca6831e7c48f884f91f2213a426c91910994cfe08e8030a67b07dc10f533b8a7615a299cc7230f0e4cde4799335921a242a999c921104f233441353319232245a997c3f9265b113425247ef8fde2082106c1f502960832995c1f504194ca636b842f0be1) (ReplayFast.packedGroup 6 0x1cca7348cd847a4f222e3c7710b8d232e3ba93e88f131dc43c4424d847a0932129c23d04a5092e11e824a84a308f4128420783de081a266c4b30999133e25984ce89ab12cc26a48c187ba4d3a10bc1f1042d09ee11f827a84e708fc13944e9896a13a213bc23f04ed09d611f82748f371dcc3cd47a18ee61e823cec7730f3922fe3b893568f0b1dc43c244eb896a13aa3c3c7710f0d1e7e3b9879e90ff1404a9e482390fe208a40ec87f1039228646688ca90eb233445047e590ea1f923fec8750ff91f8e46087e29127230444948079182201a44fc8f9113d225e481889690b3240c42c486b921a21aa3efc90d0fbd046e486811a9137243444d486d923221b245ec8ed120120ae47f882a9003241c40047d7920a1f5a31ec8d90c7922ee46b863c9173235431e45d3917a174a437c8bf0ba521b645c85d290d722ec2e9441590da1052407c86f08291f7e43584148237203c08d40138fbe004a3ebc7d700251f8e3f180128fcb1f9400955498ca21bb2a6ec1f529b9531e03694c6a95301cca5443d7897a0f5aa60c4fd298151661209458849f19ac127542780e6509a9ecc4bb27b14f5623d93d4a7bb1ddc9ee53d189764f429e2c08327894eb604293aca79f1a949e7412383f2048a16dc24505b51ea63bb87a88f5b1ddc3d647af8eee1eba149c24305250a461218290841307d4104420b83ea082a108c1f5042109be120826e84db09041364269848209a2135c24104d50a3e121828e89b312ec26c46d78ef61b5a3c8c7750f211e3e3ba878e89e712f4279436b848e0daa133c24104cd086e0fb821a844307dc110421983ee08623cac7750f29136e25d84da89af12ec26b53d38c4a4f4aa82c6ad2a094f3604193cc864701fc19153e3890a4f8a9f2c77727c94e560439394a76712ec9d955478852108c1e855458062193414944e38d1e12d4a4584e2aa8714ec2c9552b82f200c2a09c5012a550c26153938684f31a4411f941304f10c0e181841b061151f6280947caa831c4c35c553f8156037aa9ec04528f954ee25e858907ad20e636886ea8fc31a3c41c87e128b54d5633e94ca90e312049aa4821904210544668870aa730b74060553786da057a59ac079054e52ca446c2151669210e43a8842907308fc25a8839111a09e427483a50ae2067aa9ac2152a6702ac06e5415847e4f2c1889414818707fc0615417847e0c443899416aa63013ca3854038d1e500aa97c68f0fb154b6368865caa5701149f6937928f9504ea0986bc852f090c14b8218aa53522435d55278cca516a1ddc5e70b390a56121829505260eec19054b3848652caa2bc8c5114b243445254198d0250643c5854128ae0db409c547d89661994a3e55258ae63b42a8ac4b52a291fee46087fb012d548e11f831904ed134e25984d2aa43198c35e551f847e09e2a6bc23f0d22535aa52c23f298e0c64a5254478106090c1e69446aa3b1a3c273551b8006024a9c3c243270d546601b81c10129545e07c8030aa2b15d42745487847e521a2dec55f03be16f29c3c3c1270d544e34894a6816302c42f855118cca1a2c38986baa96f1cb434094b6a9671abca59544b8ffa512c35d550fa8961ff29e9c70b27a5543638c86baa9ef076ca7b550ba83a023aa84c8430c7a21d446c53ab810a4eaaa83c1af011d155e2ab85f0aa0b12f4042859109e551860379460aa070af436355018b562f229f5c3ad27d650c2a7fc0df1013241440446e785ce19a428b86e6a9fb06e4047481b80ce06a408b881aa9f750441a2438d83b20e3240dc3b30af6206ca5454d9847e5362a7cc1dd29ef012c05454f58aba16f2477c6fd108621d447744dd8cee1372a79c379171123f6421873f10ea23f2431c839120a218ca784173842a038a006c00d02e553c60d894ae89bb157c26e4869923221a420a54ef8a8a011409c54a7847e529aa76c72d0ec953ae1b683eaa9d319cc04c44e5896a1392a73c3ab2951539623f932ea94301cca5094a8a9c7090c9c354e1a8ce037aa6fc1cf015115be0e48bb28ad715ac2eb856ea9ab01cca6a54a1a942210a09bc041022e15140ff8136a75f1a849d7489181be202c44854dd8c16082aa6dc6a10d89536613b83472823504441c4817920a205aa6bc3ab04f1532e25d94ca871b16341e2819c870b0e341c28434a9ab5274a479430a947528c04a5431847e50c2373c6cf0dcd534e2b8864aa9a3045c0bb53ab8d464eb2191c3232755533e326864f0061533625a83b328ee52a4a47d48f1125532e02a84daa99316340cf53c1897a1a849e054c78d2a139aa62c1d10809530e03384e6a983019ca4e54bf838e025a469c90711a618f2a5ec243052952ee35194b98cee1b22a5bc56307261d22a5ac23f00ca50c634d943081331b443774097812e000404c54b387860a52a58c4b30076134a9ddc1d1277552be24983e889bb12ec26e5485a90a1baaa0cc72d0f161d0a441d419110552b601d9482a9570aa46b044dd80b21372a54c23f0d3a09e29e6c6a52799507e11f81b50756507c04b54a7861e09daa52c893291e09daa51c7fd294321d444a9426a93f01449f3549d896a1a642b984e8a9370c949d554998916525e314821ca92b238c35e48e591ca210aa49c3ab06f24faca3142f5802a0094340855d09b90bbe17a82ef0869500ea018842a92315841c9815ea91f)) (q (ReplayFast.packedGroup 6 0x494c08892b3021a460c18182e303762d5aae8c56f00f206f4a7c91e31a920de41ba932324a60134ae5c68304d931a62b78079037a43fc87e82ab2b961a94a7c925328da478c991837b1a9115be634856f26360aac352946c8adf06f4634940525e60db403c83db0cca56e4929804d053a15bc98584f728b6238443380a92b93044495981a509260faaadcc66502224acc02395c904a24c2c9d895bb11ba56e435c4c6986da01e41ed81bd264631a4929839f0cde0774ae8930b27be162caead22524a60444959810d0a5e460c18191bb2ab20b8caea55d180f206f492995d105564c6c02595c925e6157c26c55d58362085459b55c9808e13dcae48250ab4b569446e55d1a9f206f2634c111053a013403c8c69297a0a3c31f826b021a5752634c1bd07b60a74026807906ca31a4149863f04d61154a7c839c98d30d9402683db037a1204a3883d28adf0a7402680790d62538ca38829306ca12041e941bd82224acc2b781bd263656ec63495d11abd575622a9364837b31a42b781bd2baa494aae8cc690ade06f492995d12636575633c95d38d461b1a99dc151267557460de9253262614046a955cf82fa048a634c56f037a494c08892b3053a0acc15b927d25a24c6cadd81092376124cade456f837a494c989930b18d24c6c27d95cf014e0acc2b792d0ab9f4c4c9858c69263613ec6b05567821246ea634d30b037a494c9898c6909ea354e9d992f298d306f49299567056e013433c826d08aa044495995cf237601d408080a9060a108c9b48c6925a2124c6a94c69a306559c22a930b037a494c989838f03aa478c10492250b3207fc2ba8c68ab9f43f487f81bd24a6572c93e9567056e013433c826d08aa0444959830f021a4d9469a55cd80ee075405455cb856e013403c95b2ab4319e41355567a61606f492993132ace029c15982b725a24c6c0e484fb1765559e98581bd24a60134989826b0d0a4bcc27a8d60837b04240de53e7a762237435d41bd837a044495991bb27ce48940869183007e0b8cae5930b2ace4c6cadd88cd105a20c49a388552a260d2493e84932b41572e086918302224acc171803f037a4c4cae595672635572e33388cd09f657269d888dd28b5571e47186beab430c24968476d8a761db29f3c165237609249898111256604348c1830305c606cc10a863923c64f9c05381db25a2124c64f955d1a4d4f9e59b8b5d0436188c5b285a516c518e605582e3007e01a411e811703fe03043ff88070fae20d431c93f2801b01a44048817001a036a0dec1bd244a4bcc023867102224acc084810d2376460c03480ab042a0b8c9f980dd105906f697981bd021a460a0dec111256606f4023867126260b8c9f9882d106220d4404880310aa2224ad095c309a6478c2a081cf27ce07f408480c1015646eaad0d31302224acc27a95a1261646ec055852d01824c7c1898343044a03820dec24926260444959804b0092028c05091e323060c0c17181bd168d5716039869d290d570e2a284d2ab8355c441655bf8a5e46eaadec06b061e1a44a6c55bb8e26569aadcc68b2b4d56de17c8266aacb559497955b58a664c7aad9c6a50cf221c6a5e829304da21c413555b18d0a09b2ad7c44f094a56b62118304ab5705cc91255a98d0a09aaad3c52d263d56969d88250ab47189c10e55a189ea567240ac8151065567e1ed83d507563532acec52f2615566e29a931eaa6f011c26982510a8254daac9c3c1272a564ca7155998fea1fcc9d8934704a24fcc13b951f08820dc4167846d0fbe217c1db55978faa1f2c24d87b0ab2b1a74039831128ed133e02284ceab2709f407f819c8aaf156c2ab551580e25452ac8c3f5094902be36980aeab1f11e4253489180da531c1898890ab1b0d941cc558b8d5e0a4aac4c759117a2382ac3c3270869561616c865c81c74de435f40e181c6001c070558386261bf2ac0c6490dd502be05782da82e701a40b9557f88fe12aaabec47d09554e3e33480ab00820b9c062938f09a155ee2b2815e899f151426755798ce61b12abbc67d0dd555d620d820e877b0ef40cf54d780de535aab9c3930ac955c69fa9426a9171a3c2738665291555be33286bcaadb1b44476556b8cda134aab4d51f291e13a2ab3c04f2acb19dc26d5563861e51faab0c2190906121c147555f88a24caaaaec47d043153b61b381228d831a84a7640dd9012037235fc6c10c661afa35bc8db0d6d4d2e2b1934aaab701ec9df5023a042408c2f855598c4e086aaabd51f2aab1f8c4205553aa9e199402288dd2712134aa89c06b2a2555463488276aa9f199435d554d8d5213caa33c27728ce038aaa5c06d294951dea3b9426aa7b198c360550d8cfa136aa73c11d27d553360638030a94b509c34e830f28ed5246055831928ff037ca338276a8ef22544218276a8eb1aac14954698c4e122c99e4013902a004aa1ccba7168608945955417965a08cc5d453eb8336067c241862726794fa633986c2a7bf1ac427942a18d5e50e214ac2a105294f260359468a74f13fca3a53598ee24f7a9abc691282d4d3e330950c852f07dc14b53298d2a52925d8c06527d504de0de8136923313f45d8490d84864e9a483c77b2651241622493589207077ca48490180c2544a47fc69f2a051b9e38886e691f30194a5348ed897651fa46cc0732999235e25a947691ab) (q (ReplayFast.packedGroup 6 0x4c6c27f930b263e4f7c2978585a4fa57c48dd45838b0a160c2f846358e9a4c6c0de915d0c6a13fc283850526164c4c979805529964ecc26c865f0c7e1a0492985410abe4eb4991803923c648941bd81a9022e205640a8250a85b1fec4714635837a457431a80612bed18d6ab2874d263618d49298667285a4c7c34581bd22ba525404a55658e9a4c6c31a92530cce4c7c34595932aca5256a399494ab270694ada930b037a4574031806500c2489493e91bb038e071498992d10b16564aab2d42d037a024c8ae4635a85a06f48ae959d23760184049959d23764c7c3a6931b0d161fcca39956511d6238c95987130d7618d4ac155f985364b42afbd1bb2b3b56d4ace5565837a457403080530e9a4c6c98f87f328e64d1c471956524fa57c618c9550ab6b4c7c3a6931b0d1606f48ae942d286956ce0d48094aacb4c7c3a6931b0d160bc414c826b0cbe1af2a16c1bd22ba00e401d925325e6503e34294caa7a319dca65474da81e4f44959931f037a457487f90fd2b6a4c2c033942d0e9a13f427c918326264bcc01a84dd23c657c43fa87f327624d1ca43927d0d4a01fcab2925305c656e4125866f06ea4c8cad992d0abe313748f181bd22ba460c01a94fca85b4c7cada930b27a24acca16959524f950b6af892f3263e56d49858695037a4574a0790ff21fa01fcab2942d24a5559602d9564abeb01649a555f1a63e56d49858695037a4574af3c03b286956d6297940eab670aa4a3655ab8cde56e2ab2c29f2b65521e34b9486a81f4f44959931f037a45748dd8313281e4b44ab293471012579c93e93cd2b555596a0792d12be206f48ae93d12566018498f87f30126023cab29183015656d48f195d103524c2c9128695279a558c93e55b5837a4574af992f309f2140cada930aabe719dc02c84daaacb1d3498595d123c60144ab2874d261606f48ae85032b6b4c4c9d595b4abe306f48ae8033007200dc92991e32bdf0ad433c95ed871e09b2a07c1bd22ba503c01980390076494c979867909b5503e0de915d27a24acc98f8061281e1fd43f993b1268e579c93e86a5279e494caf5d5d72bbe4c8aaf3c69711f1577e1bb95eaabaf19d4361540f837a4574049808f039606d40df9313244a478c9d584dd261613e497953d1a63e579caef91830d960ac415d82a524a64b4493e8697281e4f44a4891baa7a356740de915d006a579c27e84f926264bcc26e91e306ea06fc04787f52762094433793230aba4f42a07d31f0d960a9493e81bd22ba577c8c180352bce575c8dd852f26164c7c34b81bd281e4572aebc697006a575aaf5c66f04a157a61b283d2ab7f56fc98555dfabbe1b2a432c86507cd579e0de915d00ca018493e83232375205640a8138abcb047410e55e3838e4c4aaefc2bb25a2577c98f82a524fa1a5c0de915d00ca0ac492980392bc609dc18c91bb0a5e4c2c3a694a2abc706f48ae80392a155786a39808e8e9b06f48ae874d09f2015497955df837a07148ae55dd8d4651b2aecc67725e5575e18c8093283a09daae8c1bd22ba06a40e0922527564c4aa7fd4ff0fe556de27c81a125e556d60d79224aacf06f48ae81b503524b441c791e2aa631ac4149474d837a457427c95648adf202c0b943bf8d4a1b1214ac56f05e209ac3a6863f0c820e0c14a8321003e0a4416d83bf086915be1c595b6837b04340de856f25a20a9c93e8111256654c4912806f057e4c6c34882b324a6460c01f82e3119a20b49a394a7237609dc18895b4837b54c4912918302224acc08491bb015608540de807b00f24c2c93e869d279106f60de856f25a2078408491bb2a6248948c18111256653dc05491e3009a18e49295531a30606f4ab3953125e6010403b856f25a2044495994f728e2478c026925305c619c4adc8831100604248dd80ab03fe0302ab3c56f25a2044495982b3057e0a9c929931b24fa199cadc882d268e544cab355a7842a3362a94d52909cd31a603588328adf15bc93e8c690d3a1a5cad3930a98d331a4ae855b9807e0b8c9f94c69837a31a4929866f0ce256e2634cc69263615bc93e83db037a0adcaec922507aa0eac6a855d198d24c6c2b7927d07b6575c91283d50756566c41d93b12ba2494c15b8d50aba331a498d81bd2bba4bcca0284dd2646478c1bc95d0abbb15bc93e83ab037a576c8f181dd03622e62aebcc6926360444959856f24fa06f40eb93ab261601cc08491bb294e20ec9d895d725e6576492995db008e478c128804b023a0db41bb815f0ac24c8aaedc04506ea0942aecc04d056e51c2aebcc69263606f4a0284dd2a624c8c8f182b706f2494cae8c04304a156ee2b884eaab3701bc1d5951e98d30444959856f24fa06f43488c69261656ecae886b911b64d1ca89959b237601bc29a9225263e075c2c5831104ea0e94a3555d1837a199433195b9a5e65014991559b8d22544c13b91bb0622566a634c56f24fa01cc34881112566042408691bb230620ce05595628adf31a498d856f037a574414e925310660ddc1ba932323c6501402581dd0ac24bcc0af811d244a575cadc930aabaf13dc038948aabab229c2e955b9aba20a74929883306ea478c02581bd03ba15bc1bb93230ac2057c08e95d4906731a498d95d1053a494c0de95b925e620cc8f195c98abe4f62419d5d1053a494c634931b0ade4fbc41988672b92) (ReplayFast.packedGroup 6 0x4c6c33b8b4a8ff308dc93e84a325a206f48ae91bb00c2478c01b81bf011e1fcc9a3951f294e4acc3fa93b127de494ca1592f30d0a016c0de915d006e01840df808f0ff2219c3fa88131002043c8c181ff0156030416e930b27720f74912542b89464b440de915d23c600dc8dd8061037e023ca3988e30a0a55ba985c05b29d65162912c541027543fe1ba824a96a71a7431a44a3a3c6128c98d8b53256608dc93e8691037a457401b91bb00c2564c049947311c655bc97986bd0cbe199c33192532646016ca9a4b53846e49f40de915d006e46ec03085592a262104a39808f012606a40e084ff244a4c4c98586a92759128e0de915d006e08dc93e91bb00c2156434f84a32ba24c2c34e8b4d2566529c42094732b6e024a5a6c2bb0d95128e0de915d0946494c2ac869f006e46ec03082f9052d2d2e9f88558916f509c98544a3856a19e425142f98cde0dec047882f04a10a5602b95ee846f08dc98d829525a20aa43654295837a45740e2823726360a5492991bb0ab21aac17c488d8ce254da397c62326790a5611b931b052a1562195c01504d90c9e397836a85f306f48ae803900c2023c3fa93b12bd50a5633c8294852f575c9914295853e4ffa11bc1bd22ba46ec14a92b30ab21aaca159593046e069404b87f30ff2219c14b8293297a0c2c1d2800d244a0e54a5792d0801b08540064297ab2606f48ae91bb046e069404b87f327ea0184043951d261508dea1581bd22ba0a542ac86ab21fe43f411b91e3052e494c4468083072a0a4ca5e92d106560c9c1e381bf086a06f495981130926014c17c8b4b089a099a446d593037a457411b91e3285648940d48b4c852f564c0de915d2376018414a92b3046e478c01b80930fea4ec4a1585590d56199c9f78251119a4b441b68395244a06a45a9833d169210141448296872b020c1e094bc846f564ca1581bd22ba0a5495991bb0ab21aac03090ff21fa08dc041811d052652f4195832707820f1c21a92d1072a494c01c86672bb2024c3fa9389276254dcaef825125e64c8c1b688b6872b015c1ca826708b61d1a11bd593285606f48ae91bb00c24894ae39567046e00cc01c803b24a656c49794237837a45748dd8061052a4acca159593244a571cab380930fea1fdc9d8882b111a494caec88cd052e06bc10a802116a605641a081fd046d2236ac981bd22ba46ec03080930fea4e24a1592252b8e559c991866300ae09b434292f309a61504446815eaacf4c8c331836d2bc21fd49d895e304a2559aaf1c1bd22ba00e4ab3d2532ace2d52af0c1bd22ba024c04b80392ace494aac9c1bd22ba13fcac9930aab8f4894a1581bd22ba46ec03095c724a600e433395e306da0e4c12892d1106a06d4af055e3a3760a54959942b2b8e494caec888d244a06f48ae815f052e158404393132616166448c55d9837a4574028805923064bccab28505106a51cc6a955c780ae1a0c1cb826c911b008414bd225285606f48ae85590d5646ec14b81af111950ae2ac942b0c6956fe457857cab6b015426c542b837a457427f868f28564c4cada92f32b8e00e4adf9252ab8f1a3c0de915d09fe50d2adac68f037a457427f95e6a85706f48ae84ff0d1e46ec030942b2b6956fe0de915d2a0e157c8f180372869561e1959586ab6b06f48ae8093012e00e40e595f924a5564e2968558aacb199cadc55078d0a541aa3dd4732b8d4c7e1b5864304d91b5634784ff0072190633394e08b0b1b5416d44a3a7fe156214ac559064a1aac8dd85852636526c152808705224c2c98f82950fea4ec49ff8559037a457432f86410cf219d4386925326461894242803927e609441bb87ad05ba4b44251835ea63f06f48ae84f92bb21b1a2c2c559237606f48ae8585052a13fc31a4295837a45740308d5323060a54929803901250a562ac83250d5606f48ae90ff21fa0a641788053052609ac14a80830d0a4b4491292f3036a1d3601d80948b0b15640de915d237601842c286358a5a4c2a2c2c7f327ea06f48ae84ff2a3915662c2855923751616a3d81bd22ba018403395be8ab31d3498d858524a6199c2ac863523064c7c34581bd22ba5256a4a8d53806a018404945858e9a4c6c6a992f30cca15642c2931f0d1652526a9d31f0e9a4c6c6a993130b0a51cc47185590d161a1402d93b90aba5484991547ba8f616126a9cd530b094e1e14d93868b0b16149128559037a4574ab2806500ce49f404b9593261556762c593deab271ac40de915d275a578aab2c559037a457431a9183006a024a6a9cd5328e6238c98f874d26361a2c9f65535855a0e44136550780b64ee2a3dc7f327ea156498f874d26361a2c29784e7261516160de915d00c6156498f874d26361a2c2c2930b285615640de915d0c6a460c031803528f55386a2580928b0b06f48ae80630ab218d48c1803501261fcc404852f2a6a46ea2acc74d2636161491294e124a6199c2ac54e1837a45743a6931b0a0a354a2c2c63523061d3498d81bd22ba13fc985850726264c7c9d686b10a5e49f48dd8065063202aca7095f08ab318d48c181bd22ba00d40319507037a45743a6931b0a0a4bcc283931309fe4c2c31a9183006a43fc87e87f50fe64ec49a382510b0a55942ac85838a4a160a2acc55909ae4f6434091e306f64c8a2c2c74d26364c7c04380810b0955960de915d0e9a)))) (q (q (ReplayFast.packedGroup 6 0x182422c88caad670e4413456b1848a090c19640b58c1602d405685f1083e083ab57d37700a259dab56c18d032600c2b55c28505895aa61cb9690ad4f0b5c19941958906188c0ca821cad4b184c30a8eb6ad47120c0c08218ad43188c0c1821aad3f188c0c1821cad3b120c0c88218acff16d4b3f43bb8c3e0eec29b569b89161f4ab4cc22d12615a5e2ff873d0f12501cb05569588be1e42b05c5390b46153a1c0c3812c1633cab1ec60d2c7959de3069676ad2705241cf568588760cecb42560d8836105c13f960cad231a0c13756798c1a59e2b47c3f705060b02b46c61f09de14da19ac70b06630cd42118330ad17052ca6e5689a88e078ab2dc4572cb55a1e05382ca8b8f17dcaf585c6ad0b0b3c17656839c860f7473856818dea4aeab3fc14b0acd59f6aa3832eacf724743ce5679829259de22f932a87030e0476a567588f60cbab39c6af052159c629f8122a6e711ec9b9566f88a64e2a999c61d08ee1d54999566d889a0fec254566b80fe0a3ab34c33d059e1b8c05f82ecaccf54149ef83d0ac6358c448756658df2598e23b861d0f3d59861b78868abf711fc3e484a8abcf4a243c5928c8703579c67983811b7e3b4cafd861708a23b3437196612cc63b6c23b96650f7650fc7035665acca5972b31c47f0f92598c25556619d9a36fc371966108fe598c252966587fe3582b31c35d1ac159867698ed90f82185c76d87cb08ee50fcab58e06acbf144c05b565d88f60d54252565b82920822b2cc67f04d5590e23d96429047111ca75873d10462454b1f56578cf606f60de86eeabcf579c67956558c061e1ab29c2cf16a5594613f8289080957be1e08083274550fe19e95ee8f4350fc3d0533382e21e849998216ac9f0d8ca21564d8a3e1734318564b824a0822b24c91110925902b23c6830cfe1e52b22c0b92c81590e1aa9368ac830b3c19e82ecac7f1b943018788ac7b117c9c5563b8c06171ab1cc45f0419104e9c18857082558de092854cac6b1bd496b441385da104c1bf56338dee1e7ab18c8a70a9d03a628980e8ac5f1f8c45d562d88d61e72ac8c4792b2158ae16880f5065958a6222873d0f090e061c08cf28b0322c42c0562787e61292b12c6f926b1588e22d80d1041204f40a3942b0bb2026c0538031286e582408380b6ac37033cb0d562185a20d3c07a870b09120ccab0fc6a50d85587637c879eac37032401840e981d202dab0cc35904aa0b02b0bc6df2c2b12649a98786ac2751f428c4917888a245c3c256118d02136ab07c6ab05210e061c0960a8a7b14f4091560d81da0cb2b05ced3045a3a421c0c44f2bce0d6c1c0847f094a12ac9b483f507fe1ecc3e48e711da6582cafd960981a25822b05c2cd1c8611bc1b18ed903e21dc42fc844510d224243c2873d2bf60834767560984120c1417f81472c0f19fc136438187023b6ab02c3ff013e07a2b00c47f089e1f2425582f7a6ee183417b938a8703113c1c0835b0f2e12b4b0087caabff0954aff878b060157fe12a839a8703579cb0295ff06b60fec1fa844f0956108c1c05569889e0d34ab45605889e5802b01c53b0b295806afd860d28550e0676c83810f6e3b4a1c0c3812bf557fe3cb87caabfb03449bb55fb9da6089c6354381841a3b4c7388e431d9e17e40688363088a1cf410482ff0f0a0494124890f10b20e02afcc0d1041157de0a8839cabe701fc01855ef8df24dc2af3d5e7176557ae48988a10c61579e1158ed2abc70e4c37a5371a6e21e7aaf0d45d05d5564e3b9875506c6564aaecc4532ad5245e48b837eaba310a418055c788460c02adbc157265556c6453854aab27510c3d0556b86aa55a623d84aaaacf11ec19955378eaa1e72a9ac36310d153ae22085fd017e52fe09a8206a95f0ffca4ac35d095922c64588920a8fb21d44895217a36a085490b542b81a2083aa06c67d26970bfc99fc2d50dd54cb602c950ca64707fc8e7531b88f20fb499653138ac21bd2985c05704cd47be13e832ca25b19e4134511f88f20fd4254511ba3de447c03980712235447e8f7912d00de447a8f7c06300ca019c8f752f380ca13f434e8095281a13a2978c6712b714b46026826a90cb577c1bb8864a56719d433b92f0a4fb01840475253837e576c912c82f012d478e03e933ea3771a7413b515da83656e2407c11f06d5156616e8342863b0c74427880e82771564299813a910700dca8c888328f922de2a4956a8c6b15c41d2956889471a4435e42378d224fb20dec6510e9104ee0de915d094646ec030813b25e600ec04987f327ea08dc93e85590a5a22da251c559037a457409d92f309f218d209dc13b0946572498951838cce00e434880610fea1fcc9d89347119a094448095512a3e0d8c2208315062e2d4e434884505d91fe62af950689472d4c8c184a327a24c6a251c1bd22ba141c25181bd297e4572251c1bd22ba51cc47184a32636141c3fc4b538276016411b927d237606f48ae84a326361a449a593230cc62d4c989850729292d4eae4813a9697077c0ae47f9846e49f4348813b0d7a199c33192532646158ca8344a3abe604ee11b927d0ab22d4c09d4297806e140cae1413ba37606f48ae8061046e49f48f1803709464b440df808f0fe64d1c3fa8813294e4acc3fc931b16964bcc2ac869f037a45740df8037021e460c0ff82970a920de409d4b4b8ff2) (ReplayFast.packedGroup 6 0x198427f94e08df71bec20e842f060a282447480d92d661c44127883110aa0d240fa8c1f03ee089465d46fb8dce10742178305141223a406c87112d6617742f285ef0bd6241c0198f711e5a19ac9f9882d268e217437d8f730e530194a4346fb8d9e1c447b8866b00664fcc9d888dd106a51cc4168817047a006c00e841d0856293c7c286a505524e947bb86fb1ef212cc69588d10e52197433a8f8f07360ddc6d04d2b8d261a547c88f7d278214bc7c08f6b039649f237dcf771ee208f400d801d083a10ac02c86771eda0e6432e83750e52282c6c388d10d261bec7c8875d1b4d293e34586bb0a0a13fc2838f791efa3e0402c959d27be4e547b68f6f0ae20e9403181a929a1217620e842f060a34ba373c41d085e0c1450488e901b25acc3738f710cd61c4401993f3106221540848c171ed51b9e504804f083a10bc18288e901b21c44b598a4f049e20c442e88550dce305c0848fa4982f0c4c1a24a4f809e407c28b80a31a550366b59902b01b23e340fa8c03149e3f9c02c90ab0a2e34aa527c1ff1f1903663358f8d0066093c4188835100651cc44480d9009e01647b08fe709ab17bc2f285dd0bd606e493e808f276a019c29790c881b33e3401981f503ee42ac28b8d8b182e32d426884d501b23d8402580a51fce04bc5af40d98bde17942ee85eb09f2031486480d9142f14bc9da48e994121074217830503f207d40fd93b700ae23a48558f8d1fce145c17381ff182d23a60fd81f9276e2824026841d085e0c14367871111d2293c7bc8f2d0cd2285c7b982930d121a94aa98f84949f1c441738a4f1a4b145c6e24a4f85ce3d2c517903505261ac43529095214613fc6944a2f86223492474c71100ae01340fd81f9276e00cc12d8a2f05ce23a47a58fd5149e40d4553c3110d2e01941a2941104ed293e0fd81f9276e0a6c14f907b214606fc3458a4f285a4d3a527c425085613fc2839095213a4e549ef86b1275a290e2c483d291d30b9c0fa85170cd21b9c6c58c171b3223a4188888909a2135409a8fc71e6a0a7c2828fe0945f1c44367804d03f607e49db8f791e5a19a450b8f73053e3e143459552942f0c4434b806511df23bc13b4a09883a10bc18281f9084a07ec9f38a09048209249db96c9154e00c450b8a2f05ce5ad47c68f73065e1c441888a4e945f12f421781f5084a3e2487a90a7218a28bc19790430622290c05f896e945f1a54020829d053e3d7487184f900ce024c389950f2a9d285e20e842f060a28240fd81f9048200c4322826f2d9207d421281f7133e25ac9978225142528269f3841d085e0c140fc842503f65ae4b598a09065e090c517803094135acc0fc81fb14125b34b6290f520520c448218243142e00c2b62d6c50a2e07e40fd96d10062191c51384db2d9d5b4625d8a2b2d9f1c4485556cd941207e40fd8f891f1a1c441888f73048628ac01856b3ad9a5acc7c456cd85c60b9c81456c7ad8e0c4c1879046ad8f17bc2f285dd0bd63e6c18893b4ad731074217830520ce5ae47ba53e7883a10bc18293e720ce3dd455396b9a0360ba40fc81fb2d8a145c82b84bb294b5b1c0184aa79eea419c20e842f060a07e40fd8241276e5b240189057097a145c82d8aa709ee13e483182b71e854f9e20e842f060a07e421281fb27ce5ae4299832d2d9a09049db96c9006212f4b678f731ed63de47be806b294a13dc27c8f85056e3cb2b67c2e72da22822b66c425083a10bc18293e70a660cb4b5c81f903f65b3c17396cd141200c425d96d1ad8a145c81a830f1f495b3e7b98f6b1ee20c3c1728a08ad9b107421783052d725b2c17386472d8a145c26d8a270e32428ab65c64f0c8e1b0ab64c1f903f609ac120864500615b160fc81fb1432286c01856b9883a10bc18293e703f207ecb5c80312d8a429cb63c64709b55b16821824120523e24978882d268e5b0eb61852d21895b0e34e80732d855ae620e842f060a4f9c8218f89097612f485390c500821a7403996b920520b8c33893f3105a4d1cb61d4a70a663edab5cd043097a431434e84bb214e0104322826b04de5ae487182b71eba5b0627c9434ad73410c25e90c500e61a7425d90a709ee5ae4b60889309cd5b0642095132d7f04247db56b98976429c25e90c509ee1ad4821807300823d74164838f0722024c7f290f90fea4e2445b53e783f207ec1218031097612f432293e71f12429c86280412d7240a4135829d053e3d7487196bd8a0a5aee3479434ad730b8c50bca1721c612ec853867105c6010425e90c513be0aac7ae84f92d75285e25e90c50976429c27b8a16a7cf12ec25e96b505ca19ac50d96b91ef23df402396bd1f0a1c6434784f727ce2332b5ec5dd05ca286c355841d2d795ae617284bb0d5610742ee803f0a2e5ae485196bd94561b7c51995d70f295aee033915cad730b9425e84bb212a19ac38c868f119a5ade9d888dd0d715ad632284bd09765ad41738a1b0a2e407c84a826b053a0a7c7a590a309fe285ab5ac1f903ea3de47be8f710cd209ac14d829d053e3ddc7968f850076141403387190d1e1aec46e88e3271251cc26980950a8206940df815b1ed928260fc81fb1412281401856b385ca3dc2aa9c1fb03f24edc7bc8033009a015c7968f6d0a0a554c35d854911c63e3ca3986832d6a06fc7bb829b2d655ad604a927d00ce3dac2978f7c9197)) (q (ReplayFast.packedGroup 6 0x1841278253905e023a094c04f1e8601647e5905f0382016c80d80d9a44a093a003c0091eea419c504841d085e0c14334851701b20ba480d804d00ae3d0c7e5800720be140c0e082970187222c048c7fd012d001e02b8fcb009a3d0c261803303ea17742f5809101861344440888511164d1c40187fd025209a434190710ada15247228c6f025a001a094c0571f9601347a181f903ee025c0d281a9037e3fdc829946503360a6c1d2858b205e52a482d40c3885e1094215850509f2418c82d912d0a5a4f049d5852f056a0a7c9d4906d20ea0f647cf9053205e0c641d68dec812301347a1825b04ca024428284f920c6574c82d409180ae3f2c0268f4300661344442888b10061ff409480078122001c061412980ae3f2c02681b91e8503660048f7520ce145c20e842f060a371a004ca09083a10bc18280d91f1223a485380091eba0134b5983bf2d7e431402690290ce208f40258fe5096600cc0fa80ab00da07fc06080a10ffe201c58d87d7106a04a412943bf8a5a036450480091eba013481496b3083a10bc18288e9214e3e2487a92f1106221541df90e30e26305c6d043bf81b228240048f5d009a40a420e842f060a23a48538f8925e220c440180332d66012c7f290f5011a10942ee85eb2ab614bc9d48fb7077e0c4c0628567098a36321dfc58b0c72402a046c1f70701002606c841d085e0c1450488e9214e3e24019808d2052015c00490e3077e5af455343bf81b210742178305141223a485380331f12023481480570012438c2828fe51f6e01846a988830fe651cc86c934711c6544c821951121ea0efc296943521890efe346868f21fa43142c493de80133f94853800909f2140c86290d90d4614b429793ad21ea3edc80580ab06260184a7f8d8a8013429c04690290cf23f9469787f50fe64e24409934727ea002426790c5284e410c14f83be899f19e435184cf27821b2409d829f056a410ca189088899f3f9485381f50bba17ac86c8567099e15146de80bf18cd002633c800900ce019403190c52086402c351829f072a4eac134908921b20db40df94ee9a5f34bc6c5809321b2402c03393ab21890236978883528e60234862806709f2024a046cd9b25e220d4a39882d101202346a98da18a5e3eda046c08d0a5a14bc87a8fb701560c4c06f4d9ba5e2349641a9473012e49f427c8d2491d300cc02d804f00b25acc8148f5d1fca23a469790d91b16402c6cd90e3119a20b49a38da1012e023c27f8065218a56748214da183f207dc0d281bf28ca066c84483a50b160f0486294a92085366e0198d8b20164eac862806729f9362e03181a9011d34be0e0809724fa13f4692cfb7154f14bc86248e99f121fd43f993b1268e4fd49f9956521fe18cc32f866f21c6422487c890721b223a486295dd0552410c03294a7290e3edc29a90f4920f157426b48e980ce13f40e094c11a5213a45ae90fd07ee15c49d740c58156031206cc41d085e0c1450480d9120e23a4527c533022523a647482e703ea013c0258a4f1faa07fc0518c02949f0b9c69748e980663cb4027804d00963de4b598f71149e3e146958f6d1ee23de420e85dd085617ac7c783a10ada23a2527c6690e3223349d888dd0a5a3df427b868f0d75241e06c8907149e14b47be4a4f920e036450480330a663dac6928f850d3e293c27c81a11ef1293e0198d251f0a019c04987f50fe64e249d89347149e2a9c14f8f730d3a529a527cf710cd6293a553c03303f207ec9db80571ef23db445b946d1f1d293eb5993f31ee1241e06c8a09006610742178305149e2a9c4838d250a663eca692c0670e32198427f868f29c1241e03384b505ce00cc0558d25120e428c02d8059204e3f8411e824f105a20c441a87d7100651cc0608127011d241e27c89069a4b1c6433084ff0d1e512c6a94aa7806614b417390c10e322a9c3fa883b10a60d141858d2500b23f642998fab2a2649f481c81a9037e1aac9d29001078241fa692cd2521292a9e33085ef03f217942ee85eb03f64e249d8824f20464edc84a85170a0a1342527ca4f0cd656e441a947301b22824019852d154e45746a980670a663eaa553c41d1a5619acadc882d268e1a7c173842f060a362c27c869f154e06848584aa780ce1a7c55386cb0552068481a869d294e14cc7d24aa78bba10743ca824908560e6c6cd8377154e36626cdc1a120f5362e20e82e7085e0c140d090951a5f145c6e34d2b8cea4fc2527c0d90d3e293c60fc6790d852a9e6d086df1b49293e173841d085e0c146e3869f0a2e068480f49078a2e4e3a06cc42f084a036407a833291d315241bd8d9a90bb4ec442946fb87825192373c1f903ee06940df81a9203a3fcc1e0819881b3282420e842f060a23a4b5980d90e221b9c37d8f3d10ba2a9c80c485d91d21b9c37d8f3d083a10bc1828a0901b21c44b5980331a5e21749d28a4f0552407448387f710aa124c1a44907806617bc2f285dd0bd6241c049809700ce018c0e590231fe64eac8124907806617bc2f285dd0bd6307c93e808f1f32019c4834c1f837e072c0da8fc5204a3fcc02c93ab203e13e48104a4f80663cf4165902707823fcc0318a4f0126023c28281a9203e01647e24a4f8d16198438885ef0bca17742f587f728e621544718c170d763e6427f89078a5e408a42ec6890d621a94810902700ce) (q (ReplayFast.packedGroup 6 0x14bc389894f120240944a48fae929f1c4c80f89491f492406389852f083a10ac33e950d00b2135c2ae83a112023f147ca894985c6559442e8c1692031c4c21784250a5e0ccc01a81f512920b8c7cc80ab00c20c4c61980bf1bc2253c0968900929f02fc0958a3f14821f6a4a4c713006a252440093b12aca3e640558061062603045018a071b0e04ac3ed4949806a1fd44298d8b182e0d147cb959d2d8d24662f785e50bba17ac81189192191249e12d80bb1e5a3d8479e89198e261a2c33396b72ac9096e04680bb085e07e421281fb276e096c7968f611e961c4c27b8f4f0a5e3cc4199831303f607e412084bd006207d469d8c3304ae364c05f8e0a84b707ec0fc93b7048202ec28284ff1ef242ac84a8713097a00c429780571faa00d4855842f03ea10941998fa5015601841898a4d1a7630cc524825b1bca04ac09687db12031fd404748ed9f723f9c8078901022e06a48238177074a4e92445c06100c63ebc9d68f96910f19f404c48839a523ff2409d0950daa407a3b4cd291edd1b5603386d48b6701cc9ab43bf892607fc60341c18a5a42520d6c1ad0d561a9c82641ada2121abc823416780ce13a206cc6d1284102ee0038f7501b2418c0e080bb20a6059c7a180350a0e072c04b87f528e64e249d888e3035a12ec25e905720b61a3c9f641ad835a415c3329483046e4fb45539071205e1a2434590750cf61cb4121952d20d906b60fc81fb276e222c80d80310cce090c35e8691205d059e06c90630382001c0468501102623b205dc0d920c6001c0e08167017607042cf80d920c617942f58c67035a40bc1df85b30b2e023427d93df20b516ce83a81a503aa3d0c2838b4b012d0efe0fb8b351e86141c1c041ad98ce00cc0d283db1e4e07b434887691fee07540e88f431f96141c0328097110651cc82b88e300b62a9cacc901a8177070406c9063000e07e40fb80bb03320e941e083c5205e41d40b3888718ce09e4553806511ba3d0c9c483be82cf07dc4768380817707040fc81fb1fee16cc0b384bb017600c4121902e82cf167c0fc85dd0bd607ec82b81671f96159c2a281ad12a6253c018416783f207d42ee85eb02b655cc0ac40bb9fee03648318691000e07042d988ed1eea10bc0fc841d03f612ec9db803105fe406c01f806f047e07d40fb8949124e25ec50a89b10176059c0b4955691db1404474d50d20ad16ce7fb81c101b2418c00385b3205e1da63b488878a0e14047a18813809e415a3b4c69118ce1af446e88e3271251cc1df8f43036e025a2d9cff720c61da4027804b166a0efc82b8fcb20ea221c2808545035a15dc2d9476991d2416c358906318ce00cc7fb859f0bca17ac7a18507036e204c82b87690b2e4f7a3b4d4b30536025c80d87f527124ec4a4184d304a241c42a0836d0cf61da2409c1b700c6141c633803300361794212805b00b2406c7e581172a321fd4a3988132762238c128837b20e22a9c83a872d0786506447687670da21eba474cff70b3e418c2f285eb09c21a3c27d95150b2a223c9c483bf12323d0a1dfc04f0096415c43f8fca84d3282482b41c181b2418c0e08c67077e00cc82f8f75000e10bc20e808d1a5e3d0c28284ff20ae416c02d805905fe406c7e584d711d2094441a947304d234fe32486ee9a5f013c02590571f9613dc82d81ff27363e7c05081f503ee34a47fb81a7042a2c5a694c1f903ee162c0cd4c678cca199c82b805b20352d2ea3988e3154f1a3435e488b80b6016480d93ef1f951f9e35893ac877f0704019801b003a417c06c9063000e07ec0fb865f0c7e19f433f867b20ae406c8388aa71e8601742828b4b0a824e74269888b0ffa1f9caef90530126019403183be9697418c7a18505203607d4633883504a2577c1b68b4b20a5319ea39809300ce018c82d93ad1fed2a9e838901b20ae10742ee842b0bd6012c7e5856d074215241bd80a31a89070682f80d920c6001ca86905703f607e40e08aa700610706003950d20ae201c06c90631eea090c817808d09ee416c9d6852d0a5e3fdc8368f9f00de0702553c4bd20b6282627b808c91d3157c2ae8fcb06f641c2094c0670396025206cc0d9100e04a2442c9c1044a2a22403c1f903f6533a334c6490de5134617f86ee877f3fdcaf7902e81b3036482b803302521a24351905b2d823d0c05186ca82534fa400340d980b6013c02c80d9025206820e0c697292104a67e58f4303ee1a2435286a30d4240bc82d907500ca206c7fb81290ae207040ec9465074a52a4420889309d5070683a902f1f96406c20e84250856414c1cc82c107a20dd41d68d3e825307e4212842b03ee066c0d181d907a1036602c8fcb009e3d0c019905f0382068435286a30d4240bc82d9075001315cc9794007883a10bc1828a090012419c7ba800720ae04a402d80591f96013c01983bf20c6406c127883528e63d0c06c826920b6019c27f809284d34eb413440d9a0c6406c12793b111ba19ac7a1868901b213fc82d852d20da133e38786b881b3406c1748f4303f207dc06c8d29034a06a4b5581991fed0efe02d901b20ce3dd4127883528e620b49a380591f96013c7a1803303ee0efc0d0905b0d4a1a84033902f20ea52a440d9431074a3fdc82981d928c90efe9d582699b163fda094c0591f96013c7a1805b203600cc82f81c1025213f482d852f1f3e) (ReplayFast.packedGroup 6 0xa7c15a80312086422425e8065037e37ca793c10f27a2429c01d842f03f210740fa81fb00a218ec1808241053e0954018904302b212f403281a51be7431427c94a28c7707d40fd80d486473e240038323218a14bc2968fb721ea02ac6f98f5d00c21b2c152863b20850c8e0fb8381000e1384191904300e637cc7ae897b09fa13e486c90a709ba2d3433b8f269be737cc36543238bde1794191949b0a6d3c9e0fd81f9276e382e8148fe5083a10ac8448399037e023c3fa87f327624d1caef943121f243f4396855d0e9137ce15e8ded821a02626f2c1f903f6090c04380309bc30c0406a4dc58ce2011ca0d93f29b7b06d404b463b86321a5ca3f416f847e20249a3827704e6036c31d816f0fad369ead490289b4b089c6704da19aae302c1128ca69b37181c22587869b3306bc05e4d53a0c613fc82d4c9f949201ec7d284f71f55319e28285072139305e043953090f7212443d4b49aaca21741a24a4d862237ca51ec31129f6521a4f3c09913ce03bc7984139879e0eac6994013802604e2517c2e70e320d124f3c0d7022525be0db857525e502ee4b782271345026600380991492279c05180ba90673de47c284f71ef9134641984d109ee140485e4833a12a428c27d909c89a3369c86040bb83f207ec05d86450c8e00c205dc007013229244f3842f03f210740fd8a4d0062194c05d82b709a102ee0fd81f9149a00c432980070dde28bc0fd81f9149a00c425e8007013229244f380bb0bde10bc20e85e505ba0bfc14e82b3169228f484a90350d1e01cc6cc8a49206a14cc4198fa4969312f481f90c10d3a01cc5a4853310663eca5a4c4bd0bde17946cc4a3d897a10bc2128b49065e0424b638a3d09ee40e47d590c91827544c3899411182d2d2625e842f084a14cc1968b4909ee40e47d5869118d1300e0359562969310742128aad147a0cfc2528a7c945f07ec0fc8a4d0062194c25e8007013229244f3842f083a07dc7bc8f7d0dde0bfc15b8a2f1f092936003842f083a090432a84d0949319f44f5c04f09b5279e04c80bb085e10744f3824105fe27744f582e30212090c7b984252d623dac18789e093d707d44b382411ee202fc4f649e798ce026405d85ef085e10740fa85e50bba17ac0fb89e7009a012c17f8a49182627ac7b88fc503fe2fb408480a11f320e0410a84f70a023fcc8118d29204927ae04c89e7083a10bc02682ff1492012c05d89eb05c63db24f5c41d085e02644f3804d05fe02ec0fa89eb1ef2319c04c80bb085e10940fb810901423dac1c084f70a023df47c0852d1a523e341998f6f0626069c5a44a4983ea07dc64f8c03044602845a349eb85c629224f3c1fb03f200c4322809903ea10940fb8969133227ac13680a926d208944f349eb897a319c05d842f083a0bfc5268c131aa613dc4f54c678132366c6338da09b37366c7c280bb085e1074120801b05fe409c1718a4c9b43366c8518da51b41369e27a90d49b4b366c7c2809903f207d40fd81f70a5a43041c084f521aa53e47f081ff12d22fb460580310456028458c4da19b363e1404c80bb1b4204242178425066602642f785e5021254c429b4da1a1ce10bc212903f065e0c440fc81f503f630144f18031009607fc7f04d9b8132001c2f785e50ce61b1c34f86a31b33042429b4c1398263de26c6c1312d2d354e2f785e50bba17ac7be82e3204534ee7d9830f207d34be80c830f1f31319e0fc81fb0976013c0184c1385c6407a5a5c9571306088c4e24a4d83f207ec4ee89df006129260ff8c02945f13dc1c0497b83f207ec4bd93b7147d280e0e2809684b73f740e58fce824f024ca0e9486817b0194a8594868133026429781128133096c5018f5901763e1404c8007085e07e420e842503f64304093832f048628bc25d867d276e00c417f8059017a241c86a84fd011928be87390c10d2a3d6401a96c12145049e12d8a031eb2026487381f7145e090c09390a3148313e41c041278d2a02ec7c28035000e10bc0fc841d03f612ec33e93b700620bfc02c80bd120e435427e9434817b3f8481382e3047a019c25a8035083a07d421590eb074219bc1bd82f92b7236646098127105a02f43eb4a2f8132096c50190e70d2a3d6403380bb1f0a00d421781f9083a07ec81f831104ee2104a39809309f2428c9db82ff204e0b141718a2e940710742178a0305fe001c33986cb04ae201e40386c2947f00d401d8f78942b36d460a8227196528262f785e50a6d281e15a86ca9407001c33986ef0c921b0a3b4c22506850266003876929d202624d8c9b109fa13e484e49b1a12a140c85e497b807200d47b84099800e1da4443825b01763e147ac90a3006a026481392f10ce220d4a39894f22ba354c033897a929f13e44a740998cfe02624bdd0c10a6a3eca4a9c0572d511da6003825b085e107417f867f0ed202324a7c52d2181252621784250e1a249e299832c92031a7c9f4476983f607e49db852d0ed24fc47ac47698ed213e49f890c08ed34fc4851425b800e10bc0fc841d03f6023412d81c1276e0bfc44341c18a5a135428284ff038113567a784f71e95096e04680bb000e10bc20e825b05fe249c283850509fe13547c08f711ef23df401c867d265a135c2978f6d0aba3dac7c7806105f206940d4876889ab00d448c8901205642acab2932d106a3f9ca3984d49203))))) (q (q (q (ReplayFast.packedGroup 6 0xb220f6c12703da1904019803b0072001c0fa81fb01aa0bf4a86901e8c831904b5d800703ea07ec08280d51f560b7417e80612042024c41788cc8c83001c36880cf00a6014402a81f70c821fd4049809700ce019403181a5212a3f6481090392002199492986fb20fd190600393b10c823f5480f866704a21bbc1bd867b216119069c480072d763f6445b90cd0cf61bba0f6c12703f207d40fb81ed04861b5440996bb21921a2c38986412a22199446e88e3271251cc2698093012e150402f8063034a40040cc83c120fe06fca4f8fd88c83001c0fc81fb212a12ec02a8031151a017c320489185ba0352409c243000e07e40fa81fb0066000c01d8039132e1c4c5468891130601fc01884bb102a204a546c5ef03ea17942ee85eb03f62054811499783ea07ec40a902a930707d40fd88151f311b56093800703ea07ec4c18033132d07b6093800703ea07ec36a869103da416c4439435132f00e480d881585fa03520f6c6d50d22049c40a90c903da221e019943483db205479580650172001c0f681f503f6035408282fd1f7240ac01c918301252056348806528291b56093800703ea07ec8179039208e1c4c36a90190fb70bf402980d4824f001c04c801500be20543ed807f195a221c093902f1ee600d4049947311c65434415412781321f6c03f8cad000e2054443812700fa017c3488997147e00d401b8f751efa3dbc6548f8d1eda16cca0f86631eee52dc7c749978d22026402f80930fe64d1caa88997062250d482d49978d2250d486441278132017c8318f85207e439c01a8126910f026400a8887151a265c8604a8d89fe2a32656c5330fb532a67c28f6f1ee63e4427f88d8951b14149d99094938b1a7447c4919aada43aa443d423013200546a9899721823df42829095110e24624cbc4ff09f2543485149839aa6416c831906d0d1650d24bdc7630b3925e6831850520ad241e18c8f9e905740fc82395112069205604c80810fb7022c089442b8d4a4fa218bc053062d0c8e1d985771cf50c5e33f82fd04d50be617c8225045a260a17cc979044e2a3211dc9af12ca08cc4e2420595ce262411389cc82df0bccb2c4119838e0252003c007002a0c8c853808d02323edc040807500fa43147ae900b09fe13f487190d927a219dc26e82f51f124ee47f290f902de00d42a08117035240a4337837b1029046617c9043011a0c8c853800700be0054217841d084a10ac06b8119201601dc0428f5d218a13fc27e90e321b24f4433b84dd05ea3e247f290f9006a05bc81483070742382c1bd8b4d20ce0cb418796b31b0d05be26e867727a210bc20e842b02de56a41368305169a0e720b7c42f083a10ac15882b5060a0e74a2c41198646429c0038015023205bc7ae80392052080e34284da82df046419190a7000e0054217841d013a04340888f89060a00fc6d3411982320be419190a7000e005404e816f27a2136c0878685058905be003805f023202747ae81af011e1fcc40482152a663e2208cc0d705f2410c19190a7000e0054217841d084a07dc08c8f5d021a0444833832d060a0c3cad482152d6632ba08cc90705f2410c11f8323214e001c02f8f2903da10740fa85dd03ee043c7c481af042a02ac047899717da1fd43f987f7040607fc10287db02de20ac7f28119062e0c54afa88690f2a2424656878719521f043e1823a920f035c17c9043085e10940fb9067065a23fe187821519410be60468323214e001c02f808700f2020c8628f5d201613fc27e90e321b24f4433b86a509ba0bd47c48fe521f200d40d486c9053e0be4814432383ee0e040038015004a0c8c7ae850509f200ec87190c50d4637940429043201623fc8148671120e2d34aeb908921f206d41d58864920f001c01280151bca410c8148085201602047db805f085e10748338301061e241c7c480ab2b7205bc4164907800e005431d48ff800e02148058025002a379482180811f6e1a8c02f867911fe419c4839089056a574a483c30f036a0eac93e941d04e523fe33c82b10d8d0c8e00380150bde10bc20e85e500ea01e403d80771f6e410c862869d09ee13d487190d906460adc33c95a1021a0c1447f85368647402c8218323021a3e22191d029042a07e420e81f5085602ac1918fe503ba056c0ac856107362d349e49066864718e40889066800f3494003832321c607e40fd81f70222042c7ae8fb712f60e0403084ff0a0a141c86290a721b24edc81486671a5601647f281b9011e1fd49d8825106f643e434089069a5712f40fc81fb2949349619190e3085e07e420e81f503f607dc086810f1eba0e0428290a7276e01546f04a41a6924fca191c323148204347ae4a4186464f44853803b1a4a29048218f6b208610bc0fc841d084a10ac0fd84bd0a5e14b43518fb721ea0cdc18c89e10062014c028946d20523f9487c83a106f634c2520cd25064610bc21286a50526290408793a894830c8c9e890a703ee29048624d2586464f44853803b1e4e3f946f990290ce234ac82182a9211206fc69295da9a570c8c0878f271fca37cc814906727a2429c0328d2b1e5a22049a394872d8643d2796d3d1214e19c401d829721b23cb47b5d0c509f21a74a1a4f2da756362c8054d2b80ca19c401d87f50fe64ec49a38251290e0dec87a8d2b21f137ce9e890a7007607e40fd824100a6) (ReplayFast.packedGroup 6 0x516c01d88dd11b64e249fa84d30b46059a207c40f081a21ba40ac0390cce4e9a193c11f064d201e9c493b111191b9e03b811d039e067a36ad515291e566a319c5890c9517be33d94848bcb1e2c3e544d586f60942212c54904f30dec6a241fb8a863b3a0f6c3ab04f1070610a8cc0824f089474c408d824e07b44f3800703f63d5404693551e9613d428081c11e9d0d1e1ff82c083f707ec0f6c1ed00f637b2134c3d3272907ee093800703da07ec0e0c1c11eb107ee09389e7000e4d547a58f4303da12f40fa81fb020a3cc41348de501aa3cfc16e82fd2a263cf441d804727622332134c12713ce001c9aa81051e623d2c3328f4303da10bc0fa8425002a00cc02880530a5a3cd479e8f6106661c4c1898c3304d20944096812b09aa56f41a38f3f10a21ac49ef8817275a15c4a378f3889ab07dc1128cc684d307dc4168831268e2154a8983471e7e124c1178225272a305c7a383f7167107b6093800703ee17bc0f689e726aa13541c041ed8bde07b40038a49021a026436a85e504d2416a2f2c07700f218cc81c8f7d20021a442f246d580ea07dc64f83808c6701dc03c868f03ee0e0427b8833206a17947fe45ef83da049c8318f592182043404c8f8500f201d403b903f1f66401c34e85e5815608549e4442b80e61b5212dc073265107b600386732c3e001c480812703da096c00a805f08560274365442b824e001c0fa81fb13ce3d8479f9355290e3d2c41d93b101aa0b7417e8f3d052f011c33893f284b7001c31980070ce6201a0f6c5ef0bca3d0c14b85ef0bca01d429b4127800e049c2158007024e240400386e7011a07b412d950d1361096e00386e7011a07b4443882b024e07e40fa950d102a096c27c903900ca521c05e883b034a4ec40dc81c51fb241fc4818159140e43341b690210cda094212dca0904b601f44414887a19213e4a8690aa910740d48558d991ff9205601c803b03ea07eca868a3f102a407a417c025285120ae00386e703da416c04684f911d1204ea3980928fb708cc1168b168df7089c59046e783da001c31981268dab1a74a3b4633802a17bc2f293e90d3e0a5e29b825b820a02620f6c1270d464fa400341c18d464fa20d6c2a92ba5049e0458007085e07d42128127035a4d544bc81ed09fe1414633909504b60054019805100a607047ea901f215614bc19986670e263e94030831318660a5c04780bd0fea1fcc81a93b1102e1ac49ef939504a24eb42b883a5025605dc7fe4297834a06a4441425b897a001c0fa81fb1bca035481a810505ba0bf43488fa5203e23e401c9349119907b60d68127000e4d544bc808b085e07d421281fb03ee428c01d84f9218212f40f68de501aa40fc08282fd065a34ec162852d180a32848738223017907b628190d509f2430401d842f084a0054028894f1fc2439c2978fb3066601840f6808f017a1fcc81f88170d624f7c9ca93ad0ae20e94a68900683db06940d48d29200d06b60f68297207e18cc86081ad0d3a221a0d6c1ed052e40fc032812720c606b4851803b0116001c12d8093204e1fd433f831705fa09bc9c482c9071e0e447f088b721d518ce093829703da40fc8318065035a428c01d80930fe64d1ca43852d21cd0a5e0f6812720c606b485181f70c6612f46f2805100a63f84813867124a61b548428063200e1bec0d281d9012e43543fa9389052d1b560f6812720c606b48518633097a379402990270ce201447f0803b000e024c6e287f505ba4e249d884d3116e09442a090eb06da595a320c6510ddd18ce00381f503f6430431987db204d18ce03381ad2146096c0288fe10ce2019c01d800703ee024c92987f50fe642149c493b127ea134c45b95c304a2150487590d506da19ec3a4872d21de235c80381d90df5096e0d690a303ea07ec4488dc4835b001c0fc81f503f612ec02a80d505ba0bf4813803904b640fc1218de50062430402f807f0106024c7d990070fea1fcc9d893f527e6531c46b866f21ce43bc0d6891884b700e403280930fea1fcc9d8934727e618cc47c81051f6507b6093808b000e07b425e825b006600ec01c80371bca4d54320425b83da14b409381ed04b612f436a8de500aa0144029905721561c4c40946d5824e096c0039355206a0414032809320ae5b1c373425b83da049c00381f503f6130c12d86d5002a017c040852d01aa0b7417e80931b8a406c69786e68dab07b4296825b0cca130c0f684bd024e022c2178425065e1b54817906d00ca20ac02982c50a5e241c69a482b83f207d40fd803101aa090416e8dc520351b5608296c70daa018404986e78fe651cc9a388e32aa220aa36acf9b0dce01949ab425b824e07b425e8de500a60144332825b0daa3f2ca88852d1fcd1b560f684bd1bca049c02880530cca096c41787f50fe64e249d89347102e134c43f852d010e12f46f280530cca1b54028808b085e07d421289830666305c9ca82cb07ee0f04445901b04a204d4591488b8d62222c043951111da15c49ef498389c2035c3739511273520be0dc80968dcf17bc2f285dd0bd6285a12dc01503ee23744719389276251cc2698093012e018c0d286d51f821bec694825a8dab1b54373481383ee407c7ea866721561a2c35d88dd11c64ec4a3993ef012e362c83d81a50df63ff236ac13104a1190680f8fd50cfe0c5c17e826f071e)) (q (ReplayFast.packedGroup 6 0x19fc42645118eda14443774373acee5abc0af40afac7a2c5c22f877503ea11f480e93772cee12ac1f9832706a20d5c05742eba7061f7c1b982ea9dcf3b9c7758dd70dc63c52773cee70dbe3d52773cee71ba54a2e22e8434a50f14cca34525380e6354a916c2ff0da2489633f86eaa03f579c80f928aa3df11b4a9a50e78ec6520239ac7350a7e0daa3d0cebb21ce3a0a1bec36306f90ee623887a10771427684e8e82a3771cf42ff8131122d460e3e59568a2cf4f6c78c515d88f2589a896c1951d5d44260988c7ca1ff11146f250fd8482090c16150f98c7e1c3287ac47d26d543be0b681329edb3db443450eb8d22547a873c3dd1ca525e625a8978a1c71d8c9e950d99d760f8c5ed50d58e6e1e527e2c4851f89433628286bca1931a8c32e497980e65554660432986d225e2059c329016543161f984ac8fcb11b437c86192b2504ce23887552882253a095c12b02661f923c1c873122a1e0a860c2ff217b19fc85e431f863e551a85ec04d04d942c633c8302a15719d43a250a7860a0c0402995ca8b0b11642c284a8a1473c6c84ec7551e0d425627686b29c17068c0f147018e02382a844c66704a1421621d82eca0ff192c96c507b88b21d043048794a0eb416c02683988b5f16bc5ed4f739ee63aea838c51d28fa58ea773c6e51dcd41b60b681691a190b5e16b965ea0cf0914121832e8e431fb439050638c421ec282fd289245a0ba48b3505b8732410c13550578cfe1bb2829c6730cd21b120c8c191031600c2826c70901060cb2384c709066540967948eba8b0b409458b40b3816616127cfc60d03ea58f47cf86d127c91b3639686cd0e85411e29f85f09f73189c9ae8fb8a0870e64341839ca07f02140cf4df386ca37ca426c2c3059601e49d240af815e10d21d8c475109a0ec281cd0291d7540d63568766a05f189c9a643a7874e21a2815c6af0ecd40a67db8f1aa04f18a49ae4ff38d3e3fca812c3932ced408e306967707261e52810c17f2ab11c2638494bd06593e7e3ba888b27ca18a43538f9ea03f1c3c9434f2b8eea115479583010bba0e443ca404988aa0984024501d88fa12a237fc6250f5e1eb437f875ca0371f2c25650198e164f4c3578f428f1324543c4500f843a01f499e500b88aa054c0698208a00f2424800d331129d3ff62ea85d90a6d3fde3a1839a9fe71a843d84fe788520bfa7f2c91b129d3f863508766910f06047f088869f5f189c10e8faf26793f861e986af052601fc10c483380ee067a024c04905fd098e13188329fbb0ccc19686ab1fb301e4a5e4fd58d3e1c327e7c35709593f2e16582c300f251227e3c6191a8939ee2d1935a91a305a41db475382ca08722d7ced30b5e3bda3a8c60b1cf51ade3a8875311a21ada1ddc08307750d861b083989e533ca478c4fc58ec61ec27e0c43d087630727dcc0f726793ede3de8f129f6705441cf4de188aa37841cc4faf82f203da7d5c6d905d91b5e34f865c85b30b6436b487b90f65a127cfd35d02c53e6e262851c9f33060c07f4f978ef60b5421a43b187620c6a7cac17f2a553e4637082cf05d503ee0bc853c81ef03ec07b4f8f8c4a1eba2b4c5b50a7615a27c6d3350f0d3e2607e95169f0b09840a6839e9f031eccb1d4f7d81060a4a7bcc5a31ded3dde3a1839c9eeb050c0a980309ee73a0c1f08bda9ee3119c2348cc49edf5ab410e4f6d859a10d27a7c429083610bc7a74f6b979e05c45a14f618852106c1cd4f5d827e00c27accb951cee05ac66e4a259442289432e4ae595c62b9432e4f558dc2370a3b0c6030c0e31ca36bc5110dad1d763b0875c9e870cbc7a183329e9f4d9cac284349e8f11a42328cdc9e7f119c79f4f4380fe52f279fc4651be13cf63018aba9e7337841d04f2b88aa3caa79ac05527713cc603c828e9e5b09841814f2b86020e0e1c184349e531f0c7894f278c52122c3d84e7b82ae0842705c7070cb91d763ae865c9363182c4d84df3890610d26f6c8492d0930ce22b8c329bcb1b7cb2a4de188520c1a6e2c8751095369e22b932a9b1b09541654d8b88ea50fa6c3c9192c4522363de888c902f13dc40b46d58d3a1b5205ac1f5016904a627e81289aa713dca454d4588ea5872481c47d120523a630988e89a77198c55344d58cde1352698c4451b1934be04f968e9a5714ecb3f42f788ba0bda694c0652be10ef609083bc83e701aca53411b83e6046a692c1ab292528261a58a08932f18744cb494f88e2253a660c073237532be1a9960c995b19cc9594ca98bfe58a2650c4532bf522de28194ac808b011445b4c9f889258fa633c45b285530ce30595b691af01c446b482b88a2083207fc62701fd0e2633f882a864f0e241934b3980b656a258bc60d2d292a3604393de947f016ca2c4a1788fa5a7a504c4890e0e0a0448549e7a7664d5417f49b1a656083c056939e932f11dc3ce498388b205443a0839c92f309f4a29494f8c3254da07fc48701fe088248cc0d12cb51e6e3ea93968b9f3e0c7c085f087634cc43cf879b0b9e0ec443449078846105c1ac8300802702ac01e801292070d6c25549018c4e23b6079933c91d316849ad4891890247ba446c46b0df20cfc9b8488b8c52122c3d648878302120c1e74883a67a0e02437c32f066602b4af9483388aa57441cd416f809a0abc0b7482b80a60bf41374817807619949d3868f0cca) (q (ReplayFast.packedGroup 6 0x2eac5cc83dd1711567e038857b09d5567654685250ed9566610e8380a617538c60b930b0902148c20483d2a9bf01dc02594de8007000c601559386ea0ddc8f2558580ca024aa12c69d284923ee47d8250a46b4fd42755233a46613d491a4edf88a24fba6e6cdcd0dca3b7aabfc44d29f6129aabec11109591e3e229878e9edf11f47b750ef86c643baab9c3fb26d255b6256956988fe1f2aab1c36507e257daaabc357089e5642aaac7ed1191554e1a08498aaa30f7424c54438ee60b3ca218d449f6f32a439e9630865711dc10b429185220a3c31f832a92071efc7db4129807204a2194c3f706511d86228901c81f7050407d47038bf21d8226ac04309a90b5e227890281f303e416b42d98e060b62833c42f011a1b6420e83048fc301cc3f0486fa0ce21ba209c4410825551e22a95feaa8b116cb04553782ca567aa9ac0852ccd54ce32286c8926354cc4b28231126154ce113822b125554c61188bfe84c719d413152a9845626ba92dc227165d46de113822b165d466e6558b19844e08ac58c5197a4b6465c8db83112335496e93d92a924b524b611a892ca8df08b4a374c2384c2308a7c6c43f1f19007e00f801501a954b6121954486cf04fc1b3552b85f226bc1198964aa3308cc67555179932089c6904d138c2a185c3098d12aa2b15741ce543f8c3e16522efc5df287d544604284f2aa1f1ac432e54fd8c1a59dc1cb94fc9e733ce426c550b8f0e4cd4235950990f21262a6cd4d1227a53648a954ff8c7e13caa7ec4590f2953ee2108417073553a612094e8a9df18343ca542f889a50ba3a8c4570ea137ce0fb8df2a97f0c44a5f54d1a9a24b9c27c92fca9d3091418054e1a9a244f4a6cc4f72295534627f850525b5533e36c808c86cf14fc1b354c78cea19e41cd54c58c2a171aa5fc69729b1524ea4984d8a96f1d547594ba3a96e2e8c2d38ea2a96f16b42d08ba4a96717ec2fb85f518dd3ce602d8f38a95b0eb46a8549388ae054c02a8208a88f511c2c954238c4a122c10e862509163c9cb4f934d2926508aa53c4db00361972a52c6470caa1bca968c67f25a10d9e1b395ce8cd318fc33454a3844e08b46305435a86a169c2d88ed0a9271964327876aa92352444d5822712e952461168da48fb7524c3ed8ca29ebb01447ae4da5a92233aa59ecb3d1b4a315a59ec22d04662fda3edc227180d1bee3ed86fb0fb62cf41188bf4a93f524ca4dcceb292b089c6305493845a52461198bfe8fb708d43ed46fb84561beaa45c67d09ad3cd633e8f349b77012c7ae80a89847053402e443d8a2e36ea1c5c43d087610fc611438387160e0a79cc45500aa016479c54859dea2f4c2d08bc8a88351047594ecf8b5a16c47675481887610fc5184e9f8bf217dc74f547f99d608ac5d5527b86260c3c93d52a986324aa27fbc241048e3fdaa3ecb450b5a341aa3bcd0f0b42341a7fbc6590c8e3fdaa37c22b128545a68b482e9245d516675485ab1d21514e30b85c6a89f26dc4cf963b13ad3b8e2fc85f70bea3b8aa25c6131a1d51062d08ea8a87f179c29b543597a616945d9472d873a1cb47bbd0431eed3bd62d385ad1de950ae30985c6a853184c2be542383063ebc32b864d0ed5507e3058c66949f0d640538a4ea83b03ccb5053ff804200540b051678cae19143a44847ac82211c6a2512589062402862c0f328d11c86390891ea1470d6c9c94bd9860a015cb0348d187ea12b21dbc3b71919105665c822316c90ede653822316a106f60de8d76863b4ffc34f944e837b06f423f835d27260c741ed84ac863b394c476835d295e06f4312847f0f5a4f7437b9397218a4e3468b831d191e088c5ee431d9a2e1d3c1db93b72afe113c710877108e60c745958c4f183a23441b192b310bd0c76741831d1ba90ede6458d1504462f6218ec33d059e110c0f8846d06c61dc420a831d10c208541db42ef85de3d520dece5306ba52541f983ff11da506c0fa8451095655ac21391670c1a2c5cb1e967726ee57f433d95f5037a031c377864b033a3d649e186510ca619543a4939f013a0e0474190a3241e4494281921ea2cf345c78d91670c3a3c4c78c8e211dd211149b7cd4526de3792a0dcd1717b6088c64648ed8c4e11f44765419a6de1e1aa0ac36325650f260c2828907a90c861e483209ed708343a44f599ed63d629bac67326e9504634187449a57182c69553ef8c16083a836c6830e95048609084349ed741b47b553e79a9e351c1ee8d569f3f122c0fa877708be4d9c7cf53df81a60f2e0a3820882430f2c09042ef9116114480e848b0c5208741e2946927ca07d43bb8121086a02cc1ab82ef298a0822090c1210e671ccc1b540fd81fa0cc2300c4430c0252fa7e7c3ff1f9d4f6e1478f310106078a9dbc1ef03e22fea9dac6090ac94ebe33d874aa74f082439e8125122d0ca60bd8328a68b4d144a75353887e0f746549109a6a64fea3a9c6270ea51f9616787e4826705c40994f6f8c463dba17bc2f71ea91e0e0969108837b19ec0de42e188820b841bb836f0f054e6e10f8cb88a2302e49bb41bd8a2206f29c7c31924c1436686c8e5286ff10e41bf536b847e542413a535b89de02229abc43f0f0d4cb6305876ca04303dc8108030a65314fc091842d0be11cc63568730a5b311bc23b8e86a5670b3c22087de9eab1144abe48d186c60f7c468484d8c7e) (ReplayFast.packedGroup 6 0x42d481b907d20b23f5c53ec3ad2a79249e213842d124e0f4453e81d71f070674747c5e3084e042499e4deb94920c1253ec42d084e0f44af78431083e36243428a7d2102417481d90d1075a2924a6584a5218e0c147bf849305ce36a253ec4fb207a418484190df21b601cca1886610e322392493c9271b12381453e905d09f641826c4cd8909ee13ec8504d89a17e140484c4a7d8862109c31f86a7065e29f42188427065e107c27b84fb207a420c86e90a106222924a6590db094a0c147c1849305ce362253ed03b21961c4c1888e26924f075c2df48df8eee192a428c6610cc6573c52490fa868b0d144288855268e237c66086b90cc6412a440c71d0e264432139c00105660abc14e82b70eee421c820906504e6430c039869d110229f41d283ad21e2249c35390e9290e210444995bb0c95249e3bc87771c0a249c3b74a7da0ca421c20f842714fa12942498e6694fb41048618431084e10b41e88a7d0d4e0cbc87490650622421c20f8427094a124c7004a7d8ef21ddc7028765124f42942c684f521ad220615b829d208209cc86182af0566421c80488d5075620fc433906529e2421a139c2af056e419414e9041056622041399041210e40241d5842d084e0f3c2188a7d0a6a0cbc4934a7da082421c80483ab085a109c1e784311bd5220615b829d20820acc84382af0862109c216950521e20f441d6888114fa37ae1968927a0ca421c20f8427124d29f644082b7053a410415990872a0a43c41d6842d084e0f4415790650862107c29a832f124f12942498de891030abc15b9065053a4104139c311124d000615b8001110209cc861488180020adc440829d2ae24102139c001056e22049a382b3210e0a7482082af20ca29f480487790eee14bc7da830f00d607cc13994310d120e947ce90f094fb01bc46a83ab290e430c1398927abba43a2000c00110ff178c213959889db1d9c8274001853a0abc15988811bd6249c46e938900021a24348887f2bdd000614e82af056622046f593470ef21ddc00084ed2a26547c1d28a7d1d1e3ebe3568f9d8b221dba747d3f5268e521ca8f83a52a261de43bb8e8f0ede1a9ca1390ca9d1f15c42748faf1f5929f64409347290e0acc53e8fa3211a14d4ab8908094fb22049a3948727ea50c47de910b0a6a509c86844ed80020a7444093f509da139c81d44ed853a0acc15788811bd6249c46e9389084e10b4a8283d110fe178c21384ed110521fe2168427053a0acca8283d1097a01343bd87790bb617a41208e050cba40dc341825d209601147e486e7039e04742c5957a80033a3ca828e8f00020a7415782b3110237ac49388dd27124d1c53e807329aa21fc7ce83111f5f14cc8654f9da8d6107c21384a51bf3124c6fc487f88621de4213877706160cbc13a86a7074a38143b790990b1a199426990bf0a8221fca418fdb219e073c41b4a7d853a0acc15788811bd64fd402682411f5e40ec0368f9d28d6107c21384a509260e0453e80e503213ebe81d946b083e109c25284932ade2e7c213838114fa3eba747c29d055e0acc4408deb27ea4dac74754d5aa2601cc7d64e8fa8d610b421383d1083e1ddc252849329aa40ec8278e672ade0e047498b9f0eaa060c747556f83763f24373857127ed535603990d1075a399aa35d08100e640ca9b5c52f0bc6109c44144ed89da029ca354deb884e10b481890551bd60f4483b83ad1ce137ae9a3905529ae3fe49fa94272a0a4172440c2af053a0adc46d888120ca40c434886bd291a19948358a4920b1220646d888105660abc14e82b7084e10b44939087208237ac861807326d61d3ca6a88d9075a50c41e890d7201221040eb8893284a15c43738fe3210e107c21384a52a7b124c0dd8b8ca6d70adc14e82af0566236c49388811bd6430c9b5842b20814dae15b90f11bd6430c14e90410ef21ddc18890e929420e944794e058ef61de412084bb0d0a19726f5c2b7053a410415982af0ef610c42f684330bc6109c2ed85e9048212f4a9e90a51bd643c4398953b0d06435c2b290ed0a86520c0208f8702020cb47da830f1c0937ae15b829d055e0acca9e90a5096612f482090870ef61de4213842d04821d3c34d83ad07a237ac32e865f0cfe1a0c87290ed0e564dac874956f2bbb0c3c29a8fb4aadf41041d6869b00f609d441f88bd0eb215c4aa6536b86221b3c9b54deba0820eb421884270d5237aaa9ec4bd2082421c3bd84310bda1de421985e3084e176c21682410d0a1cc432e90f107a21aa41d68deb865e43a41888dea924f01343bd87790482249c25e953d0d0a197434486a9269e4f2ca8690f6aa7b12f43bd8779048254f432e86890d5255bc9e590acaa7b19fc34195d30d22411482587192a79574e9a7952121f5249e21884272ba6576c49395ef2bba420481985332a963e8aaf7c68f0d2240eaaeec77b0eee5774af3c6a70e195776a90934f0eee5774af390b50276443caa7871d0bca444aaf3c3ad09461994a509098abbb40ecadb9036abb7013410155d3aba64f2c86555d38d1e4f2c9a790f72b6e292485650db9492436aae8d0c3214a13e47ad55cf8cca198c85955cb8d3a07cc9a48296ab870b949f95165a2ca13dc27d9172a2cb45c4280917890bb0b948b2434990ba0d22adcc7bf2c5956de33284f728b556a622882088e7f150c336873eab43)))) (q (q (ReplayFast.packedGroup 6 0x1ace3bd87750e99136e0329431108251cc0da8097036a2ec41b6806528622104a3984ed0a0e13fc35984db0a5a42b4a8387f90aba3fa4692910689b71d3c2f185e90b3a4264a8385410abe157426d46b3a17e428486e86a91c0918de15880011eb63d0479d86910d6618dc46f8f630d523d4446c857b124e13ec7ab4637a8f24d1c46d883f117a0eb434880010d7218dc33286630eb23d347b285772a0e15747ab48df8ef61dd43878f5f0e9b0bcc82b46b3a8f24d1c46d869100021dec3bc82411c0a3d3433295b70d723d4425e865d0cfe3d7c38781ed8a5a3d8a002c203056210b421383cf00021de43bb800503da40d47b341ed897a1dec2f687790866178c2ed8777048207b48208ff5209e018c0da86ad0e6238143b78683206e162482584ed207a1acc3fa41ed80ca07b435690f1202a535c0da884128e613b485a80970a0e541c86f855f0aba23f2276c5050e9907b603284bd0ef61de43bb82411c0a197432f868309da237c0f6876f0b123e720f6c1ed20293e763bc85e30eee17a43b3859691bf13b43bc8777201243c485290ed036a1dbc01d80950b121fd486b86b3a71222da276c7790eee13b487890a50ede140c2c490d689db1de43bb85070a0a42d485085890edd001610182b1085a109c1e780010ef21ddc3598e05000a2aa443195d103621dbcaf7857109da1fee27f8505213113b600089271ea1001688d87790eee00143b38f66800b1fec00284ec8ff71de43bb8767202900161d581b5000a2354a6b90c2800b1de43bb883f10820e8ca398005012a15c401d876f216913b63bc877709d91ace000911b04060ac42168427079e1ddc34486b320823d047fa903b209e13fc3fd87f327ea534c27447fb836a13fc04b46b38002080c15886b30d4e43c47b3901521a213fca6b81b50ff62102359c0012236080c158842d084e0f3c3bb86b311be0eac79d90090c96400c27f863f0d121de42f187750bd215c42ca84e9111e224c9c488e32a42404c3a1855d0a823ffc33294b091bf1a2415880010bc617a4a8f883f10820e8ca39889311be15c42ca8f9d2186400c7a89461036a3f6c00285050ff242627cec00109d2249c27f90092ba25184a838e798abe3f8a493c0011eb63cec27b94611e9a1fe479b44cf8cc2133a101c42d084e0f3c00084310bc617a416481ab04061a2434f86a3065e167473c9091209e41dc80a910b0756249a73cd11b084e10b41e78f9d1cf239fe2188427065e417481d8a7d219539e62188427065e1ddc7e18ff520920ebc2bd8df51cfe1be473c4fc3a8620eb442088932b3e40446fa83111ff13e762188427065e10b41e7905520663fec840908d1c5f0ecc2bd8f9c91030eb44404ab5a17213e47b448818eea1ddc7338e8b0f723a32101c241085a109c1e78001059219e40d5877b0ef2381432e84bd085a109c1e7820310c62204554cf6721a213e485a488194f20eb41d98ffa90c73d0481d84f9206d21461d68a788e77107c21387750eee38ba139d0331ff6420446c90908407178c2f484bd0b3a10b421383cf0eee29b45548ab50eaa424482783ab202906c60d88f57217e13e485041b183623d3427e9098836313d42818f5083571de43bb8fe080031de42138777085a0a7415782b3000209cc10183cf036240d40d5842d084e0f3c2f187770bd2165432541abaa76218c7029507280a157c0d5908120761cec80141abaa76218c2af940510a21a9caf7842d084e0f3c3bb864b0ae216d40d5903120aa3f34a308ff8835757bc3ba877703564d1c46d86b90f9622020d5c41f085a0e747f58fc31fea3f2482581ab29e53fae819908d28d6521a7e1c07311aa3fe4a43901090c710b421383cf10c613dc7ff903720fa0eac82c903708621de4213877711e60cbc49390ac90c757bc2168427079e420482e903b20064264a6b8665268e236c43186b89cfb15843a148638ef21c7438990d3287a432a0d8c20304e6000415982af053a107c21387750eee06c4af795db10c6420482e903b20064264a6b8665268e236c35c871d21a638be25287d090c713dc43148fd9fda349488744dbabde136c7fa903b1f92412c1d7857b06f238ba26dc3ad09b6404c7e190030cc60de439588fd2951136ea6b883f117a136c2bd873ba19e34947ed44db875a1dd4a308e7d1c5e1d6439d8fea83630a74159820304e60004157804d0bc617a403d81b10b2e13cc31f842d084e0f3c20f85e3094a087429784db10c6140481e90612106437c8028fb109260eb4ad34f9d862237ba431cfff206e41f482c94d70756218a0d8c52d097a029c0d885be9f071beca1c8e8f9d1e08a41118c5c9d1f339c1178bfa83630abc21382b3014e10c414e832f085a080c1e78273056e1dec3bc8241212a197412c825d083e109c2528e8f20aa3fe40d895a084070acc14e8427085a080ca8283d11f3a075c2c58f829f3b0004101950504e60acc157829d2bb63e74280852d14993e76216842707a240f4830908321be0eb474487130a5a4372526c431084e0cbc21683d1216a40dc83e9059215a0eb43898a4c9d1f1dd43bb87cd1102376e6ed8e2706763b0253ec3ad124f0c446fa4203855e0a7402682b3000209cc493820300ee107c213842d1b12075c2c68e8f07a212949d18f9d09ee420482e903b21a229f47ed4f9d883e109c252842d07a2) (q (ReplayFast.packedGroup 6 0x43c434d83ad296a1cac4218e8b1b5e1b7431e42b1836200dc1ab8e052082000486195d10c6a0ac21abc72d006e06c4820806500020b2410180050eee1a2431f82b10d5a1a9c86190e906ae192c1d2951f108251cc1bc8f87006a024e86180010126023cae884fd037e541c73c90d686f343a4861800102063ed412d94cb2ba10d5e2b8858d21ae072c27e92f304b600d47da81031f0d0ac601b81b1208200041648203084e10b41e890f1075a1acc87287750eee3a247468e8b0dc21ed46d790f306ae1f320d8c72d04060014000841f0bc6109c21685e904820ac433c823703621a8434f83d106f21f642c9873b094e1c5c3fc8bb31ce20f8474847f98ef2107c3ba842d0b6a074c7bb47d98e761dd43bb8e711db23b6c76a8ed10f6a1d548894717ad063a421bcc42d084e0f441208679046e1c5ca8383791cfe43421bcc42d084e0f4420f84fd0e76129c3ec87f909ba15741ce8851110240c47e483792095214683b8fed221e0de624a83791c7d1fe686f888120791f6602d8431083e10b487084dd0aba54349e8839d060a28fa38bc42d084e0f4420f886315521cec2538881156a434a0d8c2410cf208dc3968203000a00043bd8779084e10b4702865d0e2e40ec3ec81b10ff20f4442890d08ff31de43bb874a8fb31de43bb87f90eca1d9c2c681890fb242fa3fcd03b084e10b41e890d1075a29b238bc71709f22aca3ecc1cb12b91c5e3bc8777206e1a7438b90b50eca1d9c2b8858d074a06c4a54948f02cd1c5e38b90368e5b00dc1018005000209047ad82b10cf21f64702872c8fb33d047a28431084e10b4350869f07a23d9c1978a7d1ec51cb611b8f511e821dec3bc87770cba1cb47b3863503621d2e2c687648c6b1a7403987790eee1d9431a87668e5b3d0438bc427085a1d3c1d683d114f108de3bd8779097a432201bc203000a000435a82c9276600dc7a08f4d24a63d4411b806b0a5e3cca31bc5351ec508de00092531ea21a443bc8777046e236c9a394312a3e3d9c1d28fae846f00049298f51010a199434882371eae162c35c88df2a9a3d8a01bd3b300021ad4164803700ce354c27f868f0e2e0e5e27f80672a5d00de9d980010d6a0b241018005006e40dc84c8691072e52d49a388db0a5a42b426786368e2f523431bc6b321510e5e84c9505216900de0028203072e18dc28286650e2e51cc47184a3006d1c5e0028203072e18dc01b8065038a13b201bc7790eee40ec01b904e8c6f14143328427085a1d3c34683d10d7a237446d9389268e52d481d904b010a22dc022903d1f92162c08e81d3033d0e5e28286650ef21dd434186370d1a1af446e88db11c64e249a39473296252d42a0874b072e3f240df80968c6f1a0c28286650ef617b43bc84330bc6176c3ba82410e2e12f432e87310d121af446e88e3271251cca5886370a820e5c3a547178a0a19943bc87752076128c46e9389296215043a14637a09e3fb403281bf09d9136e3bd85ed0866178c2ed90b5213212f439842f3839606fc7ef42f18fb25482101c203276641f2101d0330002080c84082f10592421c33280011e9213e434e80652a521dd43bb86b321161c5c3e5909285e300047a48203210213e481982b120aa0bc434f82f285e3415481982f105e7565484642f18ef61ddc386830b0855080e3bd8779048212f410190870cf24322101d033000a00047a4820321221a6c25e86b50a0a0b2417886a9211a0bccaa7870f0d66422a179c8db268e34a42978fa285e3199434d80011e9212cc032823f0ef61de43bb82410cba19fc341825d2116423c179872b11ba236c46993470d9e09dc846827386161c32101c7790eee00de2c886ad0ec900160008779084e1ddc21683cf04060ac40028f492066421c7fd80650d2209cc84884db006e41f417888e30c6e51cc84084ed0d5a06dc3b7858921050bc63bc87772a9e1acc47982f1211518de348806511b6238c9a393f528e652a4274816d09d900de0008f490562421c26d80650ef617b421985e30bb6090425d86850e624204a978e050d4e423402d80011e920ac484384db0ef21dd431b908f006e0954a0846378d22198c35d870f2a1a422a01bca3f0bc6090425d85db0ef617b421986850e62420420f8775085a254c7e8803712de420c2ae872c89b7141427f907d21021ab47024273800200147a4903300ca3fec10182b1210e107c216947910824d1ca3988db04e6136c2838505210641f43fc8a3f2a2a541a26dcd3b211e254c7e880372b650bce3bc87750a0a34eca08908e84e7080c1588005210e40cc7fd9479268e236c34880011e920bcc845827309fe420429684cf211909ce33090331ff651e49a388db0e9e1a4413986bb0a5a0bc6387908c800b080c15880050c6e136c820900900ca52d40da884128e60bc4852803b011d0bc61589041296a2104a3981b505e228fc1b68bb085e30ac4820806505e2235c7c344db840600142168427079e136c35988fd1fea41141d7870f1d1123f6359868d0c6e0194a5a8841268e51cc46d84cf201a06d45d8836d11fa13b485448fd8d6628fc1788f8b11af00d4047474da76640da26dc005040618dc2168427079e1a3435984db208a3fd4824866111fa1af446d93f511ae1d3247ec4ff0e9b14b481d44db8d661a340329431268e236c26d9011201a523427f852d2005) (ReplayFast.packedGroup 6 0xee01d908721da435c0fd80c32905025e01d8097211e420c0719482812f07eca3d809683f70694a2682f283db06c401a800b000a0a6c14c829f0482426483e90a520b21ac4022867f21521c6435f88e328e6025c6de81cb1ffe4eb485041b1806a002c002829b05320a7c3bd8779048212ec3429421008a432c84090c320ba1c4c04890bf0d7e072ca16409391c651cc50140458ef61de425e950e806b002c0028299053e00043bd877904823d6c7a28f51097a1ac432e867f1ebe1c6435f88db11d607b47a28f5b1ebe1c6434586cf0a5e560c799400b800a0a6414f8001006a3d6c7a2868f0126002c7ab804511b64fd40d88f4d1c0a1abc7b3857327ed06c6000803500163d5c04985db0bd2130c0d886831eca06fe2b281fa8363000401a8005053e3d6c33281b1012612d43bd87790eee09040df8f5f155a3b5c55594210cba3d8c14286af0d9e39bc35b8f66837f1dec3ba86ea8363000401a8005053e3d6c14c8f450ef61dd438c92251ebd0116a2d86bf0cbe1af2005c093000a0a7c00080351eb61a3c14c8f450eee02447a686650016224c471934f2a421aec7af8f650e3a17947b4400b800a0a6c14c841f084e129412087790ef60114000800505320a6c01a829f1eb6024c2cf809103623cec0df8f67001619747a28f4909262a5a005cf4d2b6e2384433868f1e8a3d2420f84270eea1ddc14286ab1ec61294249951d27ee002c9bd85790bfa3a4c3cc87551cd20fa41f281bb1f6d06c60498005053e000401a8f5b00e25472022c005053e000401a8f5b01223d34049868f05323d1431f867f0d06097c12e8f652ba623749c480451e6e128c347807100163cec2a081d328990246002829b0532107c21680908127001414f8001006a3d6c14d8299083e10b427b84fb1e9a3d5c048c0932a0d00d6270800505360a6414f8001083e10b4048803509fa5744a8390d7012715742af839d040500d6002829f0122019c27081b1055a22543fe8093006a503c7c342ad8362381434494c28363001414f809100ce1384852803b0362024e002829f0536024c84341b180ce1fcc9fa81b121e21a6427341b180ce05cc2b884e48123001414c877b0ef21a3c27f809109761a14a1083970ef61dd4a4681b127961bac87b41b18ef61dd4375906a812313fc3478067000a0a6c14c809120aa41f4156954f0e3a06c2156c03b1026238a048c0671aa602420dfc58d02e5024615690b3012206940e581bf036a42847eb8fff0ac220da048c4ff0d1e019c273809111290bc63bc87770d5e0f343b742ad89fe1a3c03382f082e71de43bb817283631cec84941738d5e1d92002c001000a0ab40b981b120623d049d990370a0a133481d952711ba4e240d8817300023d049d990370a0a00141569031099a40ec40b903d06ae412c0228fc900ae0e442a081df071e057c08e8ff500ce238ca3981af09d913362828633207a0d5c8258379209e34ec46e93890722150426643798ef21ddc1bc4633897a14143bd85ed0866178c2ed82410c66413c398867f0d064114825871901c622da319c5050cca00ec3bc87750d1a2a9ca0988dd1f924e241c7839129061504836904a899b178c21388b7008a40f47e48057071e077c0af811d2b31128e0008e051aa63d320d8c00102e61a440d88005055a3d1425188db268e544c7998637074a4fd446e83571eca198c3198f570dba3d4426685010b2113367b283a50e2e3d9c39584bd1eae4e2411f877b0ef2176c3ba85e904821cb4702865d1e9a159433f84b30a863d7c4698f010db61332396cf450862109c354832f1ec60c4470347178ef21ddc81a46dd8eee01cc27d949d284a534c7b3463382e600040d880050d220ab47a284a311b64d1ca898f330c6e4fd446e93890c663d9ca3c8f3b0dba3d4403995bb1ea201f41ab8f65074a4eec79b859109ee011236ec58b0a6a3d1421884270eee0cbc7b183111c561d5470c463784ea52a418886371ea118ce31983a5078a518c79d46338ef21ddc31988f31ea257147b146bd8ef61dd438c86eb1ebd128e0d88001094616469d98f4c8947000400282ad03623d140b986910cca56dc35c8f510e2607b21bcc6ad0b121d920d8c17303620de427f806528050e46332850529610de69d9800506ae06c49a388db02e61a4415695cf219a573c82c90990a5a550485641b180ca05cc00282ad0362141427f93b320b24264a43852d2159080e51f805b80b610c420f8202836300143bc8775036205cc9d9839111c651cc2518065000a0ab40b993b306f2236ca439513215a3ea429a95712131128e01d95848723573c25143798d22019482c866506ae41cc35e866511ba238c9c494732962011427685411f9a069402b838f02be04740d78ff886af1de43ba81b1872250420b9c173000a0ad40008f5b20820ab483280650362430c296852f21d23ed434b94871082300ca39951a83635654aa581b121d105ce00282b500023d6c8208065055a41949d990a52ba200ec28190d70a5a43a41889487107a210440594730a5e3ed493e81a502e64024042858b29ce06e47f142b18e2228f2101d40f2a1a0c120d8c5331f6900dea8295d0800b06c43968037040600143bd87790eee09041ab8e05214a12cc15884bd0cba197c33f868304b2439487683790b221d921bcd041047e109c3ba842d07a2))) (q (ReplayFast.packedGroup 6 0x43401d400b884e002c03a85e300ee088403c8005000210c420f810d0222004c00784f7002200d46f58b38806b109c218832d206e3ea447f9058802300047ff805b1671003e002800b00ea01e403b810d022200943bd85ed0ef2178c120800f00224022007c5e30ef617b43bc8241001e0044820400f8026109c218832d0ef61de42f1842d0bd209040078fb51f4219e432e86a10d3e0f642ce8fbd1c5e3eea007c77b0ef2090410a800f061e0c64832906f0cf21b5a007c42708620cb400084270bc608842ed841f041e2fc401a8f87001e07fc1c78fe2806b178c3bd85ed0ef209040084013884e10c419685e3044200047d6903b200623fc82e40118cf2197434f8536801f40248208427085a04e4843400b809a00140008431083e02a400584bb0c8a1934135826d123204340888305001e362436390d7218613d4852400f8152109c326811126d20424086841f0eee10b4a3894f903c200442f2946d001e004c27b908120ba3dfc1df8fda8027178c213933d09763ea482c907d1ffe085424989ae801f178c213933d21e63f8c84390091f0e3ed48328495042a07fc5fa400b886217b4005810d021202da005c001009a02a40d280050ef610c42f68779083e178c21385db085a17a41208031022a00dc088810d021200ec1b68dbb024607540bd907520861c24182865d27b629246c4800b217e435c83085cf21423ec481e869f24f60104055823f12f1002e005903b1efe3eb484c8fdb047e01ac25985450025002e27a8f7b1f5240dc82c8fd7007a02ac11f830f12f1001601a800f0222001401a800f00160004026807b015212f421885ed084e10b42f48241021a14b40848333016e305c018803b1b760d9c09183d703aa4ecc526403b800210c420f826704da19fc1824037a8e253e4091400b801600da01ac0350016001401bd3b3214900d60028507006a4ecc00090a1006e42cc045903729c62a341d2852d0ae2162485690b50d1600ec395958881171a4429690ad0076236c9a38d290a5e3ea201dc6b9099e1c4c85486b320b100de25e84e100021dec2f684330bc6109c2ed842d04821a0c1ab80450e62136c1e8907d295a40da01ac005097a1384000877b0bda10cc20f85e3084e176c3bb842d0482197c33080450e621d349d995cf09b642a41ab85e50d660f4483e90b9094e41641d684951a95003e2c88005897a1dec3bc8241001e197427882410ef21dec25e800f0cba1aa43448045000a14042828665006a3d047b1852f1e660c6403580371e8a1c4c4729512806f237c3598f5f0d9e23ba01ac2410ef21dec25e865d0d5201140008431085a17a4026826b05ba00d4a3894f9024600c4b0d80e8806b437408481111f624184609903c802353e40f0839c801f001428085050d0619fc33284b30a5e003c02f8085010e01ec79d8f411eae3d7c7b28f330d2214b47b186cf063200441bc8f66802308fc39583b30c7a210c13d400f8c7e14bc341867f0cca12cc261841f0bb617a4279852d001e013402b805304ca3d5c7af8f651e663d8c79b856d04223cbc9d685890d161b3c2a4851701563cec7b38c6f1c8a2adc034872b025618f2007c63f09e614b429786830cfe19942f184270482003c7ab8f5f1eca3d8c9d685890e1e1a2c79d82211ece1cac79980690d9e12f421884270022043c9d48f450626085466340119e6612cc21885ed1e5e02dc0208517015600c456081152c5d003e25e8001086217b420f8241021a02a408880b7060a00c41b38266800b002c218841f084e00147ad800f0cfe43942968109021a04448748fb51f0e41949d4830505ce1c441898d92801f000400580051eb601ec02684bd048201141369041047e0db405481a5096610c42f6842d0bd204240868fb51f0e02dc03580311b7604540918fe3002651c42a290d68017090433c8236800b140c25984c30002435c002835721da19b4005800f20120de487894e320820ecc21885e3084e14b429790e9066e3ed411083190381003e1bc8427085a0e941ec8a8d0a5e14b42b890e90482011433f90e50d9e0de487886931f6a000460b830b20120d5c876872b001e15bc45c400f9f6a000460b830b2012018c216800f0022037c40683a302ee06940d48fe3071e4c2a005c37921e20d5c876872b0cda12cc0008085275a162c9c3954d0d1214bc82090e91f6a08fc032831900160e9413d883b107a234c40586cf21ca0c5ca9f8f86801707642f18427267a0672002c08b000210c4213842d210e001401b8085275a162c878954d0d6254d429790e920820cdc7da83ad063234ca002d0870002109c2169009000a41041e783ab00023542002d4e314862a32000c431084e10b40008005053e0a6414d803500161ac45468e050122024c7ad85030076435a049ca8d0d6210c4213842d0a0a140401d8f5681232a343588431084e10b47a690a50a0e428401dd3a9275a1624134400b806a002c002829f00023d4486185070a0a42fc0489098806b002c002829b053e00d401d90812186024c005803b000a0a6482e829f21861dec3ba8719244a431a01dc241000a011433f803505360a6414f803b20ca415483580930e1e14b4837403b800a0a7c14d80350482011433f8683036207b4358825f04ba00ec43f409381261afa01dc5db0bd24eb42b2803b012e1c64389852d21ed) (q (ReplayFast.packedGroup 6 0x343268645007a1b1c062403d803a009413d80a9034a04340848111001a030427d80410c8a12ec13495cd29ee4a5c8d391752416474403680ab0aea085408b81ff0c7200f40ba923f103209ac40095388183010413d8645097a009400e84bb018202a408681110212036c8b8929323464af4ae694f7240e47340ff8639247609b4b2d898c818312ec02084bd01824b7413d8137257a0ae415982a7252648ec9338691021204348d181cf22e104de020827b01b712f425d811109264a4a060c04104f6193432284bd0976540c134929309264af2020c041022209ea020c00d09ea14043268645097a010424986c3253d0106020800d0a0213d425e928504d24a7a020c27b021a0424006850109ea12f40ad826922f646cc02080ab026e0acc153924924ee0b8c978806b061e20b441888091006036c11280c0826f12f48bd80ab008219142588025003a02a4ae694f72426475409b8069022e07fc31c881124921f5c136965b124909a613d82bf0745056e28084f50c9a191425e86c32591037633595c2818b12ec06284f509f64b02062c4bd09764b2428092bc801b09a4006404d85ca0a5a01fc2e52b950036149815b007e003413d84bb014e043408883d7009a4b9c8da930f22fa01b402082e70a2e02ac062894d157e1ffc11580dc809b00fc13d84bd097613dc8b292e9009a0b9c38c830314550a4e084827a82b709ec08684bb04f6003401f811105260a6432986450dd61bbcafe810908ba0a7417f9193247a108c16884f702b6493492894450556125c51d830f24550a76006827b014e00fc017801d09760acc15b825502b20a7427b804c853b4b348be91d903fe06ec4954299a45e0adc1eb42938ca61914377827b02221bac22e824905fe108c32986450dd61bbcafe800d02b651141ab415b8db209ec088808d0ca6191437586ef2bfa003405387750cb600bc00e878d1f72037e4988b4a807f003413d86530c8a12f4017801d09764b6c01f9275054e0a8c14e82ab258e4a7492392fd008e037c4188803014e04240868293236245e438e871901560b8c98192ff018207f40ff86eb23a61e2c14c815a81bf12f406f4293821a45e424982e3069255920e7c1cf03e5037eab2810d22f100fe25e803f04d24bf201fc4bd04f600fc25e80df248e09ec084810d236245e4a8981cfa692559206fc4bd001a09ec15b82af25fa4a743488109021a46c46349178801b193432286c9001a09ec25d80df039e013497341cf84f6007401284bb01be0424086800d0002191432684bd09a221c414980a904d609b448c84f724f245f434e91b5015625a49e481ff242e073c8ec40df803a003400080250c8a193425d84bd09a221c4149827b015209ac136891925fa49d43488969021a04248bc91b103fe02ac8e993c9039e037a149c27b097a12ec1d183d7007f044494e400d8c9a191425e803f001a1b2497e400d897a00fc92384bb25b6011c00e802504f602a40d2864d021a04440849179253a46c41719565015620b441893471006544c060927503fe52f414991d3074a0c2c0e7800d242100fe13d84bb007e0e8c1ebc111254a13dc94a403f8c9a1914364801d004a09ec05481a50c9a12f425d810d02120f5c27b9165247a469401f80ab05c655944168831268e200ca8980c124d24c8ca5e8293039e0e94185800d24110f5e326802509764b9c926917d236a011c05582e325e2572c418927910062154a5e829301825a8c185876913310f36171917e877f0b943888a2a87471934a994357920202421a1c6992b3d0a461488a910f7e2c0a148c7c7052109ee25d84bd04f609a418bd4d109fa141c28192dc85f318842f842f389ea13ec89f42ad8ca619343228657053e2b9457887b515ed0a7e14f87bb0f6e2c0214fcb030f822c5214cc4bb09824ed2148c7bb154909ee322864d04f612ec25e94e10d86454a13dc6450c9a12f414884f504f50a4625d84bd0c9a191489d913d09f61b0c89f42858a02453213dc5010d86453213ac487267909a632686450d85099e3f6871e84cb0d5498d425f86b20954181423f889a12aa11dd2ab0af647e2101c6d10da60cca0fdc63f1a7d07b61d6831104e90456337804711f61cfa026c68f009a07b40868111021245cc94a91a503f649a408a92bf0926080c968826704d64ba431f82e71fb24c6c693411580f2469427095cd166a4824ab092eb0b32085408a420385ba013403c80a9234a02ac94a83db0926080c9049561042a328c22793d52b223cc2101c493009a01e405481a529be473c991803d01822014400886710a60fac1f4834306da0e94185829083f702ac026830f2a264f2441e821510aa482451795cd25d24afcb2c84930ab107b60f6810d22e507b61579295053a49a4347810918d246920e1c6670d7507061b6874483631d04ab1417788921b842fc8786827311444d8412b83860f9a08ac57b1949038e1138c9281bf484410a91b081874e1431840978fb63682049c4ad094a114c3e5409185f208ea045c6d121f21baa02dc04709a500ee03282b0806f520c9bc93ec806b1de43bb86af07861d9a009c0572bd9002e0089104800b35946af86f91a690006213800112020e02000c00500021b2a002c013001600149d995d08027002c00293b30ff63d4427b8f4c80231dd4007c7770f95002e005804d0222) (ReplayFast.packedGroup 6 0x9400e802b274a555ca9644bba33a4e3c95b449588f60d344854433889e4dca20ec0d105fd0efe3e493dc870b1edcb1d400b8016157457582db91da24c201ec3ed2bd1002e2ae8aeb0ca61934322802508a200f4005860d0dde1e548b3967712a60e4c9bb965d021e043498d8559274a11f41608999045624ca005c43315d6107401e845100161f2cab583bf095a0fe42a4400b8016557c25e80912b5204147fe400b88fe156401e81f50aba002c04886530c9a00bc012801d0056057c98d932f070a52f427682da877f191432b87430ca61bb4048801d04de136c99392bb24ae0efc9924433812212f4085810f0a8500f6575803d083a182c01e84bb098210cc24a8564886707d4005860b26ba00f4473810f15d6130c308855d0b3e18c431b88c5266a08aca2784330f963d5231bc94d126e171c4b0403d8c16114432986450dde1e54b3b856100790ef61de84348c670fecb4945ed88ea510a2f2c091003a508a2aec55d13ee0ffca5780a706ba1934322801d0f9611fc997826f0d860b2a2aec9f707fe029c1ae864d0c8a009422993732b224e9436182c88a9327cc4ef89fb1402278c37086151b15150e7fe88e68a2f2bf43dd8b0e89db03d419844e78bf21396af5817689b72c24531873d15ad134e2289590855b11ec9bf4175a20a0b9483c400b8ca61dd432286f30eee0ab40ba800a839f10c40e741318bfe14e40988fb6801b18c41c0859f001910be1fa93d487af39f41cc4349889a0d221b5d14906d6454213ac0f104e90e1ea0c9662853f106c1e0832c852303c438440db8f924e32048c0db0eee15242cf829f05220e1c1eb842f15d6024428b81f52c7a13949ae861109a617e431888c5266a136ca2785c7045a284a272d63d09a613b428b860b09b613944e843d78522036c2ae90c501210e1e14f84e686d713dc8ac4291853e194c32282910bca0e1c1b586ed08a61e448b383d713ed0dae1c380db0bca59bc312836a870f0a7c1c384e78ca6191437743878bba175406d85e5052211fc3bb836b08a63284aec878f09ce0e1c8b3436b85220dac06d829f0eee150a2f2c0db0eee0a7c1b582910f4a1f242a1c6530c8a1bb430785e485230dac06d829f0a920a443d987c911da150a2f2d35d02ea001a2a1caeb0b3e150c4b5896512fa514c4c7454395d6150c11389d68a872bac2cf80df044e16d44cf89b7285626fa0bac175160228cc3718ac885230dac4768aeb01be52bc14844cd86ba0ffc2ac436b81b611440fa847f053e1ddc2a4865300561894385935d05b6182c21a845108fe00bc32b85c10b6e1794266810f2cb60daa20ec41d0a862c022f2c02f0cae56449b4836a8b9f55c4416804c8a871f0457e429f853e07d406d87770c4a4d74305854901a2170452789f689472c5c2b09676853f036c14f835b0a6651a4048429f853e10be94380da883b1f04584429f81b62baca9580df089e11fc252829987fe0a464b482271331073e000830081b7194c32685310e1a15242cf864515d6087c0e7829105321f4437583812a56136c26984ed01b61b7c0ba93a109ca272a14cc2990121073e329864d0e1a009400e847b06aa073c2ee841d085e023404c89492cba164436c863b1e561e54180829b214d073e32686530e1a0d5437b85490a62087c25e86570982073c3ba84530a864d74ab5965d2b221824a1e81d90b3a16da0e7caeb0946167c14f8591083e113c228935d039e183c31889310b6a344a2c8c7cb2ad5150e3ba935d0c121702251c4a30eea130a134c54304d115e630a861713b5073e46188c526624cd4a279663039e2c522b7c0010862107c1a683008abb1e9414c87d480830d3402045498ca619342a4870d043e00341c0455988a212922a4c00d250e0e022a2c00d218a0e0228bca970f8e2bf2278c0f128d113b62769699128d13b611a92a889cf194c01584ab086a0d6c16d44a38be6128c0fa935c89cb17dc30b822d0c62171c54388c514264cd448c8ca914a9136e541822d136d036e3268645097a12ec97a930d09ee13e498e80db22bd134e4eb822d153913464e58227130d133631084bd098206244bd443383ee10ca261c5f90bee2b22258c4850c52087444583c5095912a61f684a8894717ec2fb897c892b191432b874518661d0a1d1d5fd074510ce3bb902687d700bc00e845b01a20fa6a0f815f04110f9e3e481bc87cb0d74a7243d786ba0fe425643a38dde58f21abc45f04210d261f6958e856f00bc01283c529910ace245969e855f11341fd94af2cda12b4210835b20b50a8e222936119510a76304856685331dd40fa860d26b90a4e1b283ed08f20f3a13dc6152b7109ae9eb863084d315148f2423b869a4df20e7cacd2c7628da0bac17515861b9451541758dbe1b8450d415b84764a7209bd3a5058900f6559800d801a2bac2d2803d15bd036e05386c6807b003401e8aeb0b62257201ec03d001a285c57585ab15ae274441582271319031623e872e818314cc8d1403d807a2a5a036c3fb285d010623d940a807b003406084fb008209ec32686450976044401e86c309264a5a01ec27b02220434084800d018213ec02084bb007a029c0368269054e4a5c8d3917524d602ac34e93c9045208b44ab406d821a0424088864d097a12ec062916d233e4a0c15b82ab2bae48cc93192c30d3a07cc9a495aa807b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c01c83a5036a219488886812172141454685e3084e4f1cacc41b582520a1c86986b102563da484981b50396405c9d690e080fb04a4121828721a60114358807d21260004816812b1ed200e4213842d0cea19dc88890b92bbe20d444488b721c24f049d683d2850f002c09482430256424c000902d0ef610c43bc841f085a0a1c87986a50cba0b0c33a86770ce6531c1529111156a441483c830106ee0b946cb4287800240b40958f692126065e0e2881482530e948498001205a04ac7b48039084e1ddc216905107a20f3ca8290d3295220ec42093b128e6577c094911121c20bc42c682510d82199c879407da1260004816812b1ed200e42138777085a01f41d28287051a41441e78197010a434ca54883b10824ec4a3995df0252444487086c105e24224879428d80fa0004816812b1ed200e43bd87790506021c14690d3105e0b0c87984ff2d750b0e8498001205a04ac20f842d0cea19dca639111156a0ddc6a14287884e10b41e8808307a501f6849812b1ed21dec3bc85e30bd201f4043808321a6405c16191130b3a0ebc2bd8d4d1cda0a1c55a84ff105e19dc87942c38ef21ddc815407d8586444c03e82f58e2e434a03ec2c322264144849877b0eee1a7417a88411982566c185901700fa3efc18c95e722190bd6828869d0586444c8498001205a04ac7b480390ef21ddca3988890252438417a91112bbe20b49a38cc12b36405c03e858d1f7e1dbc18c86a722190bd63ba87770d9a0bd40d5854121720e4487942c3a0a2017c8498001205a04ac7b48039075a50c441d88412762224caef91110a2e021486982c32941145e8498001205a04ac7b4803920a2017ca18884128e6405c0da808e85873da4a608ab505ea4382095d0930862178c213842d0bd2044483c812b00ea01e403d80771f7e0cb482890d3202e0f3c18783ab0a86444c2ce857b1bdd04ae849812b0586151428b8001083e10b41eb839b0a920aac6a445498ef2109c3bb842d07a20f3c350874a87af00043bc841f0eea10b41eb4545800240b43bc877506da0ddc85591108a2f0b0c0958001083e1de43ba842d0a2e0f5e33a83d72155145e0d591132126000420f842d073635241559051075a38ca178c001205a1dd41b6837706ea44449898ff0858743cc09582c32a76434c34781110a2e41e2161d1130002424c0888427085a0bc482882c307a252b2178d0f322261a34095811120f20bc48698517800240b433385172762237435c95b70e3242e452491048a2f00048169565094f04347c942f18862109c21686b1275a0f4c9d493948257107c2138111094e41e4000843121c204ac82882f10a2e15242a290930bd20bc454685e30b2e090c0228001205a107c21682ab0cea531ca6f95931a911526095905105e2044421884270a920aac9d4958a8a9304ac828851705e2438420f84270222129c83c8001086215168798501217214b49d48a49221a441418087111bb5145e849811120f2107c21384a709263a42178c7790bc61ddc2f482f10542164a178d0e121a607b443f82f12a4a444a0f6c00b04861dec3bc84fb09ea43cc85c86a50cee1972095d0e121260444095901703da434c46a86d510764ec42a241ed884e10b413883cf0e2e405c13890e10002424c2f185e92226165c2bb93bf058654da095c2710002424c0889079083e109c253842d03da20fc45e812b2a0a444c1e8869b075a145c1618d508a2f002c3bd8779277e1a8c2b887590e56444433a865d0926299a095d093022241e487081ed107e219c41d93b104e2107c21384a70862434c0958517221a0cbc1888df90a8b000481684fb09ea43cc85c93d114923e4c12791048a8700043bc87771a663f847e5412b84e243848498001205a178c213842d0bd2444c1e88593075a1b9c7f883750255145e35386350d4e13ec27a90f30343068485c41ed83da434c34e807303e6521c7df8533221907b6a8291130d3607b40f9910d0a6a3efa26dc6a70c691346088907889871b2c879443da1724414000902d0862107c7c9830705d210f2260c47f20c512fe214841b073112f61718b48856f0adc50a8c1d044a32e21f5c00b019a533216dcba31d4a3abc2d18ba6824f2cf467c812718e50ade15b8227045a305215bcbef046632ca048c09117de08c459b4091844e08ac58d400b95d60244005822d13a10a66b1b967684eb03c4b51426d914e2272005c00b152d037e168834f066502ee80b857b222502463138091097a12fc0798536804b185400ec26b1a890036311827480170244005844f06b6003423f84a5003a17947938629043a0adc2a2401d801a002c1ad844f08fe129457580bb003a0a62006c02515d600344768578804b002c0488523092a03c401280bb87d6037a006caeb0a2e0b6c4768aeb003a134405d800d11864cc41368d45044e264a006caeb11da130400642db95d60b6c1f5c00b06b6194c32280d107d657f4ad486eb04be56bc0098302803b002c3298645003902ee05d88ed134502ee0058aeb0ca61914109822b017624ec00ec0d12bfa1bac00e426d93b635144d1401d80160d6c322801d2b5e0c0c1ff83fb04d913060058aeb0be617ec2fb8c6712f910be31483be807b11e401e402f87da4ef2015c6151a890096005844f01221934012847b069a0b449b9842f1e850096005864d005e) (ReplayFast.packedGroup 6 0x438427d8045222615cc2714045801200d4828803721a60114886804321c213ec12d8fbf000240b433385b3021641e2022c03721a6010c87087790bc61ddc2f4804520a20a8401b90d30086438427d85e30bd2444c2c99524808b13ec000902d0cce01cc0229113154e5224a4e404589f6136a021c03721a61a3c000902d0cce00243bc8777008600d482880451ed2013c27b90b90222292483c91050e32018c47983a511ca52a2031c001205a41e488282e50862107c1809051084e443419783111b25013e0228f690012010c01a9051000240b4333803721a618d4353910d0b66096c83c81071f7d01160048043006a414401b90d30d1e000481685e3084e1ddc01c84ff0c6a18fc353910d008a059c2b8864b078a5662022c001205a1dec3ba888f11264ec447188cd03860b7438786ed2209010e01b90d300863da427f8001205a199c1cb945a8087444c0048431084e078402280770222010c15383c128e23cc41489464808700dc8699051001200048169079009e010c85c810d1f265704978404380ee0784000902d0cce50148888d3b0fc2237408e93b100863fc2027d051006e434c3478001205a13dc85c9405149204348828f9302120ba438c8fbf061e0d12022d113006e434c0048001205a10c420f85e3084e10b42f490170b3a15ec022905107b223641d984f71a9a42e415c8a4920f20c0488282e51b55011601b90d300120a9c03c8d5d015213dc02790b8806f002c031911300121dec3bc8427085a00dc870804500d243cc35193ab0cee1374a5c9017035a20bc32e8ff1057e41441ec93bf00363da41d993b9035216d44a04069808a0004816866700d23fc402193b111ba018c889852d221a1a343bd8775099e55dc8824069808a00dcae490e08087000481680430ef21dd412884d506da515488840458bc6109c022852f1105011685c8001205a011487985051ed214b4886810d1f2601a43589051022241e43898311097901a603d803721c204347c9806322261a34000902d008e12cc11e93ad0a5e405c7df806900de3fc408b80ab0fc620d497884d080df0024a7b810d02220a9c7c9907918d24142022c001205a42e4023803721c2002435193ab202e01147b4852f27d22d347df910520f2013441a9473035e49f2022c6a3217200dc8708009000240b420f85db085a17a403d82bf29f251b47f883a1222215b4212403780c6444c2f18427085a17a42cf8045217200dc80b85970aee2a3482883d9076639b4280850321e6556c7b44037808a42e40319113001200dc87993cd20a21a6c03785031ed214bc088810d1f7e41e46348f9280df002c0319113008a00dc87986a30ef61de4037807d955e1972037d0b90b3e176c2f48675037e444201bc001205a42e4338804700121de43ba868d0a0200dca0993ed22223fc446e8393023a07449c4880700b601442a093af08790116022863f0d4643cc03e8063008a1ac4351806f000240b4879866720a2444c553811511ba236c7b493b1268e025203ec50713d63da2037d11320a2167c2f18427085a17a480b859707b20c8a022c59f00c6444c000902d0bc617a403790f30cce01f455388db268e011480b859728f22a34828404580c6444c03790f3000240b4333807d154e236c9a388dd2762002404a8f690072233408a9051048601149e2867d02e90456000902d222643cc3338aa70072238ca398065023102560048001205a013c18495cd20a20ae483c95132aca3efc0808f9280fb018c889806f21e61a342cf80090bc617a42838f6900f614b4524852f09e644348828fbf0b2e133c18488db20a24d1c18c806b04ed01be005877b0ef219dca5340638bc6109ca82959900c643cc1bc90e10d5a01bc3bd877900f620bc7b486770a0642e2037c06321e60de487086ad00de3da428181a080df002403190f306f243843568001205a107c2ed842d0bd20afca5d946d29ee42e42b291111fe20e84134827880c7541480b800906f243840318f69166a4144348806f00fa140485c852d149214bc88691051f7e1b3c387831911dd01f6a82887e80c7541480b800906f24384000902d0072018c0db8507012a1fcc9a380350e2e41441d290ea8013424c0958f6900fa0024879811505ea00040cb902c822b444c00490f300fa04ac7b49093000240b408a81b521a6072c1218129008a538c9ca90e10cf60b2c1928507220a44343878ed48397424c0009051058e52b20dac667007213fc40a945b1ce20f7cad241298486045400490f300fa04ac7b490930d6201149d68681202e42e41d785051ce1045600490f300fa424c000902d02563da420f842d22220e6c1bb8e431c66352427f8507075e0b1c86990e10fce405a004d093000240b40958f69083e10b409490e1039606d4889800922220e6c1bb872b1c86297c5d8811509fa414485c90d30cee0112004c00b036a444c0958f69212604a487081cb000240b401c877b0ef219d4143865d046e1a94869800920a10a1e0da911302563da4849812921c2072c03e8001205a090c82883ad176229ac1ba85031fe257d485c41b580fa06aa094c07d025206ac88941298016424c2a2807d025600043bd8779083e10b41eb839b1c8638cc52f83ad075e414480b86a5275a19748698677156901f60958f6900fa43cc0948243050e434c0228001205a)) (q (ReplayFast.packedGroup 6 0x6448f9402d8766065c92c4023a51e065c900400f801e27d200dc9cd12b2088c4c4400f801e5b2c04c400f93ea003c23c8a77001e11ec52882f50046187416e801b0ee2003c2318a5f145a0d8c0f892b304f2209442f895902d20f7c1da830f042d008e007847f1615006e16e877d0036003c23c847f08fa193c32386590ece1d1495c824324ba008c01683b3075a47fc94683ff03310c263da8d4485eb0bd400742dd801e0b7417ac47d139909e6053827885bb003c20b82f515ce089c3238659160a2624306882b0e920b743ca42f592b208ac57342f18dee12ec189831123310b7e16793fc840b2084a75401b8e6e006c007847d082e0b743ca860d04090b7632a86470ddd006e0078a2d08fe11e423d847d15f22c1422489cd14ee07c452f8b0b14a20d8c3da861d0bd9003e00d8775083e003c25542018f6e2c2a04cc3f921f900a616e8a31144e1b7c50c401b840208f400d8029004609141238453086a035404c4201945a080416ecb050dc22be2148c99512ce089c573428d960a0a3452f4201811a4d9c100829104f227d2161c0f106590a4622882c28403193c323829104020afc36442c395ce25641188988840327d40469367089a1144148849f091a006c01680a707e650cc1008971127a088c47689a48403191c32a8241145a08044ac8989025a1bcc8e042018caa191c00d802904020dec16182e30de603548b042c3a94a471a100c6470cb21d140469367086e195410086ed2561080632386590e8a090c12282df05c60b0c080832d05e20dc416e892912be250449c81ef04021dc423688730f110bc68f291df2386462438e95bc85bb04b44c442c38caa191c3769180854348dc94482e322dd0a46b6590fd13e90a3639e8ad2850f472c8f08377238109e61218241068d09de1228247089e53a4a67843484e711f4229936684d35244442897e84b7096c11a823112e9096e4bf822f1511093e32a864708b6092e37594e8847b07d43ba845f26cd08de3e28b04814b029412b82c084231d0499d4079866601e419641ffa9c612520f6c2f32275072e3b885ff10d5070e28d85d10a9907060799558837f0cec9fd41b788f60d449974045808a1eb2005c0e5001506d699e900f0121010e3af875b008506b631087a88357029c0f541a980720194520951e834301840e2808e832f0ebc1d5925e832348041d691ea815b02b4028800a82eb4cf40b9c417041d059e0b381731ab21f046ad41738f8e1f146bf41679af235d43e18d56808b1a9c9c586d10089058e29c86130afd04e602a8f3527721a043ca400b8016478a095c00b027104a60058f6e8233002c7ae411780163dd208ac00b032104460059020820f002c7ca40f780161c0206cc00b0dfd02ee0058f888157002c07b40a980163d3a04ac00b0eb9024600589b080fb002c437407980160362038c00b2d5901be005939c80d3002c9cf40638016586a02dc00b1b0d013e0059436808b002c0b1404380161972018c00b006100de29c80358bfe3eda008c091082a3072004c21f070100160088005008643cc01b90d300121ddc01a804521c213f47b482bf1b050116004803721a6010c8798005008a00048168431083e176c3bb84dd1fe2013c15d907927a23e4c17f821105c607fc6124045956a0afc3654035800a010c879803721a60024000902d0bc617a402280630d4200d40d5805b20a20e941e2869d2952165441d806f2762536ca5c8673156a441412784a680c7011402190f3006e434c00485e30bd2444c34c806900c6164c82886cb00df00dc8698073000a010c8798009000240b415f82bb1ed22ad483c80390cee1374a658ff11f260b8c0379235105901be000902d0ef21dd426a824b03824442034d113008a001402190f3006e434c0048069202e01bc870807105520afc8288f69156a206c2de8ff080e301146b9406fa02e444c213842d09fa07b47b4905107b20afc1d98d4c80d301140028d73008643cc01b90d3001200048168431083e10b415f82bb1ed22ad483c84fd0cee43840ec94f50b7a532c8888ff107423e4c17f837b05c63672022c005008643cc01b90d3001200048168571008a414402d91130ae615ec3aa804f21c2405ca5482bf03b220ec55a93b129ea16f488884d51fe1016e3bc87770d421d92027c043098501162b893cd02e602ea002c04321e6002400294ab20a100160058009006e434c02190f30ef61de4002910d0d3e011415d907900fa000481686770ce642e42e79104808b002c02190f3000a443434f80450ae200dc8698001205a1dec3bc87750eee27a46b18d6528da1974888865f0cee42e402d883b29520e943aa876f2225001601b90d3009e0014215404f808643cc01b90d300120aecaca9078808b010c879803721a60024022804f221a1a5403488951086018c828807304ee521c83c82bb000b0c2c3bb800480c7178c2f4806280d35094274905100e24f3480b404f8016011402190f3006e434c0048001205a1dec3bc85e30eea17a434f804f13d2358ca36865d2222197c33b90b900b6223ca12905100c74f3401a859c80b7011c9c493b100b61cf4128404f8d3e1dec3bb82a920a21a740399425112a210c1398276808b010c879803721a60024000902d1aba0aa415f90511ed2509401c88950ffa5612021c03721a6000481686670086) (q (ReplayFast.packedGroup 6 0x4ad2016c02d020500a600d810313ea003c12182412d960b140538029068d00b600d802d0479003e00d824f001d040e00d832d02060c940078a9282070cb4549801b001e113c125402986fe27041a3946f0452255200dc01b06ee040c00d86550c9e191c32c819911da0d6c1228029000e0de41008af315da1ed4572424586ba114414841038036195432383770dd5006e123825b06ea006c123825b04d20d5c1a983390caa191c12186eb048a00a493f82e10172040c26e91bd2902145c28084e3062a0bb424e884912224d5a170c2470036096c1348393086e105c32386550dd6091419c83510c4a1ebc17086f7151e29fc9ac8a9885c30ce400d824704b609a432386550dd6091401491032202090492a9185072610dc22b83a709d208b4216851709c60b8452d442d84b6191c32a86eb048a091c13484d109b50e9e4e989ab133612f44d284e9122a0b849a143938c8e19543758243048a00a493f91012206150c0fa833926ce083c23185f30c160d5c1a98351094e2a4c28b8501072626a44e089b906fe4d4cb2d89a48727520428b850109c608b49ab82cf099e0e9c539435793ca265411689ee86a300a432386550dd6193c386932106ae14042ae86f915e608b44ec4245848a0904068842c84d31954327864704860914120821301e6087c86289010e1a105c1ba86eb04d200a4068830684d349fc8de932100d61a5c18c946684b7006c12386550c9e191c121826901e6431448084870e1a0e4c1ac825b0dda00a41a8927f237a0c64990426984d2006e19c88ed06aa0d741ad801b13e227744fc89e1132a112416789ed1bca242448893311092599448289fd017e10f44b34247848e1524476835506ba0d6c250801b13e227b44ee89f90a8a26544f084491bca001c4848379266259944fe45498a921f522aec6550c9e191c32c89c7045a2b922a4c7d3093e4314134449f821e4dda1bfd46f12590d1e4d5946f1511091e32a8647048a091c37586ef0eea0d6c1a3835905ea127c0fb837e8a8b27c44f686e313b9150e32386550dde1dd401491048a2f2bb411689d28a0326841168a4489d3119c23489a0899f11a41168499099e2aea271c99b045a288226eca39141e2a6453f82cf08921b94a2f963a89a3195432786470cb208b42688a2489b726cc1168aba89a310ec19c8469045a1264267c879266a58ec57644c3889258ec37295e0897b26ccb1d899a894f1ddc2429366893f07d422d9366893b17e479e420184022c443dd8afe88b317e4af58ca8887b07d42288378874f0e9c484427788ae09da216c45b060d09fe03793a281fb09fc07e442b86d259c2212c6e520e1107622f94ee82e7086c10c85d502e5067e00c8015033d10560fc806320cd0eae31083aa87af2464aa2424f864a093a0b1c5a102c508462da821085e713f417943d387be43ba1d5c18921cd0cae19e83aa80571eec015402f88f200ba0d8c45903610bae30e832a8153108c05441cf883e073a0bbc7c102ed0ba622082ea85c30ba417043b18ee60ec21e7c1f71f710f1622087e48783122480c43b5a9163ce21d7c67310990eae2248f90874b30cca4942638ce6098a1c1c0010705036624280d8815310c405443a38c420116229847f0f9201141df400ba92e002ca3442ef98660bba1a8c96d06a228e21c8c39114590c9622e832507450e461c8824504820ce41398269067207dc1d1839704950e8e1228247005a0bd21cbc41712010e4e4f28967046627ba1c8c44f0672006c12542f186720bc48df830f25010de612282470eee11fc21a42f58eea4a2a16ec489086909de1fe82f484e7116c20e424b8caa191c125419983322a4a12dc32d00362a4a016c01b04b60b7400d827713ca2a3c20b86550c9e191cafe8a0f14fe1bbc371827307261214240870d005a0d5c9574277882e006c32a8647072209dcafe802d06f21bbc24083a284ef09dc12d42ddad360b72099c36302650e461c8839687470e4c139439184b6105c00d86550c9e191c24584850f4e0e44134860d2bfa1bbc3ca8737072609cc4f886c5203d0e4e30687950c8e19641c9439780361f4c12d4393a0463dac201439193ea0f6c139437993e20d044ee425b86f20dd400d825a86f30de44fa437f93ca259c112899486f3193c32382430482029c36182c485bb006c134425b85ba096c4a1427784ee006c3e942778036122c13442738c9e191c1bc401b803609cc327864704ee127424d800f2bfa0a441bcc6c321f909de1398775047a0a441ae8277001d006e4fa827306ea52bc00d437795f22b9c1bb87b30f762a4c585845308fe12ac1ae89f486ef2be43e38ae686eb195432383a286e30f741b1837e86af2a3c51c86f9154109ce0fb877504e50d1e20b824504820d1c0878306868f0d5c24e834704d10d5e24586d9069e0d6424e834713ca0d5c1ba8371132208cc5794375930a08cc5714371911a18544f7435792da0d461198a44868f195432395fd0dd50d163909662865b26241198ae6864b533ca7442f5848e090417a432381e64faa17ac39902a23fda16ec25b125208cc4aa42c386c646ea13cc243048a121c16142378c2a1e7a10bc773059e1be41d84199846e2b9a0cbc4d5239106462c685be813318341ab402d805a281451c8341149500b60168a0f067e289a016c33b067a2a3a011c023005a) (ReplayFast.packedGroup 6 0xbde00d827f05ee0dde2fa85f715710bde00d827f007a06941bc88a305ee12cc25c9677024a1534116837686f309fc01e861b03e212e425a84b7115a21b42bf839306f208b45404393a6ee0bda1bcc3792cee0bda1bcc0b9024a09e4040813909a22b62040c4b3096a020213fc03d0c3607c425984b9096a12dc5778acf157a4ddcb3b81390bfa09e4092854d114622b4436857f0103425c10a80811f4d00f630d81f1096612e425b877104fe4d440a4965b123217cc05c80cd10da10f41c9889912121d3c0b28171007a0bbc1168a230a2e2af2177c4b3096e284428b8a80807b00f41578a6f1f02283213fc77d0ee2186c0f884b9096e0dd477182ef10da0e4c484817106f209fc530437988a2069452c84cf088a29c488f84d30f660d6c6f28dcd0f0d0dd6567827f14b90d46b51807b01ca00b217bc22d15350bbe0f8822d150a09fc52942938bfe127213fc771096612e425b85ff0e7a0d420c5c4b3097212dc2fa83ea8253040ca4c401b8036256a057c07b0906182c10c933d03161784095827f034d01ee075969c80eb184c25c84b5285210f43f584112cf5006e057816b0036258c0b6897309061d4a00dc0af02da05ac574807b003608d40b289ad14d2120cad1401b88a205ac0b2801b2656182c28089ba803705ac4e7816502d6006c0b6955d00ea04a456a401b88a2055402889bb041e11f400d407582ca0084040807f00ea0bbc0af829314e10bbe0d784b3096a44ec2af914a839b2b643db8ada815f2ba4309807b097212d42bf88af116a2074115898b06ea1ecc1bc89cf08fa1d847aa83db06720bbc58b963d1f3e02bc17b85852cee4ddc39b86d9024a02e40e6862d094629642098a1c894759dc58b84a30ac6138c4ff42ef931608ac4e782ef161a1edc58342ef8f660bbc56a437986ea2ba44c5822b096a12e4309857f115e226c11a862d135a0de454d87b7218a2a8a1bcc4b3096e4ddc2578a8086eb01ec574898b045612d425c86130afe1fac46388af113608d41bc84b50972184c2bf87eb123a137c55c89b526ee59dc0638063069603acb4e837489bf4ddc05c96af2cee117c30684b50972184c2bf88af113615c425984b70bee148436c879509be4f0c84f909b07250de625984b706f226ec4ea89ad0c1617e4a0f88e7136a267405c85178dca14821bcc61311da2a6c2fc863086eb2b2c4a78a6e868f182402241a780c653720cbc45108fa065a03dc34706ea01ec4c089c3034e2af41bc8aef0bfe0e9452e8d31093a1b943d987b914460b5c54543798a8204e622f860d0272026402c95f5277219f420e41a780f60dd42a0857106f213a40d3437989660de2271c6190ee612cc84d81af072501ee1ba85410ae212cc271807b06f316e484d407b86ea138c2a08571096a16e485d807b1ea617d425984b9096a06bc0dc837902c501ee03d94ff0b35138e2fa81a78c321dcc25984b909c60e4c45181a68a0311f400d955e89b717d425984b926ee56a44ea81250f6e1534a2b863086eb0d1c25984b709b6270c4b186130bea26d41ba851b0a3202e49bb89d50dbe27221bac4b3097212d444c889d115a229c1ba44dba18a2bd411a88ed15450dd62bf81a7834e15321a5d49926ee59dc0569468868f08a430d834b06ea22bc45284db096608ac57a898115162bbcb3b87c9024a2c5c39b834689b705ac0f884db045613a62fe8abc89a312cc25c84b709a1138e25c84b70ee61864436443d897212d421e44dd8a4e155a26dc7730c320e4a268c5fd04db146c136854c899f2ae4415894a897b12cc25b86032c2658ea257c0b90a350e4e25c84b50725129e7f986c289433e3448d449d896612e4654873d281110f617095be885b05940e04415acee2c1a1f5d5d50a990f3e09e810687630ec442243b38dc659021d3c52d25f10e8e21f86030f8612cc25b86df2c2637921c9c2e1115e15fa1c8d63b0dca0dfe488889f0a410de645788a50a990dde4a28a852c7225da1bac61b03e212e425b85a3039622bc1a543578dbe366a1a8d5b10ba50d2e25c84b502d615fa1a3c5510b8a15520d4c3b303510cb6257832d0f8a1efc792432d895e3b1c3db8ec8864b0c9497684f9260d0c9628284ff25c90b8625b84b910d50a4639288f12cc50a3614683df07c238fa146cb8907ba2eaa13fc12b2aea02da13cc13d025509de7298ef70e7a3c62134c34b1121099e21d955284b7185430b8d0a849f0604b5181e301ca03ac034424b8db21eccb1e4247805a05640af80cb27dd090e22d820e848312241a7890a847b099c488400f801e09fa0dac00f0829011600780448333003c1d1400b801e002a056c00f0159010e0078042832f003c0da412b801e0faa094c00f025504660078128822f003c08c4115801e045a088c00f0229041e00781108207003c08340f7801e03da06cc00f079d02ee00780d88157003c05d4095801e02aa048c00f012901c6007809080df003c0384069801e01ba031c00f00d1016e00780628063003c02d402d801e00c2014c2090416105c00dc5d50439003e0818029005a003c00d8279047a0e42016c02d0206003c3ea8647005a19644fa810315ce091c13b8745014e069400781990036090c120923124c244d495d803900ca023c14687f502964ec40cb4247801e256411a8a92848b11d49a0423d95260cec52842018faa)))) (q (q (ReplayFast.packedGroup 6 0xbde259877d14c21cf437a90ae85335a2ca83829884332b6c532821914690a66b2d968b03e217e414c82e1133a269c10cc45b2c960862170c48b2d3e0a4a14cd68b143a26ec22d83072932082416981470205086625984b90e7a32a4a0385528163006c058821885272b742d08ad484332b7410c85a10f6e0a4c14c822d05c101d69d0820d2d16267420c8417019a031c03a42e18f6e0b8455c89b505df0e5c10642e180520e8c514941f15a10a665428a81274200a4508429390562b5210cc5a712b5065e25984b9096e146444f8911081e1e1a058c0b10f6e18542fc8771097212dc0cb882b041a4e84b458569082e10dc05c87372d3e1e14484886d03e20bda0cbc0b100362b541c8859f04fe08643db86150bf21dc425c84b710da065a13fc14906ce596c09581870136079210cc1f1139d065e484814599522982058c01b12b602c408cc5ad15a902c611589cf0c46065c13f40818c4614ec30581f504364cf40ba806f084e02c2014c6e50979006e00d898b05322ba40408add06fe05140148119126a062e22d95f882330514014894b0f6e5312014c7b7005204642fc84b7097218543b981f110da05564618630823317e43db8155041202e4068811905ed055622884570432269c14989ba8053060cb4f96a10052108420b8392828b1edc30a87970ee604940c5815500b205141e7829305c207c41778149027a0e144d342ef927e24bc0b18623012a086c99e819300de108c095965e828b182c0a2814b05dd055609283eb079e182c695814502aa0bbe4a2822d125e188c04a821b05de05d21f5c77d09660b843e790b6879f2a144a8822d028e04f44dd8385812a5a820c5c1250bf218543b984b9096e046410981f110da0b8448484cf070a0f3c0c58d2b07d50f3eafa8059079e15a41f5d41f12690f3e9dc9507143a19f41ad80d106050dfe56e827f045604662fc84b3096e0dfcad480b901a2033408c437f8bf212cc25b83cf017201440688119818e04644da899d0dca0dfc1c243cf91ce182c30a88ed09b626ea13fc2351529020600d8add01022ba44c5827f160e02b44e7822b12b509fe583808105322ba44c5827f152a1efc30a8773096612e425b83cf0bee18c446188c510da226c28c86d9083a57d484d85610b810f3e11a894a84ff59dc4c54081931610540408a9500362b7414c877315d21854092898b0296285c0c5cad5139e07c40c5408195d2262c00d822d01022b8413f89bc81030e444ea9639137602044da439183065a7cb508421082e0e440148393a65603342eb812301290e460a3813d01290de6311835086eb14ec305874120f6055c3a893550ad90b8625c84b70bfe575425984b90bfe153214ccae913160a641708b0706ea2c321bbc22d139d0dd61ba834b139d0dd63068199018b08b454a40ad8c46031423e93772cee02b410e43518c1a03cc10d81752d5e0bbe063806e85c3006c56e403d8c1a00f214ccb0d15d217e43b8829903e2185c17088c50c621f0457d4299a18a273a10cc60b0bf2507c10580b905ed07363ea87ac830b58ec19d910882c714fc0c6814329d902062fb84b3096e0204288851a810312cc25c889d114e0a6201ec6250089006e4c5801b007a20acb1c93a1041a5a2c20c8417019a031c03a808102c62b1c2fb8aee82c717e43018abc810302e425984b9096e02045778abd1386288c3b881f10c361b9443688990a41020605c84b9096e184c04081f1160e1dc4116886d11320bba07dc17b030a04aa040c39113a901d607d80950206086201ec01b007a02049bb96772d5e031c09e8163039a0dd44dd834b012a0d440818adb2aba29c43b98a850eaa1efc03a4375acee4ddc09280b904fe13444da427facee4ddc06396af079d0736b3b813d024a5abc25984b9096a2b3c4e1854d06960d444518af514ea22b430c87550af9058e1bb84e9159d020604085f30b861724771935106ea2bba040c4b3097212d40408125028e04f40b189d515de2b6404a83510a9a51a453d88a3162622b43aa942882c7020409e8147024a12cc25c84b70ee207342a688a3115222ac456889f0fe2058c05c80d104fe26d428b899c84ff034406380b9012a040caae839105de0de455e4163829204f40a3812502c6270c52e835102e60a4c39e8a7503a21ecc1b887611515058e09e8147096a058c0b289cf02e702540b941cd959e26ec04a835128d229c40e68adb0eaa01d2040c4b9096a09fc5678ad913762ae430980812b5208240148a8508b605943e28a1d0afe22ccb1d4081819a031c040839084ff09fc5778abd13860e4c06680c706f202045454393896612e4b2d820914ba116c39e8a230a96501c64f4379896612dc05c80cd018e03440818a2301fe1b9452385211b8a5a1213fc27f072627541f580cd018e0de21f5c39704110e4e30984b9096a0e44b2d820908b60e4c457857f02ca00a44d689a70f8a0a4a1c9c4b30972229499a854b0e7a295c5298a0b0f8a58ea1c8c0b9019a031c06882f706f3040c0e042f7896612dc4d6899d136a1f141c8427fab52033406389cf0103040c280403d803600f417b8b0704fe0ddc25984b926ee59dc09c812504f2153404088a285ef0bdc00d827f06ee00f40d284b3096e2b6426793772cee04e405c82790102226428d40818c3607c425c84b5096e22b443680810afd) (ReplayFast.packedGroup 6 0x1c147be459b86ba4cba25bcecf096d138e21d843f1b910d363da936e80b3016427140cb809e032a10cc34d043107e60fc932880ab006402a44cb8f86132a1c4c1f52659014e02983888b2f19cc47b41318b4604c22c9c4af204909a6168826887074f54168847b069a419c22783828b1b1f1c776457f88ce11ac7074579973e08c462a44cb8dbe4d5a264c0d10ea1006e26584c9003512dea808bb2881b39a4b1d8da8874717dc2fa8bb886a30cec5b34205859e0812183c6e30af1015e2068235045a015c5a240818dc6223202bc61f081a08d40ca857f00ae2ddc5b885f7218a03cc48081c106a2058c25b8081082e06340c98b8116de2de409583dd06c64e9a02bc57f081a08d40ca861f218a03cc48081c106a2058c0408417084606340c9812b2cbe082403780570096044c19c83cb0b1a18541d1843f0b2622349b786d90dc20c1c5af4593978e2e1c9a98e88874718545e58bb517c60e8c9f0458d973a2fac5c59353179915fe206857b846a08cc59741bf887606fa05ac6230a76020405a80eb020a069a0c2c43f030905d6224833d26b102063058623010203340ba41638c46058c2bd80cd018e0254037821a8af7188c0b1857b02e601bc04a81fe840b111c0f7836304091036206819528fd15be1158cea881b103430f856f175608c4115857d0afe33bc735832d1d9603cc48081c1082e06340c9812b02ea08240ff860b022a3ab41618e408aff2eac11590c519d515be2068bab046208ac2b7857d98ca43147c1457b88ae054c1044579867a1c8a206c797081a1f3c5d58231045631842b7c37919d510365d5861f0f2e08c41158c6119d603cc48081c106a2105c211818d03260cb4095965f041204540d3828d081a100cb1a44279d361eec75041ffa67a108c2138174813309bc02b8053013102c623d834d05a202c4a1f81ff0e1115a623d834d05a2113c2b78301263e10d22b0c61f272a1584a1f456388f212a22b0d395288d157e9d989e70601157608c86c289772fa43dd8be085e30bc425d45559a3a1eec6914553a3560c448ca45518b8250fa2a5c6d11fa90e8633d83a08a932f843e08be68a8b113ca2283008a8707540e8805d0709150671487c11c4d14d66be87c11b01148631087a30b39146e03481ea87070e0c17f45118eea144228bc763005d1446304876c85f31ddc17c429d8a760a72285c673216114062148123009d13a63108fc489c75434afa879489bf4e5426f442b860a12d4375418f831e10aa26fc4db0d460b2226dc2c9183e0b0212cc2590589135e1e08be689a319ec25e44cf8f6e3bba259c63f2b0108ee2f584b283ff14d40ff420388f60b44227823b096a080c37544bda6960c0a25cc2551ec24d7a1ddc5f90bee2f02147d3952cd6583c1479673077512de5c187b7170112d6182867f05fd034e29d80d2896717a439a8434819700b406580b6895f12bc3e387c51e3d12be76087c11d8d128e76487bb1d8108463048210876b135c34083b4835b010c0d6449d98d616ac63f44958bf617d462c443d8bf617dc63b443783f2411a16ec77705a20b720d4c69b0ce206a2146c437051a399a21bc28d17320f8c719440d9c7e3b1c39e8ea886d734acb088568839710340e54325864a0daa213c5d9016d103e2ef943e870b061c20740cb81960e1220ac5f50bee3b82069c45b0bae14fc121932b01a6057a209c5f50bee33d2208c1872c09103e0be802c87d734843e08d1c879f0bfc1818673267d0f2e1e58be50f822faa1e5c7b70f762f8a1e0c73d17910b0e1ef82c2864f0c9c407841d0c8619021d1d3d700550e5e78587bb1e210e26b48838908390e4ea428f0681b3189caf280d8870b034c016437f843e37f21bbceb30f8e3c2a17bc5bb25590866168821885d3190caa4419788d6065a170c45b27bd0acea2e890480db0d3403642198e160f0424a401b8432006a14cc6df0dc23702149c14701a656a2110c1230059006e00d88ba8433006c3f141cda66a1dc49ab93f90b920ba20cbc4671c39021628580850a6d05163e08f0a81b702fcb4240c588fe036a056c47907e6156203ac43f0f860cfc9ac405582560f2a022c4850ec6011200dc01b15d208cc1138a9511da273a00dc01b15d1011631281cc8053188c03782208037262c0148b07008a18543b9807500362b541498055152a02b44e781f10c1a239c05c84b3097212dc2fa886d1132146c5624055852601541c88376808b2c3400d802900ea2c1c02a82930566273c3068625008a0312094c12b26ed046633a8673083902c6277943e80eb00a4583801b2c7201d2014c01b005201d64ad85b11561015608c895a8053006c0588ac50c5e18ac2fc8771096612e425b81970dbe0864014886d1132146c05c82e080530514315862f043217e40cb86d9005207c403a82f7161a07c403a95070c5e0a6402a80cb06fe04a44dd437f8bf218bc20687850e6e1df4654854714c2052431987d51fdd0bde50e8a35133a16841598a1e828b18ac31782190bf2065c36f87710b3e12cc25c84b705ee02e428d8899113e21b420787850e6e4e04259814502923f4c2a38ad0828b051456a42f78c5618bc10c85f9032e1b7c170d65b028a5a2c568400b8916002a10cc5f9032e1b640148771096612e425b8909122221b444f81f10a3602e4b45965b04320a6417b82e11375)) (q (ReplayFast.packedGroup 6 0x15c47682839a1e507c326426b8036015c121c35b018a23b40e5c22b046217dc32a8bfd1802184c2d395eb0b59013e068845b2016090c104807b0bb6050c0278df2823703441ac83ef04aa4d7c25f82d3022a02741419618803708d400d40d98cb6363a042c4830eea1834b5780d92ced017e3aa8580803717dc02b85c904d60dfcb528eb71d8a169c31888c51192226c3f685c50c4e03cc10f81c11c06006c6dc86e30b8e0c1c76586f726ee59dc05c94e7010a147a00dd6a51d6e07040b28901082e449473580f30bee18c44629335114a230c4568a9f2bfa0344a0f81cb1d96082475685d10a1a143c36f8de50f020494a7388e90a9a102c39c805f0eae046c00d41cba66a57f4a0f8ecb1d5a379429c81ca8b8b09ac2e2837f91da18ca135c5c90bee015c30a826b0cae1974330837f0b4e18c446193310056253c32c437f86fe18542fb802b0df2247c49087ed11420c1c3188db3283e0b6a330ce891d62253c3aa83d302da247471e87eb186639ec753465d8c2a17dc32e85a7045618c466c9001118519761158ce48caf09ac892856e84d708ac32b88ed04d511f623e80d118ce0d6cad485d50ab2403c9dd821c84d718542fb865d0b4e09aa32ec0571a1d195e11585c911da195a32dd63b1c35195e65584b586ba02b223cc4792bfa0d6c25a45c98ba60b6432b85a70c26174c2fb88ed046218c44619331129e172232cc21f1bd1195e02b85e10462316a2d6c5ad1bc91956118822b17f1194e10d86e70225193ea5b8e668b4708ac687426b84d6168a326cd211a0e04c466a464781e2413407f45c9a24a311a2e2c22b19dd168e4a78cde8b1b23b475b455191da3aca28ec8ed18c10b664768ec8848f163474e4057823e2efc02b822b023e003467e42038f8e2f8208fc057043e091c5a28247045a047c5d580570a92080c25d411f845a091c02b82d9023e2eac101c4530f9255aa08fc05705b21e6c16c80570912185c12383550b8a047c2ac86f117c2168c07a93d3066a080c59a8b69070212dc2e081130b8e56d45e584c525d10b661168247175615442e2805726ee02e412385c905b22f8437184b71792185c2fb8631118a226c28e8645898a0e022e4d5fd16d117161138247165d154611682471756015c23d824706aa12d492d4511845a2eaa25ac7cb27250ab61fc82ac85bb0b743e28c9c881f17142e442c784fa0b1a145c5c71a410a06145828108090e5622d80d1069e4d94375837588b60b4406884b486e70b441394247846a08ac1238cea85bb318c3db8c648513128c48187c71e41091e02b847b06aa174c2ac822b048e0fe4655424780ae174c14482d90c1a59dcb578775289a091c0af42d986ea1542144c5d30512015c1aa847b0ab24e4c3e5820305b20fe407a93d30e160cd43af94e3072a170420742d980ae174c144847b06aa4e4c3e5820305ba1bc42ac84050dea03d49e9833505b2010c14d82a9054e1a1cada8112840730cc101428980ae0d5423d9393263619143ba96af2cee18341448373289a091a144c05708f60d549c9864503ea18e414480ed0662149c28846458c8a015a2a8c77506aa11ec2ac86392ca203b419883898a4e0e2216ec47b06aa4e4cafe811f0f95091e29f861f086e14942a8420386aa11ec2ac81f50a76182c31c82f92ca203b42938330823f11440fa835505a203441c182dd04e6170c10195a9023e095c07682468c8b438c3e5463988a23b7ca1d812a870703441c141758dee13b202bc05711da05d45df81750c6d18b63168b3f044e2c92316c23104562fda0bac05711da05d2311d5550c6105d60ba862316fd05d631680570c7205d40cc860d0bc517f6371863a82eb18e45a280570c5a18e423f81750a2f166c5aa417580ae18b431c85e302ea11cc0f8847f17ce15245f085170bf9190605c96488bfb1dc45b485fd059e11249fe81768a2f17dc1ad80d1283e1564ad483db024a2e242fe83c1122d05d623f876309d2145c2a48be70dee17dc5f086df02ea19045ab844526720ce40568b468c830d6c0568b548c7318b402b8231045618e40cc860d17fd18e611586391a4118ee31a884b2c81145e2cd85168c73015c316822b0ba60fac23f86390c7618f62cd8caa8c77347436f8cdf19aa11141618de51a0e2444a0f8edf1092591465e46398ec613a431c931b06ba145a31cc4e90dee08ac1f58d1d19aa11149ac8339015a32aa316c05711da18e43168bbe8c7318b431bc22b19f918b602b88ed0c5918be21b802c8c5b18bc3168b7e8c5f08ac664862d8c5e2fa431784bb0c5e18dc01586f9123e1fb41838b690bee185431b802b12422284318862d283e12da31bcbe10c5f015c476862f0c6518d62fb88a110ea5932319c22b1a4518be115862f0f763472317c615045618b42fb862f00561be448f89210fda22841838631197a507ca3e462f84563472316c0570c5a23b402b462d8bc22cbc2f085e48c571eec64946238456332230dc5ab08b117f65cc8363171117961138b448bc7496c5a245e191da174e11595308b9f57f463b45c99e421f0479245c58f761edc78f45c388a203441398bd92b5116f623a8773282916b622585ac8a2f11fc28b45b98d563df22d9c08900b516b62228bf289a353943e544b984aa016c12f84d10971168e36f86e316d5167636f86e3197d145e28b83ed2bd2) (q (ReplayFast.packedGroup 6 0x29c65c8bfb06821b8c05f9135256a45ac07a919d01c20184004935510164a6c3fb84c7011d0ec61d895fd0bb60d6405382831a2d176e1128c8c8523599448f884f0df20c6c13882c90d6a0a421d8c5db0bc20ec478940db8df20cfc3de80da87633f0468b862b0c66124c6468e210f7a1be43208dd501b70b3c1d880da8c831ef46d686e3017e211c30c863da83a39da319c7bd1f8211ac13386331c4118dea0e8e168c6721e49c1887726621ef47e3862d1baa036e37180da8c5b5074641462ba24a345a2edc2250f2e18ac2ed8c8a8c57089430e82130bc230c404082b68bc31e5c2edd6392cf2123e3e9854c890f0d046ea437d86b20a0a194ccc505070704079817902fe09f602d811284d31be419f92b680a7014c75d40758596587c160405397b6014c03a82691e261b7c78c4269891e3c7478b832d05060b441a782691a3603fe07f8275090e03c40bc817f0c8e016c1904269869e0b4421f8de5121e216413e80a51d0e09a41a7843f283e24641b98efb1cae092439e83dd06f909f61eb8269844a3242052c34f04fa0ca413483f701490a0e78e843f1e2e180c7128467067e58541ed85db1922089468d912512020704743841702f205fc1ee8d7b0506395a2edc45b00620b8406882090a1e04f40168d7b01de0d64089448f9e26123c6bb45c58c065852247d6210b26123c2e2833f1c41171611283590faa3234a0f891906df09dcb40407580a62f6c3788ee700ea3c7478b832d0fa237648808341256a0dbc71283531af50dbe21f8de512222124484877108ce0b3c0c29641065621a405c80bf06de3244b2d8e568b47171495a407580a61e6c03a85a300ea374c70f80531e2a3b9c5ed85930ba707c4167833b08ce180c3b8843b030a4d5c261822512122444645886910920dbcb4285ad1ca117261a08dd70f86171624992d280eb014c3cd80748b73026c016407580a63b9c378807517b516b605c965a84cf099c24c833f1b2101d679487d50b4e0ecc03a448fa18a345a03ad103220201d412ecf3f0b5a1e8412e848e8b5b0ff496984911c423c646ea8c8d0c064d5c320965a891f39546cf87a1030a378a12ece21034310e419f93fb10f24cd46f28dd7282a3a1203ac0a722be440c88083f725a6124c248848f085e4b4c2428f8f01761bdc32f807504ba495401c8251106a51cc0d08533237901d672a80751bc510be78c8dd51c42180c26582cf085d169e1af85392569168e8628d1480a7014c2d18f1a814b03b407380a50059168e1d9857c8b0b03bc9ad43b3a18a0eca2bed5fd191911a624293bd2bd216e43d8405380a63c4a190c0a706a6044a029c053043e014c5ed83b31e36375464686e306824f4c38580f509124ddcb1c83210172212c43a83811f363bda190c77503ea18349bb967726a2117c05c813d210a0b341998435066e0c84399405380a6431478d405380a60ece1128d1680a7345c2348bdb00a63234306937726a258e405c87a10afa38841d98d9f0dc616121d9c33f08724fec43c938307663752029c0531919161643d82668b0304fc0a6802c80a74ddcb3b82790c1a4d44029810f1a5e35da2bec7b30a9915be30693512c721536b1e9657162d14e619f8d388a1f0b4c074450d8b6a550a267c42308420d641fe9546897f36d405f8c5c89731d545cc44a98dca11e4b1d447da00e58ea23ccded122110be2618427acc22422205c44b0c320d321e9c6f9070d0ef608792b486a30ef41a88ba8877b0cfc19e8b5a87432c7c3aa8b2886ff2e6c3aa8bd4841f115c6d381430256083a0f6c45d0f2a41ec853416da9b20c5c0f6415791da2d12042c4bd08520e82038c071218a017e1bf801b00ae18540b683bd0816021411a82311d2e397c62b85a707a6017cb3b8e350a72055c74a408580360ef40b68235046208ac62b808519c1102e3df8426877b23b4038416d8c2a006c02b83bd046a08c4115840b1d2e338462b91251cbe253c1e9816d0eaa247471a87eb186639ec74a440b91da08ac00d83bd0c2a015c3168cf70816336c4a783d302da1d5448e8ccd0fd630cc73d8cf4881733fc67d8479196a05dc48493310056330c1f5c7cb015d0ef63dd84ce80bf253c0b6805e86ff006c77942d7846a0b5a183c44d09510b5e038801b046223b462b40718c6e006e11a801b0f6601c4183837f05ae3e7c144437f860e006c1bf87bb046215f21bfc3070462317a16bc307095e006a121c2d704850d1e3158c9a860f23b4038c0710ba60c1c01e856e860f006c11583ea815f1144ab54071803608ac2aa406380f602bc0728071034e018c20c80cd0256044429e401b846a006a141c3590971072e1f6958c826318941a3401b80364314115813119d608ac00d805708fe168c2d381cb0ba60a0c309828b1979072e02b801b039600f402b85a30c26169c11583070b4e184c115828a860f17dc65f8cb106fe32ea0e5c22b0462072c062835d17d90a0e3e4858484d7015c75942438c52122c807949928d207dc3bb8453085e328405983bc8263090c098801b04d608ac805845501a208240058cea8263090c115801b04d6006c02b941f2bfa43146658ce519c604c4676426b84621e5c2be42438456006c02b847f04d6090c2f0847d0c79090e11582432c0211f4141426b84d60d6c98d426b84560c1c135437fabd643fa183c01b2c02) (ReplayFast.packedGroup 6 0x3aec03c80592bfa082a09fc10b1a2d01e602c805306b62f6c03c84ad07f606f203cc05317b601e402c835b26d2133c6bb411986ce046404d805a823303241b38385051e161402d40df88ba1e2c7c2839b073a0bf409f850f005a026c077811280f3016410d80cf08ba014c5ed812306b60464168847b26e603d406f87090042149c2988079043a15a42ee879480f30b443ba86d90dd21e3403c808d28020bd208cc053043602e43d98bdb061a0c54789805311da016422e8bdb02460d6c08c82a71ca6388468b84430df2599419b891b059a207c0f686011ded07b630481ec862b3c4c02c811900a62f6c10d80a707fe23b405c87b308ba048c74182a71dd2394c7108d17088618141b186f90c3a599419b891b1242207c4138601040e3bdc09281eb03c616d40b2909d05d60c541dc430d80b20d6c37482fd1aee0ffc05380748437016422e805317b6086c0298bdb061a01641ad95af07fe35da186c7b300b21b64374878d1e262f6c02c805311da117409181190eea3a0c1538e531c42345c23884430df2187419b93711aee0c3419493331e0d0ca630f850f06b60ffc053811300ea03bc29482570c5d046608c8052843b0d6c1689373214d046602c835b0231086e9b980f50ca9048e1ad9590822f5a841b3809481d7040c2eb85d5043a086c21080eb012a045c09142a78afa0162148c1e30507029c83a428186d2050429e425d84ea38820fdd6772d5e51340e0417b84ba38ea09cc3e31a8d016602c8f128233031478d405982f60464229805926e635da08ccd7700b205ec1ff835d08a6129423194af0f6643d465080a71e36375471082911a2d01660bd88ed02f6046402c81b71aed04666bb941b02f601641fc835d050230cc306820f013a04e41c084df0b8216bca6c81190aba01d40fd94fc850305ec02c941b093e4c6a02ccdd50506087ca0d8e530eea05ec229828308f607d4b3b8329064e10d4166965d080a0a9c37b93772cee1834229965d0eea0e0402c8280854f11040bd95d90f660d5406283371e350a061aa80f5066203f414082a9054e18e409585c10b5e5364292852b086e13ca19bc7731a2e3a0c0f8966308ee593a194c17b08a60bb46bb428382f623b468b8d771baa2f6c1118c8d05064ddc05c817b08a60bb496c81f11ca638847418f1b1dd211041b1833d059e1dcc3718b528643111cb34431f867a594a176c35d22b90a4619e82cf052105ee0bd8eba850705ec1f38eba84d30f7c73242678b523b4a12ec22919a108e624c93fb08d638920bdcf131baa1234029820b04ba40a424683410876014c0d282391ee605ec78d8e831a2e18cc1bc8f0684bb1234029825d218a1234747425d82f60d2c68b424b8c1a018c03d820f0a9908e60bd862a841708bc646417b891a08a4029409988be1834b2380988217191c050828281f30b3c19d885b10ae212443c82ed049606fa06dc0e5014e16040f140a5887e0f740e6950880a73ba475d80530f2e0ec43e8832d17b603e406d80a51e2a34543018f9904ea03fc7828e811dce12844a740a5821603fc68c843f0c061b7c26589091222244c998889f0fde329c07a80ff014e02940bd832119ba2fec67880b9019e03244a78f9b040e34346818125070a16d40f240ff869e0b4407f410b8de23b9c08592b506a6087c653410b86824e6a06dc0f900a61e5c1d887d1065a2f6c06d8d151c3e042c6ba80a706f9042e78a8603087e11ac3b986f11dce374c8809357030a0b3c484912510d24cc474083a9129e489c0c18f0481b703e4029879707621f441968bdb01b6042c6bc8603099624249988d17205e18f44a786408217029c1ac810b0dbe0ca43cb833f04d2022c95a410b86b2029c1418d1881c3034404a817302fe032a06dc0f900a61e5c1d887d1065a2f6c77380e10716345c085860309962424998902f0c7a253c316820b01b618da105d41d1ba1042e1c58c8f1c46375c05f80db108e3a14308934c81c33b9c378846b17b607f411c88291012082c21f86030996245443e826709264ad4b12810b01c246f2105cd191c460e4444686191e1103e602983b117b60974789821301f20b441a7820b07ae025a105c5db02f7116c17080d104120c8409e80aa81f31e5c3e8832d0de23b9c1128c8d090e178495a846b1af210fc30184cb070e585448486f72662265c3a7849107b64f9c1e4831f090203d48de8337042a489c07d818902f60f1c07c9535005a3ff40a3820a8923043cb2d448786a6121c95a425d80a61e5c1d8832d17b6097470f84910b4e089464545a788b600c417080d1041204f4287802d01de044c1ac8d7489233c5477385d31ba5097630e825d0922089432b44918c3a12446bc843f069a34e2248c0d108b6082409e82e100620d64089850f085f03bc016425d8f2e1f4419687730de23b9c2d3842f044a07c412e442f8c3a089432b80a703e211ac3b983f725a61724248865b085e19641a68de28cb7596c0a480fb03c519667118dd71caa16b44234657991e30c421f834c8cab0d3c168936505fe42f4089464d8192016c1c2809b03d10ec675d83b11aed191e48081c1084605e40bf810300b603a2320d41d1ae118f66f88fc70c7918ce23593448bc30d0469643b180a62f6c2f083b1043e345cafe85da8bc33c4c0298bdb07621e5c3e9856f0bb6087c3de83530616))))) (q (q (q (ReplayFast.packedGroup 6 0x46665e811f07f632842aa8d2308ea045c68e40df8842108c26780df0416046418243a9865e0ea402b822718ee0fec1d843c789ce324a1dcc7cb055d0ed677e85ab1da90ec61b381492cb6031c066812b070a026c0f143ad86b612b21d4c04f19f90e761ad901a87231fa40bb438b814216e2159c2cf067a0acc0bb437f80e22eea1becee10b563b321bccf030b563b6a1bbc5f90bf630021a8c07117a10d36050802c86971b8422483d2865f013c1a58377065e34741168ec0865f164c3e3832e8697013c1a6822d1a1e0d341a8822d04661f541a58bfe86a30d34119822d063a2ffa1a6ceb3065e1f54a4d834b9866015c1b381492cb60334063812b09b20e1404d838103c60ff4365833789de0c92197c31d2935098e1fe80a704aa0d641314329888e1b8c05f863a84c736341318074863b59e402b43158572379a16ec7c10b8d03ee1b284570292596c07d82908573099c02782b90efa0b746648227186a052441595a9123215047068e1301723654322842485eb043c2ac42dd809e33241168e008573099c0278e292cf233241138c3480bf05c490f404f809e017c4768e0084871f24121428f8f82396a02fc8ed00bd09a63e5911e846f39743dd8e5880bf017c0278e3e80bf4314027805f11da3b24040861508ea128c3e9941d0c9e1e7449088a1046e232c74f863104973acc2d28e90846f185423a879d12422284a0e80eb28821254318421b8f76045e19e811682e7103472f405f809e017c0b941ff96b611d45d48351022d07de0158c9282ff253c5c6417391da2eaa06dc05f0975013e06d804f04663104083c0f30c4e24040e0841702f205fc095805503fe041a070c18b18ce0b8409e85d901c1036e862804f01b5045e30a86f90dc64dc206dc05f1711013e027826701d608cc61a408189060d94b5183f10302221c03d80da809f4314246804f05120204afe811702e5050e03882331665045e04095fd091a18540a182330fa6324c465802b087a31fc49088a10c62167c2d08117190d050eafe857a8103050cb3c808102e506863118722810359e430a8233192631dc0408c20830700ac744894f190905ce1198c9a82871234144814300e22fa20a1c48d04661f4c465814302c6092c0388bd3290a16ec5cc864b0eaa4c620a1c235165d013e246832d0466013c0758c9b01d618540fb843f19260d3463b404f846608d40278beb166617e421f816318662f945eb8bcd1786184c2d095eb1bc9013e11982350342123430a8183087e1f4402b821b009e30cc0c580d12016319c0a181730baa176404a903f1066194c1ac8537063a0ed41928bb284372cb41a68b248343123411a823303421efc3e282dd01d62faa0d0c233034203ac64d81a101d608cc6108233034207dc075838b0c2a03ac119941d205e086c63b847d18a1086e638834d190907de0758c98834308d45f48233046a060c0d08b1b02c630cc5b18b61224a07040fb8b58834306846198057046a44940e0816504361be45e88bbd08fa3a2210dc057059e0cec21d8467046e246c48e891f12464cd43f5884f10fa58ec18d93fb17222eec10d8bb88343015c1198235164a58ec484933104f644941d041839662058c6198bcb17aa44940e08b9b06fe05940d040eba6a2596c06680c701d5045e08b814d022e060c05081e484cf01c45bf42399b9e16ac6df422180e22cba10dc3ad11d107de0b281db8eaa06864a788b111d1012e028804b022502ce0fb877709164f944459469016652620c2c5b50a3502a6054832e82f702840ed822082cf1f2c0de41399092244445f405380b2099c029835b06aa0d746968d791a8e359c69c8d751af611041a6861d11da329a029c26700b2014c19681391a8e0d641a98185043644940bd413984ce016419680530672059c1a783531dce34b46bc8d571ace35ec09c844105e9059e1338059065a1f44029833902ce0d641478ee7220644040d083e31b6a3a646ff8ebf1d7a09a4220963b059e11d421341a180b23b9c19681a11b863bac74c84e31c1215fc11c82cf039b073443c41a180b23b9c196805305720c5478e8f151d7a388c235912503410c5602c80531dce0ae419684450c060ca43c38909122a21f411c8db51bfe3ae475f82171cc90ae6196831505710ca622286030f0e242448a933110fa08e46ff8eb91d7e3f1c8964315888a180c3c38909122a4cc443e82391bfe3ae475f966519cd0bd6301950a84d336d417a8e988347006400a81a2824344dc0dc91ca816702cc0904267a18a099c1ae8d7682cf0c540b3426780a60694133805904d20d6409c87d50b261024969832905721b7c67c82291d310ca675c82291a290c566bc8d670dbe35d2134c053034a099c02c8ee704d20d4c09c87d50b26102496941398272355a15ccebd04523462134c0591dce014c0d2826705721f542c990d925a5086e10d82691c750ae61af80591dce014c0d2826705721f542c9840322be4f8c0e385bf26290c368ab81c7261d0bd66ff8ebd059e130a0c2ce551b3e391c6f181851c750a9e104860e851f0d64378426784ce0d646bb416782ce35e46ab8d471ace34e4233843f07c61712133c0590de108761338f068417033c79641ed834a082a03ccd570a7235d202cc1ed11da0164afe8079034a506a0acc01502b1086e1f083e31c61082e7bc839283db) (ReplayFast.packedGroup 6 0xbc0bb8785073a1cf466941e1801a32f20dbc02f1b45060e24283d8830300340178cd480f7527c006d0c50019017e2d284e6801b003403d805f043e44940c18daf030237d20c1c8ed1cbd060623a81171d11017e006823300be0bbc8928c5080f7003402f81831d1a5a8c03d818107ea0394140834d049d060e00681b7224a39aa006c05f283a0bbc0f08205001a08cc2a8400d88e200340c1420583c250740db858c801b003464341e183c208143b98471129e246c10781ef043e013c1b184430fbe23b470082cf1b6d083e0f0805f05de1472102c2d903c306dc3aa894f123a218410f804f085a23020dbc23300be0bbc64d41558872055202fc10700bd03e6167833b08720f7407c81bf06e221e439b93831f56107202fd0c500be078411981b711da507475141b783c208cc02f820511da07bc0178e37043e44946fd8e61036e3f92102c8ed1d59078602f8c81283a31ec0f088ed18b107860178c3b1832110410f9125185a31340edc33b02ab0f74319405fa966055411988ed005e017c0ed877303c2087c480941d224a118c74b8db31bfa081473141e1809e3e6471c41db80be507475b405f8c261684764805f224a07040b281db1cbe36a4061c0c329d50556892821f29660554480941d08c632240c1cc71183630bc08b8c8482ab184c2d08c9b02aa15c4998894f0306309a059c4610faa02ca01bc5a1006d06de6d885bd1cc100be01785fb0bea17dc0db8071164a30cc5dc41b7805e17cc9a8843c82e708cc0db827b166500be0b98071005e2d140b9836d043e0e4a0dbc233046a0e8459941a38b6216945d2417386da017c01781731866596c0d196790de2043c0178cbd19fa1f5405c81b12c761b9431a89128363347c67686e306820ef20d1c59f04fe51da0b9c02f021e36920b8cbfd046633a2073c1e90226039c1c2411981ea044a087c36d021e0e4c10f8118823f230c4629331266a253c1f34119821e00bc1d6410f86da017c0178d1d005e043c65e836d2c86037c08c861309c9043e1b6805f005e043c0d88d20821f0db4b2180df021e04662d28380821f00bc68e836d2c86037c30982b9005e0074691405f843e013a017c617044e08ac116802f00be043c5ad8b21175a30cc02b8ba117460b745d4410f845a017c0878c330c2e04640b9811f02e105ce2cf83f082e308b402f8db6823f171c74e411980be00bc1168ec6821f08b41138c6100bf00bc115861704260db402f8393036e46dc61982650de2015ca4285bb033a2f9c5b4810f172e2ef41a886e502e24862087c2dd169d017e02f847f26d204640a4810f2b51046608c836d2c86037c1138617042630841c085a5078d0466017811880bf017c116822b175600bc02f811f034603ec3e78c33042608b437881e10c9e192c0b9813b1d4e36c43708eaa83c3596c1b383b104fe04ac1fe81e10d960e041d2833682e71bc423b86170c9e192c3ce813b12364cd40b980ed1d6a0a6475841a380be08b4764411fa946017e01781a3186608ac109836d041e0e4c1088057290a16ec02f811e842311ec3e58306841f0524ad480cd0771068e1158227165e00bc1b6964301be15c41fd844d044e084c3e5911f2cda10840b781f702a20abc0d1829083ef089c63f416f993603b4628402f845a08ac01781b102de00bca5181b186da32843e483fb2bb20e4a076c17103b500be017822d045603b40b7d679175503b6a51802f8456084c1b6802f072646dc3068c3304ca0c74107819d0c9652142dd80ed17a60f2c90f8215237100be10983fb005e1d0483d81b113063ecc210816e805f59e41138c7f06da590c15c840d2cf20844113842703ee247448f87eb109e324c1678473044e185c19e86f9048a085418d88e904e21d3c3aa802f18a1109eb3c8227193510361b6964301bd08461158b69044e10320b7c0930b3605bc108440dacf23082204c5a518d50fc613f944081f70fc407d42118422054483d874103c60e7c0d1965880bf192c0ce83cb00be2e621f3cb9116b258ec5cd43d799261f0464c43178e0e1d7c26042f388f608fa142c5fb0bee2c920b6d4d902da0c5c179828482ff05fc5d743cb89722fa2156c44d05590e4e06f8315009e01c42f18571186652142dd807107ae10241e583e70f962d141d4819d07264882204c07107ae12ec03883ad044e2cbc1d6847300e20f5c5f08be92bfa2efc08b8b6887cf14445a243d780e20f5c23f851687af0eb41e9c22d00e22eaa1d6c07116890ea62268562873b34140bb8cb68407080c5d541ff974207fc5d7439382e22e62197cd1d0f8e33aa17ac2f50456089c59442f5968208c45fc411f80e22f4a06fc0df065e0c540278d0f0456089c08f8bd31232321a08fcd0f0456089c08f8393190e0524b2d80cd055e55a4b2d83fb05e90e4e687822b044e047cb3c8c86823f11cc30b8b6317a22ca46198bbb023e2f541c982dc823f2eec5e88b63007a0e5c08b8bd681bf0cbc18a804f01be0ea208cc2271931037e08f83fb0232089c1d680df073a0f4a06fc11f07f6113406f83d38232089c1d6811f07f60ec41a38c93044e30841138473022e326a1d6c11f07f60ec423f859b181d046608f83fb089a04641e9835b075a55a425243d38232047c1fd83b1197a34745ff80bf0566348208cc11f07f6113408c80df82460d6c1d680df0949)) (q (ReplayFast.packedGroup 6 0x5bc0f5814f028201a4055c0ab0e165a9a0b7c59f0b6a512c318414ba95e1f2469041318262009204cc09900f603b4071412b82da0e02076c7cb295d038e0068caa80ff029c16582c10d4a4e9403f801f0225026604c807b08a600940c084411056003468e8d2317fe332430a81ef0bda0d8c66f82ed1955026603d8453001a4dcc6554025804a373c07180ed0132185c012823908b2377a071c0e326ee02e4b3b8125004a371c0d88dbe81db00940db40e38132089c0128c20819b0334b2e4099801a009465e4037806e45a4173885c806f493c1e692a6806b0784655402580f600940068037006a0ffc6b74035804a003403d8035076a00dc228965d013211fc2668d6e81330df4371837904b6362c7094035806a089c04c8c7e819b106c0664099804a003401bc5ab070100d60068d07004a00342d58cf2804b009403d809908fe003401a84cd1956185c6be82dd1ad100d6012800d006e00d40fb861708b100d668e8bff1a0e04d401a85cb09cd00de006802f006d009603d8025013211fc07184cd1b01038e00680252a2d030eaf587848133009403d800d01320fac3e594af1956185c6c080c31af903663728204818705dc16e89091ad634dc99883088133009403d87cb295e026430b8227181a139c608403782563352012c07b006e030c30b8025007a188465080c503320efc1ff83390be61bdc1068227181a1b8c0d04025805e01ec22980c301b259dc09293770172038c30b81f1082a03b423b814b004a3bf40d88ed4804b03b420a802502de06c46b793731c2505be6b093731c0d052e3b9844100f659dc01781f508a61dd4776816f004a39cc19386311c1a0d8c461847b1ed903b67818ef303623b6a071c22b1c91036606180e3018601ec2298227193611dc63b8117186a4dcc60740cd81ea559a061c00d018659dc9bb81250172070c67e40c380f6003404c87c92bb233f45ff8d1d0652332204cc00d005e33540668d230c2a084a03acd231a3a0094664403780ea00dc06186170132171c78f409980ea01ec04c80d908fe133406180370c2e0b746c040d98186185c01b85c701b201ec03a8099018611447918f0d1dfe03b41348e8881b301ec03a809907d6030c30b8451006e17dc37182dd0c62231499a87cb295e447c1078e1502960362107cd8b1b09052e6fb80ed1c59030e03a8037001a512c145409980ea00dc006802f0132030c30b822702960b7464c414b8b8e3252061c0c30c262fe468088231a21030e0618bfd05ba3002061c5f70296030c684414b90460b7468240998132185c1138c4305ba30fa04ccccf0c26335c16e8cd280eb00bc006807b006e052c04c820f007a344c11a80751e1601ec01e8f211dfa03b40b78e8880eb1104b3b937704f2026c05c81250c1a114c2fb86e30bfa18d43188921118a226c452851f0ba2091403a8d7326e6386203ac0751cea253c781407588a6153c03a90d4848b12d426983551a7901d6122835d07fe4dcc1d78074848b360c0768d50846b3964b3b937704f202e401e86e30c6a24847278e5d1c9a03b44cb8d8b1c661d3c18a83f50791083e66a8d1d1a1e1104b3b937704f202e401e86e30bfa18d44908d23129e083a0a5c23501c600dc113807b08a6052c65083ff181d052e0a58c9b07ea11dc08b965d186908d601b800d005e33546878613042717dc5ff80c31a0d00de01b8213005e3924770861708b23bc2109c037001a00bc6668cf519fe33dc3098458806f00dc006807b19fa05bc7728ee100f600f477980ed1ce505be24f84d2806f05bc017800d006e08361138c76806f33546838d0f17fe348409a803682df01ec22980cd02de32841ff81e1844e303a0b7c6172966089c6498c9b02960fd4b2e801d1869052e63f816f190d04ae1138c40819b003467e40c798ea312c63c8c71078a30aa03dc0c71b6e031c03d800d03c20834095838102960334a2c414bac76244444f891311421b9412285c70c6a185c05c968b19c504ae00680c703c20834095824b0b8d03360a594dd019a0daa106c0c71d3907860068381018e3a7476380c700f658e4b3b9377024a02e40d88ea88257184c30b8ce4825316942e340c7845a0784116807b0252003409580c71a0e003411a820d2c76244c4508911113e1b94109412b801a01ec0948235041a58ec48988a11222227c372817d030e04acb458d07042709141c0420d842605ee0068d20818f052c2da853b041a53740f381e50832031c04d817a848b17dc26293e10b9a1462109c22d042508ae72681b11c85084e03d967726ee02e40929639046a00340e1cd0719e606c62fb84c50b5606c446286310b9a172c13641b1913622940e14129845a01ec094814b29ba02e41158235001a06c41098d20846b00341168cfc836308ac3cd81b0845701ecb1c8129845a04a2107ccc91956337c1a98d2e8253003467e94771a1e04a4107421389523322107c00d0c260a2a094c00d082601ec01780992cee04f4094809b26ee02e466a86130c62233c43e88c90fda10ec68e83410dc61c9c2fe82110d6a3324655820f19bd08462329550840b1b8477641b1845a01ec0068205029658e4a6e87d10de206c468e83410dc20ef20d8c1b119fd0816116800d1a26104c108820528ee18c2102c4130876231499a82051a41084603d802f091d083e1fb82c6840b) (q (ReplayFast.packedGroup 6 0x46dc00480710056007430b805700c601b402f826716d20acc16e80b91dbe5212036c063088a0024038802f01be007430b8057283e52141e080c280c70024038802f17cd013e1c1810e804b00741138024805f00ac017803d003a0024062835d163100be004805700e22f4c038800917d20024038802b009e0d5400e91b700c602b4afe802f08a659741ed8b8902662e62031c00900e22d5202fc00900e22f82027c00900e22efc004801d236e57f40388b7f08e62fa45f0821b16d100ae00483d3003900960048220803b013c02f821f004a0074862800900e200ac03180c700ae01c4a4285bb0f9e1bd426b931680c7002406381fa803b4314004807100ae018c03a812300e2015c06b8613282e0074043406381ae0b6c2d08233164d0096012821f00bf00241d6402580120eb40048071005623b48628009004a507c03180b100da184c02f40b18012507c070806300ae01c49bb9677017204940588b7b16c603e45c940b18012018c063805700e202c2070c07103fe2dca06bcba504662ca2058c7d308060a341e5907e810f01c40a18bae80eb2c741198b7280db015c0388b7b174a2d8c5ea817b032e2e4c16786e50676029202fc07100be2f0c5db8b6d02522faa02fc07101be047c31885a516ea2ed45ae8b9f171e11240ed404f801201c40ab402b818e013c59d40258012045c02b80710df60094119857904d65a940d1863111864cc4892817e804b002437d811700ae01c45998b2916462c8430a85a50c62230c998912502e500360f381e9013601a2004c009044e0094015800d08fe4e644768caa8057009400490c500bd0096015800d004a0e04227835b21ea3582015c025001208cc74840258012003401280ff0056003401280ff05a20d3c0048075089e03b49ea806d08f610cc2c8855f044e337c043859f0b4a16ac6878d0704760a740e880b0810f11c4004800d0c2a17ec31888c301ea4cc4b19852280eb003401280ff00be0022012c009010e0094476802b844e348a012c00d010e002447680250f963f3c1138caa804b00241138009010e003407688ed01ae11d43b9844f06b617ec0f78d1d00ea337c015859f0b4a16ac01283631236343c68384430fbe14ec30482cd0abe32ac2b3856507fe52bc0a781410f161934ad740d7844e3322043c009010e08cc76440878012017c00482330c2a00242fd8e011d820074a0e824a80bf089ca8c40258b4a026466a4009801a00941ad844f00be324c012800d089e0d6c004805f8062034410482930083044c09e807f085d002602f8041001200340128c77193230d487f8909266200ac64d847f2732303a02fc00d001200941ad957318810106004800d004a03b4227937304321642004c00d2bfa324c02f8025001201042fb8617001a57f41ad80c5186a326cb328921104e2284318859f181e0ffc05381eb03d2059408e82eb01ae12742048113029e193464340418b9e0032004c05f0c2e003401295fd06b60314076844f05a24dcc23d80f50082559c3848fdd010e1bdc004855f0d9605b42cf8c9b2cc62484450843d0c61017e00680252bfa0d6c0858bfe804b009402f80e1036e185c00680312bfa0b8406889192742116c104813d02aa003403f802d01de044c1ac83811ab6186c6aa41b7804a03846754155801a01fc01680ef02260d646a040e180be009400682e101a2116c104813d045a00c403f802d01de044c1ac8caa80f710fcb0b405fa93e009600680e102160d64603800d02160d6419c941d224a4314070802500be325c64281551d11017e006802501c203fc03d85f71812184c0db85a50c62230c467933110fa017c6a28c0480f70034070802518e201ec63c894f189506de6248c6d18520cfc0aa41298c2604a20d8c7b506950686240967c8333466c1db418186b6170a0bdc05706fd05de3e0879282df3bd40f6414b896e16ba098c289207103ee48c80fa82470e8c5ed411780fa0a12040c275010103b6227812281cf0d3c1ba40e3869e0dca06fc3bb17b5031e1b6839281330db406f4071834a01c203fc0c90a1d01f60d282d680f7003407f8c2b067e10e4491887d04224494625405f98ca10e461b8c53067e0842012c0ff009d0036012805f001a089c65e402580be01ec012882b1841017e04c822700f600944158c6b00f600944158c9300f6052c1ae807f08fe0ffc252841b014e031c04c8617004a20ac07182cb0d6a03b4370817700be139c1c889110b3e0cf43f681eb190e30d438f814f0282039c37b807c81c700bc03d80251056026430b847f07fe129420d8419001a28fc08b82c91932139c2cf81e902da1ac4071411788fe19e49e788f727e209bc1e884c1003200540a78e0a81db20ac64c40c780f604c403fc07b029603b40a580a700f60ffc1ae8099004a20ac01784530c12024c176965d08c601fc51f8117044e324c0b780c71935045e2da853b03d6254c2b240c783e2031c08b8c3482df311418a81171871052e04c822700f600944158c0e81c7020c27993a90b1e0eac2b0405f8c26017a04cc00d1a3a052c03d80e306ba0ffc00680a7013205bc12482cb0d6a0e4419e8cc882df05dc48888490656332204cc07b0132038ca5787c902f5052e0068d1d01c601ec04c800d029605dc48988a100f652bc23f835d07fe12946578025105600343e48377014e) (ReplayFast.packedGroup 6 0x33c0c4807d018e025c04cc5930faa0a140614089896655e203ec35b089e0004252847f095a010606387ca80630b8401880408003016c00c800100ea029c1ff80d705c20106068845b0082082202ec1230dbe04c202dc3fd00e90006a0e861f00fe00040c381d503b20e140be805b0112044c14d80f500ba4ecc12b807c80bb031c0ea838502fa061c02d809703a206242a1830300ba12cc33e850d274a12f404f844f0801025e22a820b04c25034611408980fe00041c282e1283a0d641ad80968003000400cc35900e9000604d861f00fe031c00c81e5000213bc292852f053606d40348581013214fc30782f9086e00143d9803d0659000604d801903ca0004a0e861f018e16542cc96030a7e4f6404480ef060604142d940ef8966027cabc812a813f165c16240898c3e165429f85990786022402d8119289102262cc83c30c3e16542eb8c670bd617a42f3960303ca03bc9ff968d08aa0ff49b195872c1d0066000809b00fe077c2da8019053601740778089022603442da801509b250740638075055200541fe809f039d017602d802d0606522c02e40198b6a187c0638019004214fcb38818f03ba140421082c709664fa413981050c1e07e42938075066604da000c09b0c3e031c0008141004204f417e82fb022614a43ee843703be16d415341418136050414dc4ef0a5e09f20a0c09b00fe05040778089053601d20e7c5930faa0c941c0413d80fe04f40a0c02d04ae01d209ec1b5039e187c063853f059605040ef813d0c1e50fc29285f0859714fc00c81b52766073c04d80c72ce214040f28419060a281c2da80d10c1e160c03a83ff0b261f5419280b083bb14fcb38850108320c0204dc07f0136029c1c594f706ce014c16540bf80fe02841c28031018e0b24307807f071614fc050838505960774a1f8525086e107c21880bf039d0b2e086853f0142026cb388501083202fc18242c98b6a0032163c4191fcd097612e8210855f0abc10842b980120ace21f9614855f043c12ec22504b90a8600d829d81be0a661128062801300247b8429380121e0a148c00928350876004821c80f3002403c40538012014a147c009097d09de0048276851b00247ac428b80124eda144c0091dcd0a1600487a0850300247b9427f80123d1a13dc0091e7d09e60048e7684eb00245a1427180122d92137c0091b2109b60048cc484d700245be42698012388a133c0091e2909760048c8e84b70024774424f8012313a125c0091c61091e0048e64848b0024742424380123a1a11dc0091db908e60048d02846f00245e2423580123a92119c0091c2108c60048ef8845b0024757422b80123c1a113c00917f508860048cf88437002466e42198012339a109c009174d08460048ebc841f002474c420d8012367a102c0091709080e0048e4a83ff002471d41fb801239520fbc009179d07b60048b9483d300245ef41e780122caa0f0c00917b9076e0048bda838700246d641bd8012375a0dbc0091971068e0048dc2834300246da419b8012372a0cbc00916a105fe0048d7082f7002469641738012329a0b8c0091a9d059e0048d5682cb00246bc4161801231720abc00918e505560048c3c829f002463e4147801235ea0a2c0091ad9050e0048c0a827f00246b34133801235d2098c0091c1104a60048c308247002470f411f801237fa08bc0091e25043e0048d188217002475f40ff802a00841f440f985a248b49b240ed89b61b2a070c4172b59027e1ff8021013e061c20881e30b6a058206fc0091919036e19c82a105ca0b9c8b140d780b2006a065c69f034102fe053810d2181016600480cb191a3c1c1d980091e36016419682251a2e3ba400480591e3202fc23e84a904ba3a0a065c00900a632346ea8225027d031e00480588157122405540c58012367c6eb82a31b95030e00486f504ee4b5a058c0091da502b600481668133051c09e80ca810f00241b7407d8d9604aa03ac0091aed01c60048e8280db00246ea40638012345a02fc0091ca5015e0048e20809f002477b403d801206f201ac0091e31006e75d800980360022017d1ef121100ae35283d4804b01dc0cd401b8f66006c015802f004a015c11b803d009e52bc03e8b88804b00ac3d98025295e036c015802506ba0314015802506ba1ecc23f9393295e017a017c09906aa0bcc04c4025804a036c29a802f194200aa012c02b0a6a114c01787b3004a40746508062805f0db4017840501b600d4015801b0f664f8c01e824305e900d63d9840f27c601b2017c02b0f6614d40178a17004a00d2031c555044e0d1a017c02b00360e5c01e90c5005e018a036c01b028a006c787402f844e00ba031c01b1a1d00be643801b803600ba02bc28f1cb1006e02b802b003615c402f8243044208c42f2405f8a9208c41eb405780ae00be015801b068e23b4017405780561ecca57804fa18a006c01a402f844e1552015c01b00561f1c3df8233045a05c48628c968057006ca4a832f003b4314098401b803a006c01e802b01b5006e00d802b8f660074012d5fd0add007600e80710a9100763d984af295e14d200dc2470036080a004c0710012017c012801d17120024038802f01be013c015401d80e200245df8025001201c400e861700ae018c0368be116d250d416e405f801201c40638b8900e200245df8009003a)))) (q (q (ReplayFast.packedGroup 6 0x1d8c234414f829e089411c41618452018a058c5090161056e28180b082b314140584157898e02c20aac4ff0161053627e80b0828313ec058413989f202c209ac4f7016104c627a80b081ff141c0584091890a0242055c45b01fd01560638394802f005c055402d80d600b200ac01500a904be00c8272804300840ac404980920782096c44b0ee20b7c45f412980320d7a088c51300d1041e05181168207056c2ba8573240104068fb815b0aee4a8207bd21125b6452c98081a924e902ce09c832a814702cc05187b301e600f423f9393001659b414840f386ba01d2051c0c7014600d2078c07103b60f7c02f401d8296170437a815d04ee00748ed40eb843a076a072c16d0161038626280b0803b00740f38205026a08da00ec293003a055206dc00b1f05036602981211866047c08b81290016035e112826c80bb017413440cd889a072a062c28f041d02de21f8449034102d60359347005902ce06385928153122407b80a880df0ffc0d54037806e0724037405980b20994056c0c70159028e0bb811680b3016423d8355272613c4468829080b301641aa87a301460f0c27640a380b20d543d180cc812703640364059818e00d402c809301461df41aa8481016603c40c2955c81670fd4052c1fd0521028e278809303fa01641fa8290812b11142248da28127024c05780de81271df49e987ca80ef05bc2dd921c80df036c82f405b86f60a1a02cc35509024f4c049404984ce0124005810e809308a4108402d8d2e548a00ec12f0405002e476802d0092068400581bd003a01640b08163224a4314107822d048e11f40854059803a012447681bd005a0684224821f023e063c45f8909218a44940858217048d0076476801c809306f43e1804900b201bc03b88bf045e2424998805b03ee3f1c86281e880ef00b4036406f81be002c0de8c3300de17fc301823a80df002c07581db037a00b4476821f031e1f0c02c8467224a01bc3708049087e1e1c098890904f24cc47e390c5048501be21f80c71842070c07581db0512068c1f085c480b3087c02b404980b206f4024800b02c61f0c1178195049e1c0c0984059837a0124370800b00b6058c3e1843f11da087c016818f03ce09ac3038467013e5852024c05b005a09c4005802d02c608bc610400b91da087c016818f018e002c2c9806f009209c413781a1041a119c1f1822f018a02d4610404991da031c0058593043e06f43b884490dc2012408f81ff059e01640b081ef1b3624248f78195048d0166476804903fe01dc063800b0b2606f40ca8247058602d411a404980ee06f437088ed018e002c2c9821f005a063c02c81950092092c09885ff016a080a024c19504f60f8c02482a3016a08ca03bc1bd0dc201bc47680c70016164c10f802d031e084c1358205032a119c16780a503d901bea0e800a80b31b84117812902aa0f8c024c467059e07340df400b80a623b410f802d031e031c14486f100161f4419692b4801700b447680c7043e063c14486f1009202cc0d28053018e526402c91c70016067c0c3820080b351a4072848b0c52403c02980c7024a02fc08081a70faa164c043404991da076c08380d6805b087c0de88ed218a062c016804900ee01640e981da809300b40de818b0e0623b406390c5065a006410f800103b6074c10781ff02c20d5c222812d12261fbc1038901038202e4079807f082e108c037811305fe038405190bc805b00b403f80f3003224040e08423031a064c037804904f900b647681bd043e43140c58077005a032406781c10206044413d81db028208bc0e7815680ef047c107810b045a102c0b0402d831623b40e08455018e006403b8095005a05e40ed808504aa065a042c455010a0c0a04ac4550032082c1308085810a0bfa03bc455018e04740168015029a0c8a016c019012a02dc08980770059062e0ea80d103160064079807f0382044c03780a329bd075663385d501a2062c00c912501e6194a0abc7030f8610fcb0a86df045e055a0e9c22f0f8610fc381812902ae055419f84670dbe0f8cb0a41cf87c2093a0dec0c7006906ee11e8d9a836b00649b6409181220f420cbc167045e050a05bc2d3019202dc28a842a831f04f40d0833f04dd061e3d980c70b2612c41d48052830b1f2c049829f095505f6108833f04d105ae3e5823e82830cfc094822f04d504f619e8341023d016e02d80b082670cb43e88132826f019c047413380f24ada02dc0c711da449448090c500020704083941d0842105c19687d105121bc406b8133262a04f402d8136827b0534373815109b2457c28192f4826f0a0c0f5413383a607640eb839922be4ecc97a850509f24c749d5930c82631b84224846506820f84b0a412b818e06f2091c8ed00c504861aa8056823319ec1cd40ef8b3a32d43708cfe81871b8499b88be817f471c0dc9132814304840e281bb2231027e0ed809b803606941408229224a018a04bc19702d605ca03ec0c70fa900c60b3817b068204ca000c07d00020064018809b01ad0006000807f0c3e025c1c5836700a602fa04bc0190062000404b807f0592078c9ec941d00fa031c2c987d5013609dc37a808701864bec24980b1024e131411a409b84c601d204bc00100fe031c0c383850142033c0c2809700a605347c282610bde378204bc07f0002061c1c280a1030a) (q (ReplayFast.packedGroup 6 0x1cc15f913b0f66001404781c725b616fc2e081170712036a019c0110cee00a415f913b0c8619cc33c805300ce4b7c91d803901ba20b49a3872925c201cc1f9943d25c61a6c47c80c08023014c3398677057e00a400891410cf2449c1728675228a01cc32180670576197c08b8711228602d48a38033227a15cc115806d0b32142c027856b001603440e88290809f052c02781d10a8e445a019c2bf228a3d2c34e87b3000a14cc2938531222a07cc41d88412762224c26a93f3049a0d0c88b803306da44740ef85572899004601486770ce6053407792e900e6045c33986430cee19e4029802900ce0aa415d80c700161f543e583ff0b82004408291a9061e0cd402b40118cee19cc33c92410a1645dc76f82e3002103be0638053022e1c440a680730f66001432186730cee19e4014806705520aec3ea87cb07f203bc92180b50a664f4c8c8830f00ad03be3e581170e2219dc33a803905ca03744168835268e51cc66089c501de04dc13b80f7020a142c03640f7a34a154c7d287a50372149c2ab918680e719cc33b867900520afc083816d25ca452492280c70c8619d433986770cf2014c014806700720b9406e882d268e1ca44e280ef01ee1c6c3bf807281ef46bc29992f881df46b429992f680e7014c15d86790ce601ca033c2a9057e49b4895922900720374416883527ea51cc033810724e5019e1549267057e44ac0a6926900ce045c388926f016a14cc93891950d3249f427581a50ae216fa067c711022d032638a94be818b069404740b5a87a1e8c0624073892e37742a28ec280bb1c4436783110d2e1bf2029c2bb0cee19cc02980c7020a142c01482892531014e02983f907fe0aec15f86770ce6031c08981db005244c494c8289035e06e406780d123ea1d1c8e240298052096a029c2bb05520afc33b867300fa041c077852d018e0172014c02907f219cc063836d022e055c15482bb057e19e433b865f020e1f54029925502da49fc128852f0a5a20b48de80b52641014e00586df0512043c28580d104b900a607b8073018e00a429782a9057613bc30f852d066203243ea959707fe015c9e0950503b6014c0d99196819300f40a840298ce60aec2978679120e142c06780c901a200a400082908263037c07ec22300c501ce063811701ee05dc2b882a905760afc33c86770ce6031c083816d0c3e1f541ff81db01fa44a48a79133225e01cc34e84eb111e22549d88843052e0cf466040fd826217040838005000e04e40d781b902aa475c0c885570a4e565a07bc0c7022e19e433b86730c7e190c07b8163065a1f343b2817705520aec15f816d22be49fc95a925502764efca88852d01fa489c09e81a882c7045c07b81708263058c8a7813122a905c615d82bf0cee19cc31f8643020e1f540b881db07ee1dac0bb816d0a5a14ac3d441778dbe00d20b8c7d5020e069410e85bf262a4ab436f939702f903de08b82a9057e19e433b86730c7e190c47683ff07e6076c3b5819d020e16fc10e828d244248648f491210f96126c37181390c4a1ec429680f682ab448c09c9214828353ec2cd40ff835e488a072c0e52a1a05c407f814102aa455207fd14f01fe4bfa0b8d157261e0534982416da2be4c3409c92f482d305a48a79155026245020b4c16325d2053496f416382b604e497f415f827244e20a8c107022e0a24378818f2569050e063821106ae2444424800106420682094c2990035049637882892569048e091800b00c5048e0b480708243043c0b4824481f703441e740f38ca2203c7cb40efa5364a8c09c913481b356a476f815e80bb0cc408392b505e20172066c04f01c2096a062c3f30fa5020605386ca80a7014c0408313061e47c2040d18b0622463a029d1eb23fa0c648c6401980a603bc06280fb01020a7400c40c58032045c005816103b5006600c806d018e00d400c80c70512045c02980ef01b2041c2ff84490f0e244442480c501f604840a8825a818b048400c80c70512041c06c85ff08921e1c4888849022e002cb2080cd018a0d740cc40cd822e002c06681230431033602984570032031c144810701b217fc22487871222212408b832b04920c2c0ed890f114e03bc1b281b101e60d741f680cd0736049439b960b02c608aa079c3650252042c1f78045073605c41cc40ef81e6050c077814f043103be0a181bd020e014c00c80ef029e08840db821b02e658ec1f083531222076c08b826d10920c8425485ad044d053e005811681df00640a181bd01b217fc0838339022e06f4063800b01de09fc15941438032014c08380d901e6050c0b6801b018e00d421d80c7051217fc112814f045202e40ed965b01bd05c609287372c1608b20b6c07506a6015a0a7c4790f0d050e00c806c8243048400d40d98286045c005835d06a6041c02980c700320a240a78c3301b20adc00580c7055e002c22487030f0e2444424812702a30c8406f414f8016031c118819b046608d411c823b029e12a411480b92cb6076a0a1c04f00a630cc08b800b028604841504143822e014c6198107018e0064185812902da05440a180cd049205da0a1c30b0252014c0b683fb02a200642268c33022e002c1458107018e05ec0b28171028605dc236824906c204b20bbc17b02ca02cc0a1416d80a6045c0058c330521058e094805307da031c1d487cb0c42) (ReplayFast.packedGroup 6 0xe4a0f80268013003c00883db00121b6400b80df0036181c0838117029e0ae419f8012802f19cc22d80d1002e014a004c0190012116c0688303002f0a54104400987b6037c08b814f002e00240938013067e00aa00bc0df020e045c08f820f0286036a008c00f0032005c00882b5007e00ccb15403f818e00d4036800f00220ad40018017020e045c00c86e1007e4ad492a82e3230a0064361869f020a0cc201fc1170dc20044001800f002e010403e83ff0d8601640a783170b7e0a34075819d2431004600c84ed0e16053c0b980c702ca003c1ed86b5020e045c0a3803f2cc6246c99a804100a20d146cd80df015e004201fc01902e9005e33980c7002e00fc41c8240807f0064063866905d202a200bc6730032031c00b93750dda1b4cb3a8028802f031c8c18028801f005c339805d001e016c01f802880b7031c334805a807f003c00c803f141203b202dc019018e0ba40548028801f017400780170a96031c3e8805b00ae0184000809e801f017400c803f0582005c339805b05fa586412b81132a1a14bc0074061820e006496a929106224992007c07d020e1b0c00f800f0d3e1eac142405b80b6005a02ec017018e013c378403f807e005a02dc0c70de1014e06386eb05aa04ba028c0c702ca045c36f813e802f006400b82c10d95013600c80c709a212b200bc019018e013425687cb08fe189400b404d809a031c00c807d02a24e5c014404d8cf2041c08b8019018e013c03e825b009a059c0b286df0b450136027825b00fa041c08b814f018e586401480bb01320a14a0f804d25a5013e00c80c72ada06d2026c6df055d011e0639052807f031c044403b829e0a4201cc14f018e043c11481e08023006406387d10062116c068801101f24b5201bc14f1f0500b611481b68057180c08b810700f500a601481db0036053c0b040298032031c00087cf065a045c378828900364ad41a0806c804f0064063929107fa021a010c01f00561b0a00fc6cb000623da00ec1892899005e25380030d95004e06b811e8023034422d80e301ce004c104400fa596057c962400d828a038409f400b82de076a003c10302010016051931d22ae439400381c501fe06e418692cf23ba0e342df87cb0b821f542c384dd0981000e002800d0cea19e4001801900150036083800d000a19e433b86730cea003c97a932524aa011caef882d106a4d1ca398011237a14bc299816d261a4c8415e82ab256a571493f401180224ad400b816d261a0aac93f869d03e5005e2969321005a49fc155915f013649f2008c2bd054a05b493f852d005a4c82007c00d013e031c0008288801b001400186790cee19cc08392c525a6003400c9290801b48e4026882d11d60034155913902724b2c29680cf25a90036932805d25aa14b42998028801755fc01e4005800a010400186790cee19cc33a863f0032031c03e847f0ab200340da800b001e0e7c037801c801f031c1448003003215643398675265e09dc0ae9311195a029c0ad915a8017031c14480190ab215942b5853b0016043400f8038801b175c001807d0032010423f8559018e001433c86770ce619d431f81b50c1e0a242b5800b021a01440b484db01aa14b45468027002e13a42b0400b8032129420d80e90016076c053800d00d2020c26d400b806e01b2002c11700821ecc00186730c7e01f43e4847f0032156447681b50512003c307800b0512001c06f8005014a006405384db009e044a005c6790cea183c2ad839f01be19dc33986b5021a041400f80a103b616d49df800b0022014c7fe400f80fa000c33c8675028219cc020807d0f920a24003847f000600642ac80df11da045c3d980050cf219dc33a86b50c7e00ec01f805b0b6a4e443b681db0042149c28984e9001e048c078920480b70a24003847f0032156406f81170c4a00142df80a709b62a34008804f0226007c02d81110aad016e2b685df00a71bdc0dd805b03f5013e31285330a5203d43d885572d1100fe00c80030c7e00fc2df80a709b62a34005403f8b6a029201dc673000e16dc2e082770b06029c0054039a77e05a2019c4172b8d00a69659265247200fc8d04011a49644a409c9240801719cc33a9309195a04e48ad400380520194008852f00a60aa433c86770ce6000c8c891a9232a0b9401d852d2355000e032804f0022014c15486790cee19cc001924124da00e400581c7017a00ca005c7b309c21ad405892e9112e4eac47a8117241a366438f400380ca0184027801100a60aa433c86770c7e000c005803900ce03740d281af105a4d1c03595052a22162c97592690d3607ca035d1ed241207cc2df869b0b12483a005d23d2756045c8f380c7001606bc10a87d507fe09d2001c06500c2004402982a90cf219dc0e38067245214b49218697000602f2033c03904a60372032c0110a5e014c15482bf0cf219dc33991272256450488a82e500d60ac42969142809f0afc33b804f020e4522027c04f0022014c15486790cee0194939924505ca00ec1d34065809e014c38d8116809f004402982a9057e19dc339914124da4bd40328497019200ce29692ee8023014c15f86790cee19cc321802900ce004491d92df227600e403280dd106a51cc0628033002219dc01482bf2276190c339867900a6019c96f923b0072037441693470e524b8441a947300ca))) (q (ReplayFast.packedGroup 5 0x5aa003c0c70de200240018107022e053c00c8ec70432083c3e8810b016e180c95a80072639001600780f500321ddc244870b272e4f4c19a83330836003c00c807d2cba2cd408980b9018e1bc400c808d000206940018107022e053c01a806d0522096c2128005019a056409a860b2b3a453a007c14f001e04c4000400f801e031c14480190de201b40098107256a1f2c23f855900ae00d403a84b507f2006a009c117067a015a007c019018e003a004c019018e1234004800f80fa0542004c009091a003a004c001022e053c004834100590026063848d0fa2041c00c81248003076c0098003020e045c00c80c70012000414486f100fa4ad499087132639002600080c70de20a240098107003200240098117031e1c2c01440138026076c22880150032031c00f9369029211fc1dc401f818e004c0ed80010de20a2441581070dea09dc99287cb08fe133403a401383b6037c0a7828b002200040018107022e0064063803500da004c1fa805900ae02cc124968700e9004e00983fb009a01d2009c14f00c601c42378107000201b408b80c7006a22fc484844b0ee2017c1b1812d10d2015c16680c7007a1f2c00c80f50e16559a008c0df029e04a2003c713070d000e00386a50d96000c361400f80fa4e5a004c07d2569001e3658009057e008c00180090d861a7c324801f014e0afc003814f004216fc075800f00260044048400f829e0a340ce9203009e027a003c009022e053c0638081001e1b2c00182bf0d86007c324869f0d4619a4003802300420a340ce85bf01d64864388921a8047006406387cb095a00a2003c0c7000e00843e5957d005100860d684c100f9001e0a7819d0b7e001a00bc107003201f404f84072521003e004800f0d96004e00182bf0041003e0048081029e031c00787cb00fa12143658003057e4fc400f84c10025003e0048081002e008c00780090032000c15f86c3003e032a011c0170032031c0a8401780320d2401e40078032008c003827880270f44008c3690049003e03e81070032031c02480470062024c95a400b80fa041c00c811b099201e400582f68013045c0a78019018e003c008800900ae005c2288075056a0fcc1fc83ff01f6076c14486f1004e043c0958013048a07ec09081f108e602fc8348363088247ec08e831f28ca02e406c402787f20fcc00dc771020e053c031806d00be01c404a825b03e20b3c017963a802f004400b80010075005e06f80570d6a031c00b806d006a041c0618116802f045c19e806c8027045c063812b067a09a2004c0110032031c03e8151001e01f400883db020e045c0a780c7001205940be8ec7055e) (q (ReplayFast.packedGroup 4 0x9dc2dd816f262d0026a0f80048007001c0028001034a031c00184030132507c01b4003800a11fc0da800f000e00040d2840508fe00243108005089e053c0fa80d12b52428c055941f01a64e8c079805500ae24340028001034a000c00c800b0982010c12c81090b82052c8cb400b8a5a1482004c007000a00040d2814f0032031c146819d001e03442ac95a9283e578c13b8076800f00040d28007002a006c03c80170012004400a8007000a00040d280c7008a002a004c0050022132400480d10026541c00a8007003601e40838019018e1f44006929a8037002400a80050002069412a801301a200da004c009000e001422a80030032031c00880d10992006c12a83ef04be021425e86d902a6045404e8259272a00040d280030b82039200dc01b00220f6c00a8007000a00040d28107022e053c00c80c7009201e400f825b00161b7c3018045256a0ae4045810b023e1be4099401f802a001c03c8001034a005a00dc01500f900460088015800206940a7829100360064063801502d6108c002845501a208241c7812e8037013c002401587ca01d2009c00508aa00640638303058e046425e400f81be00040a780fc801301fc0024007800a588401480052c420022002c0c70512003c06380050f96001c01e82ad00e9002623d80c70032) (ReplayFast.packedGroup 2 0x8003000e02b2001c0290003003c0018485000e001400081a50032031c068800900b212d42ac95a9030202aca0f95e30852002c3b184e928ea060c00e85330095002e063800704ee00040d2814f28a216ec0b7921d012e05fa004c003000e00040d28107018e01f402280090dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37556 : (runProg 6 (evenMask 217) (s37556,get4 s37556 0) p37556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h80 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z6258,(R u1 Z3 1)⟩,⟨(R u16 Z684 16),(R Z4312 u20 20),Z7341,(R u16 Z684 16)⟩,⟨(R Z1461 u124 124),Z5071,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z127 65),Z3632,Z6500,(R u65 Z127 65)⟩,⟨Z969,(R Z4519 u102 102),Z7629,Z969⟩,⟨(R u93 Z1590 93),Z5177,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z5698 u112 112) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3855,Z6685,(R u72 Z380 72)⟩,⟨Z1143,(R Z4716 u120 120),Z7780,Z1143⟩,⟨Z1832,Z5292,Z1832,Z1832⟩,⟨Z2828,(R (R Z5850 u60 60) u124 124),Z2828,Z2828⟩⟩,⟨⟨Z544,(R Z4171 u112 112),Z7028,Z544⟩,⟨Z1332,Z4977,Z1332,Z1332⟩,⟨Z2212,(R (R (R Z5415 u20 20) u60 60) u124 124),Z2212,Z2212⟩,⟨Z3179,Z6074,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,Z6366,(R u65 Z25 65)⟩,⟨Z776,(R Z4350 u112 112),Z7382,Z776⟩,⟨(R u93 Z1489 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3677,Z6544,(R u72 Z178 72)⟩,⟨Z1020,Z4550,Z7658,Z1020⟩,⟨Z1647,(R Z5194 u20 20),Z1647,Z1647⟩,⟨(R u113 Z2603 113),(R Z5724 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z6772,(R u65 Z446 65)⟩,⟨Z1179,Z4910,Z7845,Z1179⟩,⟨Z1949,(R (R Z5310 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2862,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2862,Z2862⟩⟩,⟨⟨Z563,Z4198,Z7127,Z563⟩,⟨Z1358,(R Z5003 u102 102),Z1358,Z1358⟩,⟨Z2243,(R Z5439 u120 120),Z2243,Z2243⟩,⟨Z3237,Z6124,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z6428,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4387 u102 102),Z7526,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z5607,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3756,Z6578,(R Z268 u8 8)⟩,⟨Z1036,(R (R Z4605 u102 102) u120 120),Z7691,Z1036⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5223,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z489,Z4074,Z6843,Z489⟩,⟨Z1216,Z4931,Z1216,Z1216⟩,⟨Z2136,(R Z5341 u20 20),Z2136,Z2136⟩,⟨Z2991,Z5980,Z2991,Z2991⟩⟩,⟨⟨Z580,(R Z4234 u112 112),Z7210,Z580⟩,⟨Z1394,(R Z5027 u102 102),Z1394,Z1394⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5475 u102 102),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3278,Z6170,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z6468,(R u1 Z89 1)⟩,⟨Z926,(R (R Z4459 u60 60) u124 124),Z7577,Z926⟩,⟨Z1552,(R (R Z5145 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u49 Z2523 49),Z5656,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3797,Z6652,(R (R Z324 u8 8) u39 39)⟩,⟨Z1101,Z4687,Z7737,Z1101⟩,⟨Z1765,(R Z5259 u102 102),Z1765,Z1765⟩,⟨Z2749,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2749,Z2749⟩⟩,⟨⟨Z510,Z4116,Z6912,Z510⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨Z2178,(R (R (R (R Z5379 u20 20) u60 60) u100 100) u124 124),Z2178,Z2178⟩,⟨Z3043,Z6014,Z3043,Z3043⟩⟩,⟨⟨Z611,(R Z4258 u20 20),Z7284,Z611⟩,⟨Z1419,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z5512 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z6210,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,Z6272,(R u1 Z9 1)⟩,⟨(R Z718 u80 80),Z4316,Z7355,(R Z718 u80 80)⟩,⟨(R Z1465 u124 124),(R Z5082 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z139,Z3639,Z6514,Z139⟩,⟨Z979,(R Z4534 u112 112),Z7638,Z979⟩,⟨(R u93 Z1594 93),Z5182,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3873,Z6694,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1147,(R (R Z4724 u60 60) u124 124),Z7788,Z1147⟩,⟨(R Z1839 u40 40),Z5296,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u103 Z2832 103),(R Z5855 u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z548,(R (R Z4178 u60 60) u124 124),Z7050,Z548⟩,⟨Z1343,(R (R Z4988 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2223,Z5420,Z2223,Z2223⟩,⟨Z3183,Z6082,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z6382,(R u65 Z29 65)⟩,⟨(R u16 Z783 16),(R Z4355 u120 120),Z7491,(R u16 Z783 16)⟩,⟨(R u93 Z1493 93),(R Z5105 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3712,Z6552,(R Z191 u100 100)⟩,⟨Z1024,(R Z4568 u100 100),Z7669,Z1024⟩,⟨(R Z1655 u80 80),(R (R Z5204 u20 20) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),(R (R Z5735 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z462,Z4050,Z6801,Z462⟩,⟨Z1190,Z4915,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5317 u20 20) u100 100),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2893,Z5935,Z2893,Z2893⟩⟩,⟨⟨Z567,Z4206,Z7132,Z567⟩,⟨Z1363,(R Z5008 u120 120),Z1363,Z1363⟩,⟨Z2251,Z5443,Z2251,Z2251⟩,⟨Z3258,Z6132,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z6436,(R u65 Z62 65)⟩,⟨Z883,(R Z4405 u120 120),Z7533,Z883⟩,⟨(R u29 Z1509 29),(R Z5128 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3761,Z6586,(R u72 Z276 72)⟩,⟨Z1040,(R Z4616 u102 102),Z7699,Z1040⟩,⟨Z1729,(R (R Z5232 u60 60) u124 124),Z1729,Z1729⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z5751 u60 60) u124 124),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z497,(R Z4082 u100 100),Z6847,Z497⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4938 u20 20),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2156,(R (R (R Z5349 u20 20) u60 60) u124 124),Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z5988,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4239 u120 120),Z7237,(R u16 Z584 16)⟩,⟨Z1401,(R (R Z5039 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2301 45),(R Z5479 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3294,Z6184,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z6475,(R u1 Z99 1)⟩,⟨Z931,Z4471,Z7590,Z931⟩,⟨(R u29 Z1556 29),(R Z5151 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z5661,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3816,Z6660,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1114,(R (R (R Z4699 u60 60) u112 112) u124 124),Z7749,Z1114⟩,⟨Z1789,(R Z5264 u120 120),Z1789,Z1789⟩,⟨Z2778,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z2778,Z2778⟩⟩,⟨⟨Z518,(R Z4128 u20 20),Z6975,Z518⟩,⟨(R u93 Z1292 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),Z2185,Z2185⟩,⟨(R Z3048 u124 124),Z6028,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4274 u20 20) u100 100),Z7313,(R Z616 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5055 u60 60) u124 124),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z5521,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,Z6220,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,Z6280,(R u1 Z15 1)⟩,⟨Z722,Z4327,Z7363,Z722⟩,⟨(R u29 Z1475 29),(R Z5086 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z5567 u112 112),Z2382,Z2382⟩⟩,⟨⟨(R Z163 u8 8),Z3645,Z6528,(R Z163 u8 8)⟩,⟨Z984,(R Z4540 u120 120),Z7642,Z984⟩,⟨(R u16 Z1618 16),(R Z5186 u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2579 49),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3877,Z6708,(R u104 (R u72 Z398 72) 104)⟩,⟨Z1155,Z4730,Z7824,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5301,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2844,(R (R Z5861 u60 60) u124 124),Z2844,Z2844⟩⟩,⟨⟨Z555,Z4186,Z7085,Z555⟩,⟨Z1348,(R Z4993 u102 102),Z1348,Z1348⟩,⟨Z2235,(R Z5426 u112 112),Z2235,Z2235⟩,⟨Z3207,Z6094,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z6404,(R u65 Z34 65)⟩,⟨(R u16 Z790 16),Z4362,Z7511,(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R Z5110 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u40 40),(R Z5593 u112 112),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z6558,(R u65 Z227 65)⟩,⟨Z1028,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7679,Z1028⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨(R u113 Z2617 113),(R Z5739 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z4056,Z6819,Z475⟩,⟨Z1197,Z4919,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5327 u20 20),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2933 113),Z5958,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4214 u100 100),Z7138,(R u16 Z571 16)⟩,⟨Z1375,(R Z5015 u100 100),Z1375,Z1375⟩,⟨Z2260,Z5457,Z2260,Z2260⟩,⟨Z3263,Z6144,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z6448,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R (R Z4410 u60 60) u124 124),Z7551,(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z5643 u112 112) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3765,Z6596,(R u72 Z287 72)⟩,⟨(R u93 Z1070 93),(R Z4659 u120 120),Z7725,(R u93 Z1070 93)⟩,⟨Z1735,(R Z5242 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4095,Z6855,Z501⟩,⟨Z1232,(R (R Z4947 u20 20) u112 112),Z1232,Z1232⟩,⟨Z2160,(R (R (R Z5360 u20 20) u60 60) u124 124),Z2160,Z2160⟩,⟨Z3012,Z5996,Z3012,Z3012⟩⟩,⟨⟨Z594,(R (R Z4244 u60 60) u124 124),Z7251,Z594⟩,⟨Z1408,(R Z5043 u120 120),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R Z5494 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6192,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z6482,(R u1 Z103 1)⟩,⟨Z936,Z4487,Z7595,Z936⟩,⟨(R u29 Z1566 29),(R Z5159 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3826,Z6668,(R u72 Z334 72)⟩,⟨Z1133,(R Z4704 u112 112),Z7760,Z1133⟩,⟨(R u103 Z1810 103),(R (R Z5272 u100 100) u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R (R Z5814 u60 60) u102 102) u124 124),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z531,Z4138,Z6992,Z531⟩,⟨Z1315,Z4967,Z1315,Z1315⟩,⟨Z2189,(R (R Z5403 u20 20) u112 112),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6046,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4298 u20 20) u120 120),Z7328,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5059,Z1442,Z1442⟩,⟨(R u109 Z2328 109),(R Z5527 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z6232,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z6350,(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R Z4334 u102 102),Z7378,(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),Z5095,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3671,Z6536,(R (R Z167 u8 8) u20 20)⟩,⟨Z1016,Z4546,Z7647,Z1016⟩,⟨Z1628,(R (R Z5190 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u49 Z2589 49),(R (R Z5720 u102 102) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3881,Z6759,(R u1 Z420 1)⟩,⟨Z1167,(R Z4905 u20 20),Z7832,Z1167⟩,⟨(R Z1945 u40 40),(R Z5305 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2853,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2853,Z2853⟩⟩,⟨⟨Z559,(R Z4192 u20 20),Z7106,Z559⟩,⟨Z1354,(R (R Z4999 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2239,(R Z5434 u102 102),Z2239,Z2239⟩,⟨Z3216,Z6114,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z6414,(R u1 Z38 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4378,Z7521,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1501 29),(R Z5118 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z5602,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z247,Z3733,Z6568,Z247⟩,⟨Z1032,(R Z4595 u102 102),Z7685,Z1032⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5217 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5743 u112 112) u120 120),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z4066,Z6838,Z483⟩,⟨Z1201,Z4923,Z1201,Z1201⟩,⟨(R u45 Z2084 45),(R (R Z5335 u20 20) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,Z5966,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z576 16),Z4226,Z7156,(R u16 Z576 16)⟩,⟨Z1386,(R Z5022 u102 102),Z1386,Z1386⟩,⟨(R (R Z2290 u100 100) u112 112),Z5463,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3268,Z6154,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z6456,(R u65 Z70 65)⟩,⟨Z922,Z4443,Z7567,Z922⟩,⟨(R u93 Z1533 93),Z5141,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z3774,Z6634,Z314⟩,⟨(R u93 Z1083 93),Z4667,Z7732,(R u93 Z1083 93)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5247,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2734,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2734,Z2734⟩⟩,⟨⟨Z506,(R (R Z4110 u60 60) u124 124),Z6873,Z506⟩,⟨(R u72 Z1239 72),Z4954,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2173,(R (R Z5369 u20 20) u120 120),Z2173,Z2173⟩,⟨(R Z3023 u60 60),Z6006,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z601,Z4250,Z7272,Z601⟩,⟨Z1412,(R (R Z5047 u112 112) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z5502 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z6198,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z6492,(R u65 Z117 65)⟩,⟨(R Z960 u20 20),(R (R Z4504 u60 60) u124 124),Z7612,(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5164 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),(R Z5694 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3830,Z6678,(R u103 Z342 103)⟩,⟨Z1138,(R (R (R Z4710 u60 60) u120 120) u124 124),Z7765,Z1138⟩,⟨Z1822,(R (R Z5280 u102 102) u112 112),Z1822,Z1822⟩,⟨Z2796,(R Z5845 u112 112),Z2796,Z2796⟩⟩,⟨⟨Z539,Z4148,Z7002,Z539⟩,⟨Z1323,Z4972,Z1323,Z1323⟩,⟨Z2203,(R (R Z5410 u20 20) u112 112),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6062,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u20 20),Z7336,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,Z5067,Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R Z5532 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3355,Z6248,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z6260,(R u1 Z4 1)⟩,⟨(R u16 Z685 16),Z4313,Z7346,(R u16 Z685 16)⟩,⟨(R Z1462 u124 124),(R Z5073 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),Z5541,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3633,Z6508,(R u65 Z128 65)⟩,⟨Z970,(R Z4520 u102 102),Z7633,Z970⟩,⟨(R u93 Z1591 93),(R Z5178 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3861,Z6687,(R u72 Z382 72)⟩,⟨Z1144,(R Z4720 u120 120),Z7781,Z1144⟩,⟨Z1833,(R Z5293 u112 112),Z1833,Z1833⟩,⟨(R u103 Z2829 103),(R (R Z5851 u60 60) u124 124),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z545,(R Z4172 u112 112),Z7029,Z545⟩,⟨Z1335,Z4978,Z1335,Z1335⟩,⟨Z2217,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2217,Z2217⟩,⟨Z3180,Z6076,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,Z6368,(R u65 Z26 65)⟩,⟨(R u16 Z778 16),(R Z4351 u112 112),Z7383,(R u16 Z778 16)⟩,⟨(R u93 Z1490 93),Z5100,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R Z5579 u112 112),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3707,Z6546,(R u72 Z179 72)⟩,⟨Z1021,Z4551,Z7659,Z1021⟩,⟨Z1650,(R Z5197 u20 20),Z1650,Z1650⟩,⟨(R u113 Z2604 113),Z5732,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3886,Z6774,Z455⟩,⟨Z1180,(R Z4911 u100 100),Z7846,Z1180⟩,⟨(R Z1950 u40 40),(R (R Z5311 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2864 u40 40),(R Z5871 u120 120),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z564,Z4200,Z7128,Z564⟩,⟨Z1359,Z5005,Z1359,Z1359⟩,⟨Z2246,(R (R Z5440 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3242,Z6128,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z6430,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4388 u102 102),Z7527,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5125,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3758,Z6580,(R Z269 u8 8)⟩,⟨Z1037,(R (R Z4608 u102 102) u120 120),Z7694,Z1037⟩,⟨Z1712,(R Z5226 u102 102),Z1712,Z1712⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z5748 u120 120),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z491,Z4078,Z6844,Z491⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4932 u112 112),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2150,(R (R Z5342 u20 20) u100 100),Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z5982,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z581,(R Z4235 u112 112),Z7224,Z581⟩,⟨Z1395,(R Z5028 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R (R Z5476 u102 102) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3279,Z6172,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,Z6470,(R u1 Z90 1)⟩,⟨Z927,(R (R Z4460 u60 60) u124 124),Z7578,Z927⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z5657,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3799,Z6654,(R (R Z325 u8 8) u39 39)⟩,⟨Z1107,(R (R Z4694 u112 112) u120 120),Z7739,Z1107⟩,⟨(R Z1786 u39 39),Z5261,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2750,(R Z5800 u102 102),Z2750,Z2750⟩⟩,⟨⟨Z511,Z4123,Z6948,Z511⟩,⟨(R u29 Z1255 29),Z4960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R (R Z5380 u20 20) u100 100),Z2182,Z2182⟩,⟨Z3044,Z6016,Z3044,Z3044⟩⟩,⟨⟨(R Z612 u80 80),(R Z4260 u20 20),Z7285,(R Z612 u80 80)⟩,⟨Z1425,(R Z5052 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z5516 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z6212,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z6274,(R u1 Z11 1)⟩,⟨(R Z719 u80 80),Z4319,Z7356,(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5083 u20 20) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R Z5555 u102 102) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z141,Z3641,Z6516,Z141⟩,⟨Z980,(R Z4535 u112 112),Z7639,Z980⟩,⟨(R u93 Z1595 93),(R (R Z5183 u112 112) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),(R (R Z5705 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3874,Z6696,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1148,(R (R Z4726 u60 60) u124 124),Z7789,Z1148⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨(R u103 Z2833 103),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z550,(R (R Z4179 u60 60) u124 124),Z7055,Z550⟩,⟨Z1344,Z4990,Z1344,Z1344⟩,⟨Z2224,(R Z5422 u102 102),Z2224,Z2224⟩,⟨Z3195,Z6084,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z6386,(R u65 Z30 65)⟩,⟨(R u16 Z784 16),(R Z4356 u120 120),Z7494,(R u16 Z784 16)⟩,⟨(R u93 Z1494 93),(R Z5106 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2442 16),(R (R Z5585 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,Z6554,(R u1 Z195 1)⟩,⟨Z1025,(R (R Z4573 u100 100) u120 120),Z7671,Z1025⟩,⟨(R Z1656 u80 80),(R (R (R Z5205 u20 20) u60 60) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2614 113),Z5736,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4052,Z6808,Z465⟩,⟨Z1192,(R Z4916 u112 112),Z1192,Z1192⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5318 u20 20) u102 102),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u49 Z2895 49),Z5939,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,Z4210,Z7133,Z568⟩,⟨Z1368,(R (R Z5009 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2253,Z5448,Z2253,Z2253⟩,⟨Z3259,Z6134,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,Z6440,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R Z4406 u120 120),Z7534,(R Z904 u20 20)⟩,⟨(R u29 Z1510 29),(R Z5129 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z5633 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3762,Z6588,Z281⟩,⟨Z1041,(R Z4619 u102 102),Z7704,Z1041⟩,⟨Z1730,Z5236,Z1730,Z1730⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z5752,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z498,(R Z4087 u102 102),Z6849,Z498⟩,⟨Z1228,(R Z4941 u20 20),Z1228,Z1228⟩,⟨Z2157,(R Z5352 u20 20),Z2157,Z2157⟩,⟨Z2997,Z5990,Z2997,Z2997⟩⟩,⟨⟨Z585,(R Z4240 u120 120),Z7243,Z585⟩,⟨Z1402,Z5040,Z1402,Z1402⟩,⟨(R u45 Z2302 45),(R Z5489 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z6186,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z6476,(R u1 Z100 1)⟩,⟨Z932,(R Z4474 u100 100),Z7591,Z932⟩,⟨(R u29 Z1557 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z5662,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3818,Z6662,(R u72 Z331 72)⟩,⟨Z1117,(R (R (R Z4700 u60 60) u112 112) u124 124),Z7752,Z1117⟩,⟨(R Z1791 u39 39),(R (R Z5265 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z5809 u102 102) u112 112),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z519,Z4132,Z6981,Z519⟩,⟨Z1304,Z4964,Z1304,Z1304⟩,⟨Z2186,(R (R Z5389 u20 20) u102 102),Z2186,Z2186⟩,⟨(R Z3049 u124 124),Z6030,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4276 u20 20) u100 100),Z7320,(R Z617 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5056,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z5522 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z6224,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z6284,(R u1 Z18 1)⟩,⟨Z724,Z4328,Z7364,Z724⟩,⟨(R u29 Z1477 29),Z5089,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z5569 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3649,Z6532,(R (R Z164 u8 8) u20 20)⟩,⟨Z985,(R (R Z4542 u60 60) u124 124),Z7643,Z985⟩,⟨(R u16 Z1623 16),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2586 49),(R Z5716 u100 100),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3878,Z6712,(R (R u72 Z400 72) u80 80)⟩,⟨Z1158,Z4731,Z7825,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5302,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2847,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z2847,Z2847⟩⟩,⟨⟨Z556,Z4188,Z7088,Z556⟩,⟨Z1349,Z4996,Z1349,Z1349⟩,⟨Z2236,(R Z5427 u120 120),Z2236,Z2236⟩,⟨Z3208,Z6100,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z6408,Z35⟩,⟨(R u16 Z793 16),Z4364,Z7512,(R u16 Z793 16)⟩,⟨(R u93 Z1498 93),(R Z5111 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R (R Z5595 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z6560,(R u65 Z232 65)⟩,⟨Z1029,(R (R (R Z4580 u60 60) u100 100) u124 124),Z7680,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5211,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,(R (R Z5740 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨Z476,(R Z4060 u20 20),Z6824,Z476⟩,⟨Z1198,Z4920,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5328 u20 20),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2934 113),Z5960,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4218 u102 102),Z7139,(R u16 Z572 16)⟩,⟨Z1380,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1380,Z1380⟩,⟨(R Z2266 u60 60),Z5458,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3264,Z6146,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z6450,(R u65 Z67 65)⟩,⟨Z908,Z4427,Z7559,Z908⟩,⟨(R u93 Z1530 93),Z5137,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3767,Z6600,Z290⟩,⟨(R u93 Z1076 93),(R (R Z4662 u60 60) u124 124),Z7726,(R u93 Z1076 93)⟩,⟨Z1736,(R Z5243 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z4096,Z6863,Z502⟩,⟨(R u72 Z1233 72),(R (R Z4948 u20 20) u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2161,(R (R Z5363 u20 20) u100 100),Z2161,Z2161⟩,⟨Z3017,Z6001,Z3017,Z3017⟩⟩,⟨⟨Z595,Z4246,Z7258,Z595⟩,⟨Z1409,(R (R Z5044 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z5499 u112 112) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z6193,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z6484,(R u1 Z104 1)⟩,⟨(R Z957 u20 20),(R Z4494 u112 112),Z7596,(R Z957 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5160 u102 102) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3827,Z6672,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1134,(R Z4706 u112 112),Z7761,Z1134⟩,⟨(R Z1815 u100 100),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2785 u102 102),(R (R (R Z5815 u60 60) u102 102) u124 124),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z533,Z4143,Z6994,Z533⟩,⟨Z1316,Z4968,Z1316,Z1316⟩,⟨Z2197,(R (R (R Z5405 u20 20) u60 60) u124 124),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6050,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4300 u20 20) u120 120),Z7332,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,Z5060,Z1444,Z1444⟩,⟨Z2329,(R Z5528 u120 120),Z2329,Z2329⟩,⟨Z3351,Z6238,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z6354,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R Z4336 u102 102),Z7379,(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),Z5096,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5575,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3672,Z6541,(R u72 Z172 72)⟩,⟨Z1017,Z4547,Z7651,Z1017⟩,⟨Z1639,(R (R Z5191 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2590 49),(R (R Z5721 u102 102) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,Z3882,Z6766,Z429⟩,⟨Z1170,Z4906,Z7835,Z1170⟩,⟨(R Z1946 u40 40),(R Z5306 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2855,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2855,Z2855⟩⟩,⟨⟨Z560,Z4194,Z7111,Z560⟩,⟨Z1355,Z5000,Z1355,Z1355⟩,⟨Z2240,Z5436,Z2240,Z2240⟩,⟨Z3233,Z6118,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,Z6416,(R u1 Z39 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4380,Z7522,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1502 29),Z5120,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R Z5603 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z255,Z3735,Z6573,Z255⟩,⟨Z1033,(R (R Z4602 u102 102) u112 112),Z7686,Z1033⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5218 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2651 u20 20),(R (R (R Z5744 u60 60) u112 112) u124 124),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z485,Z4068,Z6839,Z485⟩,⟨Z1203,Z4924,Z1203,Z1203⟩,⟨(R u109 Z2110 109),(R (R Z5336 u20 20) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,Z5968,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z577 16),Z4227,Z7165,(R u16 Z577 16)⟩,⟨Z1388,(R Z5023 u102 102),Z1388,Z1388⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5464 u100 100) u102 102),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3272,Z6156,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,Z6458,(R u65 Z71 65)⟩,⟨Z923,(R Z4450 u112 112),Z7571,Z923⟩,⟨(R u93 Z1534 93),Z5142,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2520 113),(R (R Z5650 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3793,Z6636,(R Z321 u8 8)⟩,⟨Z1091,Z4671,Z7734,Z1091⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5249 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2742,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z507,(R (R Z4111 u60 60) u124 124),Z6875,Z507⟩,⟨(R u72 Z1241 72),Z4955,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2175,(R Z5371 u20 20),Z2175,Z2175⟩,⟨Z3037,Z6008,Z3037,Z3037⟩⟩,⟨⟨Z605,Z4252,Z7275,Z605⟩,⟨Z1413,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z6200,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,Z6494,(R u65 Z118 65)⟩,⟨Z962,Z4507,Z7614,Z962⟩,⟨(R u93 Z1581 93),Z5172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R (R Z5695 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3847,Z6680,(R u103 Z344 103)⟩,⟨Z1139,(R (R (R Z4711 u60 60) u120 120) u124 124),Z7767,Z1139⟩,⟨Z1826,(R (R Z5281 u102 102) u120 120),Z1826,Z1826⟩,⟨Z2805,(R Z5846 u112 112),Z2805,Z2805⟩⟩,⟨⟨Z541,(R Z4150 u100 100),Z7003,Z541⟩,⟨Z1327,Z4973,Z1327,Z1327⟩,⟨Z2209,(R (R Z5411 u20 20) u112 112),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6064,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4308 u20 20),Z7338,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,(R Z5068 u112 112),Z1451,Z1451⟩,⟨(R u45 Z2333 45),Z5535,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,Z6252,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,Z6268,(R u1 Z5 1)⟩,⟨(R u16 Z686 16),Z4314,Z7348,(R u16 Z686 16)⟩,⟨(R Z1463 u124 124),(R Z5074 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2338 45),(R Z5544 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3635,Z6510,(R u65 Z129 65)⟩,⟨Z971,Z4527,Z7634,Z971⟩,⟨(R u93 Z1592 93),(R Z5179 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R Z5700 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3866,Z6688,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1145,(R (R Z4722 u60 60) u124 124),Z7782,Z1145⟩,⟨Z1834,(R Z5294 u120 120),Z1834,Z1834⟩,⟨(R u103 Z2830 103),(R (R Z5853 u112 112) u120 120),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z546,(R Z4174 u120 120),Z7030,Z546⟩,⟨Z1336,(R Z4986 u112 112),Z1336,Z1336⟩,⟨Z2220,(R Z5417 u20 20),Z2220,Z2220⟩,⟨Z3181,Z6078,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,Z6374,(R u65 Z27 65)⟩,⟨(R u16 Z780 16),(R Z4352 u112 112),Z7390,(R u16 Z780 16)⟩,⟨(R u93 Z1491 93),Z5101,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5580 u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z181,Z3708,Z6548,Z181⟩,⟨Z1022,Z4552,Z7667,Z1022⟩,⟨(R Z1653 u80 80),(R Z5202 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),(R Z5733 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3902,Z6777,Z459⟩,⟨Z1181,(R Z4912 u102 102),Z7847,Z1181⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5313 u20 20),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2865 u40 40),(R (R Z5872 u60 60) u124 124),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z565,Z4202,Z7130,Z565⟩,⟨Z1360,Z5006,Z1360,Z1360⟩,⟨Z2247,Z5441,Z2247,Z2247⟩,⟨Z3245,Z6130,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,Z6432,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4402 u112 112),Z7530,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5126,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z5618 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3759,Z6582,(R Z270 u8 8)⟩,⟨Z1038,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7696,Z1038⟩,⟨Z1723,(R Z5230 u112 112),Z1723,Z1723⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z5749 u120 120),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z492,Z4079,Z6845,Z492⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4934 u60 60) u124 124),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2151,(R Z5345 u20 20),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z5984,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4236 u112 112),Z7228,(R u16 Z582 16)⟩,⟨Z1396,(R Z5037 u112 112),Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R (R Z5477 u102 102) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3280,Z6178,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,Z6472,(R u1 Z91 1)⟩,⟨Z929,Z4467,Z7587,Z929⟩,⟨(R u29 Z1554 29),Z5147,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z5658 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3800,Z6656,(R u72 Z328 72)⟩,⟨Z1108,(R (R Z4696 u112 112) u120 120),Z7740,Z1108⟩,⟨(R Z1787 u39 39),Z5262,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4124,Z6952,Z512⟩,⟨(R u93 Z1281 93),(R Z4961 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R (R Z5381 u20 20) u100 100),Z2183,Z2183⟩,⟨(R Z3046 u124 124),Z6020,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4270 u20 20),Z7291,(R Z613 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5053 u120 120),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z5517 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z6214,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z6276,(R u1 Z12 1)⟩,⟨(R Z720 u80 80),Z4323,Z7357,(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5084 u20 20) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z150,Z3642,Z6520,Z150⟩,⟨Z982,(R Z4536 u112 112),Z7640,Z982⟩,⟨Z1606,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2577 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3875,Z6700,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1151,(R (R Z4727 u60 60) u124 124),Z7790,Z1151⟩,⟨(R u45 Z1879 45),(R Z5298 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2835 u120 120),(R Z5858 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z551,(R (R Z4180 u60 60) u124 124),Z7056,Z551⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨Z2225,Z5424,Z2225,Z2225⟩,⟨Z3198,Z6086,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z6400,(R u65 Z31 65)⟩,⟨(R u16 Z787 16),(R (R Z4358 u60 60) u124 124),Z7501,(R u16 Z787 16)⟩,⟨(R u93 Z1495 93),Z5108,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2451 16),Z5586,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,Z6556,(R u65 Z221 65)⟩,⟨Z1026,(R (R Z4576 u100 100) u120 120),Z7672,Z1026⟩,⟨(R Z1657 u80 80),(R Z5206 u20 20),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2615 113),Z5737,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z4054,Z6809,Z471⟩,⟨Z1195,(R Z4917 u120 120),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5322 u20 20) u112 112),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2921 113),Z5954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z569,Z4211,Z7134,Z569⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨Z2255,(R Z5449 u112 112),Z2255,Z2255⟩,⟨Z3260,Z6136,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z6442,(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R Z4407 u120 120),Z7546,(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),Z5131,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R (R Z5635 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3763,Z6590,(R u72 Z284 72)⟩,⟨Z1042,(R Z4620 u102 102),Z7712,Z1042⟩,⟨Z1733,(R Z5238 u102 102),Z1733,Z1733⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z499,(R Z4088 u102 102),Z6850,Z499⟩,⟨Z1229,(R (R Z4942 u20 20) u100 100),Z1229,Z1229⟩,⟨Z2158,(R Z5357 u20 20),Z2158,Z2158⟩,⟨(R Z2998 u124 124),Z5992,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z589,(R (R Z4242 u60 60) u124 124),Z7248,Z589⟩,⟨Z1406,Z5041,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z5490 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6188,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z6478,(R u1 Z101 1)⟩,⟨Z933,(R Z4476 u100 100),Z7592,Z933⟩,⟨(R u29 Z1564 29),(R Z5156 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R Z5666 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3823,Z6664,(R u72 Z332 72)⟩,⟨Z1119,(R Z4702 u112 112),Z7758,Z1119⟩,⟨(R u103 Z1808 103),Z5266,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2782 u120 120),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z522,Z4134,Z6982,Z522⟩,⟨Z1307,Z4965,Z1307,Z1307⟩,⟨Z2187,(R (R Z5398 u20 20) u112 112),Z2187,Z2187⟩,⟨(R Z3050 u124 124),Z6034,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4278 u20 20) u102 102),Z7322,Z618⟩,⟨Z1440,(R Z5057 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z5523 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z6228,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z6288,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),(R Z4330 u100 100),Z7365,(R u16 Z729 16)⟩,⟨(R u29 Z1483 29),Z5091,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5570,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3651,Z6534,(R Z165 u20 20)⟩,⟨Z986,(R (R Z4543 u60 60) u124 124),Z7645,Z986⟩,⟨Z1624,(R Z5188 u120 120),Z1624,Z1624⟩,⟨(R u49 Z2587 49),(R Z5718 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3879,Z6738,Z406⟩,⟨Z1160,Z4732,Z7826,Z1160⟩,⟨(R u109 Z1917 109),(R (R Z5303 u112 112) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2849,(R (R Z5864 u112 112) u120 120),Z2849,Z2849⟩⟩,⟨⟨Z557,(R Z4190 u20 20),Z7097,Z557⟩,⟨Z1350,(R Z4997 u112 112),Z1350,Z1350⟩,⟨Z2237,(R (R Z5428 u60 60) u124 124),Z2237,Z2237⟩,⟨Z3209,Z6102,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z6410,(R u1 Z36 1)⟩,⟨(R u16 Z796 16),Z4367,Z7513,(R u16 Z796 16)⟩,⟨(R u93 Z1499 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),(R Z5599 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,Z6564,(R u65 Z233 65)⟩,⟨Z1030,(R Z4588 u100 100),Z7681,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,Z5741,Z2628,Z2628⟩⟩,⟨⟨Z478,Z4063,Z6828,Z478⟩,⟨Z1199,(R Z4921 u20 20),Z1199,Z1199⟩,⟨(R u103 Z2022 103),(R (R Z5330 u20 20) u100 100),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z5962,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,(R Z4219 u102 102),Z7152,Z573⟩,⟨Z1381,(R Z5019 u100 100),Z1381,Z1381⟩,⟨Z2272,(R Z5459 u112 112),Z2272,Z2272⟩,⟨Z3266,Z6148,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,Z6452,(R u65 Z68 65)⟩,⟨Z920,Z4428,Z7560,Z920⟩,⟨(R u93 Z1531 93),(R Z5138 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z5645 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3769,Z6630,(R Z298 u102 102)⟩,⟨(R u93 Z1077 93),(R (R Z4663 u60 60) u124 124),Z7729,(R u93 Z1077 93)⟩,⟨Z1737,(R (R Z5244 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2720 113),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,(R Z4102 u112 112),Z6864,Z503⟩,⟨(R u72 Z1235 72),(R (R (R Z4949 u20 20) u60 60) u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2162,(R Z5366 u20 20),Z2162,Z2162⟩,⟨Z3018,Z6002,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4247,Z7259,Z599⟩,⟨Z1410,Z5045,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6194,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z6486,(R u65 Z115 65)⟩,⟨(R Z958 u20 20),(R Z4495 u112 112),Z7598,(R Z958 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5161 u102 102) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3828,Z6674,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1135,(R Z4707 u112 112),Z7762,Z1135⟩,⟨Z1820,(R Z5278 u102 102),Z1820,Z1820⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z5840 u60 60) u124 124),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z534,Z4146,Z6995,Z534⟩,⟨Z1321,(R Z4969 u100 100),Z1321,Z1321⟩,⟨Z2198,(R (R (R Z5408 u20 20) u112 112) u120 120),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6054,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4302 u20 20) u60 60) u124 124),Z7333,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5062,Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z6244,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z6358,(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4343,Z7380,(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5097 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z5576,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3674,Z6542,(R u72 Z173 72)⟩,⟨Z1018,Z4548,Z7653,Z1018⟩,⟨Z1641,Z5192,Z1641,Z1641⟩,⟨(R u49 Z2591 49),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z6769,(R u65 Z434 65)⟩,⟨Z1172,Z4907,Z7836,Z1172⟩,⟨(R Z1947 u40 40),(R (R (R Z5307 u60 60) u120 120) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2858,(R Z5868 u112 112),Z2858,Z2858⟩⟩,⟨⟨Z561,Z4195,Z7117,Z561⟩,⟨Z1356,Z5001,Z1356,Z1356⟩,⟨Z2241,Z5437,Z2241,Z2241⟩,⟨Z3234,Z6120,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z6424,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4384 u100 100),Z7524,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5122 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R Z5604 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3737,Z6574,Z256⟩,⟨Z1034,(R (R Z4603 u102 102) u112 112),Z7688,Z1034⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5745 u112 112),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z486,Z4070,Z6841,Z486⟩,⟨Z1205,Z4926,Z1205,Z1205⟩,⟨(R u109 Z2116 109),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z5974,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z578 16),Z4231,Z7166,(R u16 Z578 16)⟩,⟨Z1389,(R (R Z5025 u102 102) u120 120),Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5466 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3273,Z6164,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z87,Z3570,Z6460,Z87⟩,⟨Z924,(R Z4451 u112 112),Z7575,Z924⟩,⟨(R u93 Z1535 93),(R Z5143 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R (R Z5651 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3794,Z6640,(R (R Z322 u8 8) u39 39)⟩,⟨Z1095,(R (R Z4683 u60 60) u124 124),Z7735,Z1095⟩,⟨(R Z1762 u100 100),(R Z5253 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2743,(R (R Z5797 u102 102) u112 112),Z2743,Z2743⟩⟩,⟨⟨Z508,(R (R Z4112 u60 60) u124 124),Z6876,Z508⟩,⟨(R u72 Z1244 72),(R Z4956 u100 100),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2176,(R (R Z5376 u20 20) u100 100),Z2176,Z2176⟩,⟨Z3038,Z6010,Z3038,Z3038⟩⟩,⟨⟨Z606,(R Z4254 u20 20),Z7278,Z606⟩,⟨Z1414,(R Z5049 u112 112),Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z5504 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z6206,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z6496,(R u65 Z125 65)⟩,⟨Z967,(R Z4516 u100 100),Z7625,Z967⟩,⟨(R u93 Z1582 93),(R Z5173 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z5696,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3849,Z6682,(R u103 Z345 103)⟩,⟨Z1140,(R (R (R Z4712 u60 60) u120 120) u124 124),Z7776,Z1140⟩,⟨Z1827,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1827,Z1827⟩,⟨(R Z2810 u39 39),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,(R Z4156 u102 102),Z7016,Z542⟩,⟨Z1329,(R Z4974 u112 112),Z1329,Z1329⟩,⟨Z2210,(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),Z2210,Z2210⟩,⟨Z3158,Z6066,Z3158,Z3158⟩⟩,⟨⟨Z671,(R Z4310 u20 20),Z7339,Z671⟩,⟨Z1453,(R Z5069 u120 120),Z1453,Z1453⟩,⟨(R u45 Z2334 45),Z5536,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,Z6254,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z6270,(R u1 Z8 1)⟩,⟨Z696,Z4315,Z7353,Z696⟩,⟨(R Z1464 u124 124),(R Z5077 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2339 45),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3637,Z6512,(R u65 Z130 65)⟩,⟨Z972,Z4528,Z7637,Z972⟩,⟨(R u93 Z1593 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2574,(R Z5701 u112 112),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z385 72),Z3868,Z6692,(R u72 Z385 72)⟩,⟨Z1146,(R (R Z4723 u60 60) u124 124),Z7786,Z1146⟩,⟨Z1838,(R (R Z5295 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2831,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2831,Z2831⟩⟩,⟨⟨Z547,(R Z4176 u120 120),Z7043,Z547⟩,⟨Z1337,(R Z4987 u120 120),Z1337,Z1337⟩,⟨Z2222,Z5418,Z2222,Z2222⟩,⟨Z3182,Z6080,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,Z6378,(R u65 Z28 65)⟩,⟨(R u16 Z781 16),(R Z4354 u120 120),Z7391,(R u16 Z781 16)⟩,⟨(R u93 Z1492 93),Z5103,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3710,Z6550,(R u72 Z184 72)⟩,⟨Z1023,(R (R Z4556 u100 100) u102 102),Z7668,Z1023⟩,⟨Z1654,(R (R Z5203 u20 20) u112 112),Z1654,Z1654⟩,⟨(R u113 Z2612 113),(R Z5734 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z460,(R Z3935 u100 100),Z6796,Z460⟩,⟨Z1187,Z4914,Z7850,Z1187⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5316 u20 20),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2866 u40 40),Z5907,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u16 Z566 16),Z4203,Z7131,(R u16 Z566 16)⟩,⟨Z1362,(R Z5007 u112 112),Z1362,Z1362⟩,⟨Z2249,Z5442,Z2249,Z2249⟩,⟨Z3246,Z6131,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,Z6434,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4403 u112 112),Z7532,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5127,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R Z5620 u102 102) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3760,Z6584,(R u72 Z275 72)⟩,⟨Z1039,(R Z4615 u102 102),Z7698,Z1039⟩,⟨Z1725,(R Z5231 u120 120),Z1725,Z1725⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z5750 u60 60) u124 124),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z496,Z4080,Z6846,Z496⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4937 u20 20),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2152,(R (R Z5347 u20 20) u112 112),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z5986,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4238 u120 120),Z7233,(R u16 Z583 16)⟩,⟨Z1400,(R Z5038 u120 120),Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3284,Z6182,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z6474,(R u1 Z92 1)⟩,⟨Z930,Z4470,Z7588,Z930⟩,⟨(R u29 Z1555 29),(R Z5150 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3813,Z6658,(R u72 Z329 72)⟩,⟨Z1111,(R (R (R Z4698 u60 60) u112 112) u124 124),Z7748,Z1111⟩,⟨(R Z1788 u39 39),(R Z5263 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2757,(R (R (R Z5807 u102 102) u112 112) u120 120),Z2757,Z2757⟩⟩,⟨⟨Z513,(R Z4126 u20 20),Z6971,Z513⟩,⟨(R u93 Z1286 93),(R Z4962 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R (R (R Z5385 u20 20) u102 102) u112 112),Z2184,Z2184⟩,⟨(R Z3047 u124 124),Z6024,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4272 u20 20),Z7310,(R Z614 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5054 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z6218,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3403,Z6278,(R u1 Z13 1)⟩,⟨(R Z721 u80 80),Z4326,Z7360,(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5558 u102 102),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3644,Z6524,(R (R Z162 u8 8) u20 20)⟩,⟨Z983,(R Z4538 u120 120),Z7641,Z983⟩,⟨(R u16 Z1612 16),(R Z5185 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2578 49),(R Z5711 u100 100),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3876,Z6704,(R u104 (R u72 Z395 72) 104)⟩,⟨Z1154,(R (R Z4728 u60 60) u124 124),Z7818,Z1154⟩,⟨(R u45 Z1880 45),(R (R Z5300 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2841,(R (R Z5860 u60 60) u124 124),Z2841,Z2841⟩⟩,⟨⟨Z554,Z4184,Z7064,Z554⟩,⟨Z1347,(R Z4992 u100 100),Z1347,Z1347⟩,⟨Z2230,Z5425,Z2230,Z2230⟩,⟨Z3206,Z6090,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z6402,(R u65 Z32 65)⟩,⟨(R u16 Z789 16),(R (R Z4360 u60 60) u124 124),Z7505,(R u16 Z789 16)⟩,⟨(R u93 Z1496 93),Z5109,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2454 16),Z5592,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,Z6557,(R u65 Z226 65)⟩,⟨Z1027,(R (R (R Z4578 u60 60) u100 100) u124 124),Z7678,Z1027⟩,⟨(R Z1658 u80 80),Z5208,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2616 113),(R Z5738 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z4055,Z6813,Z472⟩,⟨Z1196,(R (R Z4918 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5323 u20 20) u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2928 113),Z5956,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4212,Z7136,(R u16 Z570 16)⟩,⟨Z1370,Z5011,Z1370,Z1370⟩,⟨Z2257,(R (R Z5451 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3261,Z6142,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z6444,(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R Z4408 u120 120),Z7547,(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),(R Z5133 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3764,Z6592,(R u72 Z285 72)⟩,⟨(R u29 Z1044 29),(R Z4655 u112 112),Z7718,(R u29 Z1044 29)⟩,⟨Z1734,Z5241,Z1734,Z1734⟩,⟨(R u49 Z2682 49),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z4094,Z6851,Z500⟩,⟨(R u72 Z1230 72),(R (R Z4943 u20 20) u102 102),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2159,(R (R Z5358 u20 20) u112 112),Z2159,Z2159⟩,⟨Z2999,Z5994,Z2999,Z2999⟩⟩,⟨⟨Z593,(R (R Z4243 u60 60) u124 124),Z7250,Z593⟩,⟨Z1407,(R Z5042 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2305 45),(R (R Z5491 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3313 u112 112) u124 124),Z6190,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,Z6480,(R u1 Z102 1)⟩,⟨Z934,(R Z4479 u102 102),Z7593,Z934⟩,⟨(R u29 Z1565 29),(R Z5158 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R Z5668 u100 100) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3825,Z6666,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1124,(R Z4703 u112 112),Z7759,Z1124⟩,⟨(R u103 Z1809 103),Z5267,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z5812 u102 102) u120 120),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z524,Z4136,Z6987,Z524⟩,⟨Z1309,Z4966,Z1309,Z1309⟩,⟨Z2188,(R (R (R Z5400 u20 20) u60 60) u124 124),Z2188,Z2188⟩,⟨Z3051,Z6038,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4294 u20 20) u112 112),Z7323,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5058,Z1441,Z1441⟩,⟨(R u109 Z2326 109),Z5526,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z6229,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z6292,(R u65 Z20 65)⟩,⟨Z750,(R Z4332 u100 100),Z7377,Z750⟩,⟨(R u93 Z1484 93),(R Z5093 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R Z5572 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3654,Z6535,(R (R Z166 u8 8) u20 20)⟩,⟨Z988,(R (R Z4544 u60 60) u124 124),Z7646,Z988⟩,⟨(R u16 Z1626 16),(R Z5189 u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2588 49),(R Z5719 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,Z6754,(R u1 Z408 1)⟩,⟨Z1165,Z4904,Z7831,Z1165⟩,⟨Z1943,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1943,Z1943⟩,⟨Z2851,(R (R Z5865 u112 112) u120 120),Z2851,Z2851⟩⟩,⟨⟨Z558,(R Z4191 u20 20),Z7100,Z558⟩,⟨Z1353,(R Z4998 u120 120),Z1353,Z1353⟩,⟨Z2238,(R Z5433 u100 100),Z2238,Z2238⟩,⟨Z3211,Z6106,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z6412,(R u1 Z37 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4368,Z7517,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z5601,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3729,Z6565,Z244⟩,⟨Z1031,(R Z4593 u102 102),Z7684,Z1031⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2649 u60 60),Z5742,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z481,Z4064,Z6834,Z481⟩,⟨Z1200,Z4922,Z1200,Z1200⟩,⟨(R u103 Z2029 103),(R (R Z5331 u20 20) u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,Z5964,Z2946,Z2946⟩⟩,⟨⟨Z574,(R Z4220 u102 102),Z7154,Z574⟩,⟨Z1383,(R Z5020 u100 100),Z1383,Z1383⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5461 u60 60) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3267,Z6150,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z6454,(R u65 Z69 65)⟩,⟨Z921,(R Z4435 u102 102),Z7565,Z921⟩,⟨(R u93 Z1532 93),(R Z5139 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R Z5646 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3773,Z6632,Z300⟩,⟨(R u93 Z1082 93),(R (R Z4664 u60 60) u124 124),Z7731,(R u93 Z1082 93)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5245,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2731,(R (R Z5785 u100 100) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z504,(R Z4104 u112 112),Z6869,Z504⟩,⟨Z1238,Z4953,Z1238,Z1238⟩,⟨Z2166,(R (R Z5368 u20 20) u112 112),Z2166,Z2166⟩,⟨Z3019,Z6004,Z3019,Z3019⟩⟩,⟨⟨Z600,Z4248,Z7260,Z600⟩,⟨Z1411,Z5046,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z5501 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z6196,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z6488,(R u65 Z116 65)⟩,⟨(R Z959 u20 20),(R (R Z4502 u60 60) u124 124),Z7599,(R Z959 u20 20)⟩,⟨(R u29 Z1569 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),(R Z5693 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3829,Z6676,(R u103 Z341 103)⟩,⟨Z1137,(R Z4708 u112 112),Z7763,Z1137⟩,⟨Z1821,(R Z5279 u102 102),Z1821,Z1821⟩,⟨Z2787,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4147,Z6996,Z536⟩,⟨Z1322,(R Z4970 u102 102),Z1322,Z1322⟩,⟨Z2199,(R (R (R (R Z5409 u20 20) u60 60) u112 112) u124 124),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6058,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4304 u20 20) u60 60) u124 124),Z7334,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R Z5064 u102 102),Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z5530,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,Z6246,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6362,(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4347,Z7381,(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5098 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5577 u112 112) u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z175,Z3675,Z6543,Z175⟩,⟨Z1019,Z4549,Z7654,Z1019⟩,⟨Z1645,(R Z5193 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2602 113),(R Z5723 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z6770,(R u65 Z440 65)⟩,⟨Z1175,Z4909,Z7844,Z1175⟩,⟨(R Z1948 u40 40),(R Z5308 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2861 u40 40),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z562,Z4196,Z7118,Z562⟩,⟨Z1357,(R Z5002 u100 100),Z1357,Z1357⟩,⟨Z2242,(R Z5438 u112 112),Z2242,Z2242⟩,⟨Z3235,Z6122,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z6426,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4385 u102 102),Z7525,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5123 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R (R Z5605 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3738,Z6576,Z267⟩,⟨Z1035,(R (R Z4604 u102 102) u112 112),Z7690,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5220,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z5746 u112 112),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z488,Z4071,Z6842,Z488⟩,⟨Z1210,(R Z4928 u102 102),Z1210,Z1210⟩,⟨(R u109 Z2122 109),(R Z5340 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z5978,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z579,Z4232,Z7169,Z579⟩,⟨Z1391,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1391,Z1391⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z5470 u60 60) u100 100) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3274,Z6168,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z6466,Z88⟩,⟨Z925,(R (R Z4458 u60 60) u124 124),Z7576,Z925⟩,⟨(R u93 Z1536 93),(R Z5144 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,(R Z5654 u102 102),Z2522,Z2522⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3795,Z6648,(R (R Z323 u8 8) u39 39)⟩,⟨Z1096,(R (R Z4684 u60 60) u124 124),Z7736,Z1096⟩,⟨(R Z1763 u102 102),(R (R Z5255 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2748,(R (R Z5798 u102 102) u120 120),Z2748,Z2748⟩⟩,⟨⟨Z509,Z4114,Z6877,Z509⟩,⟨(R Z1249 u120 120),(R Z4957 u102 102),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2177,(R (R (R Z5378 u20 20) u100 100) u120 120),Z2177,Z2177⟩,⟨Z3042,Z6012,Z3042,Z3042⟩⟩,⟨⟨Z607,(R Z4256 u20 20),Z7280,Z607⟩,⟨Z1416,(R Z5050 u112 112),Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z6208,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z6498,(R u65 Z126 65)⟩,⟨Z968,(R Z4518 u102 102),Z7626,Z968⟩,⟨(R u93 Z1583 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z5697,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3854,Z6684,(R u103 Z346 103)⟩,⟨Z1142,(R Z4714 u120 120),Z7777,Z1142⟩,⟨Z1828,(R Z5283 u102 102),Z1828,Z1828⟩,⟨(R u103 Z2827 103),(R Z5848 u120 120),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z543,(R Z4170 u112 112),Z7017,Z543⟩,⟨Z1330,(R (R Z4976 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2211,(R (R Z5413 u20 20) u120 120),Z2211,Z2211⟩,⟨Z3169,Z6068,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z682 16),(R Z4311 u20 20),Z7340,(R u16 Z682 16)⟩,⟨Z1456,(R (R Z5070 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2335 45),(R Z5537 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,Z6256,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37556 ok37556)
