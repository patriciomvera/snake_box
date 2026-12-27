import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s37854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130857454665904) (lf 7674728321559367811092) (lf 57349)) (node (lf 119307280490633) (lf 819734301515366416) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 7526983234382605828120) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11208417415) (lf 15839494332) (lf 130855037943876) (lf 11208417415)) (node (lf 3288653833) (lf 954852741804097566) (lf 3288653833) (lf 3288653833)) (node (lf 12953575599) (lf 6715425577628246376478) (lf 12953575599) (lf 12953575599)) (node (lf 14564384921) (lf 114359612211280) (lf 14564384921) (lf 14564384921))) (node (node (lf 9731956875) (lf 3457321) (lf 828753599491670054) (lf 9731956875)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 828737106817253384) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117108257235091) (lf 3342681) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 7822104113566684741648) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 7896107289032050409536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 7674728317161321299980) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1335431) (lf 1675403390463148084) (lf 7231862349700968775702) (lf 1335431)) (node (lf 1302559) (lf 1008885487811190800) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 7379481339386699038744) (lf 106115288703129) (lf 106115288703129)) (node (lf 9002984002601856041108) (lf 15570526312) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 684626317392527492) (lf 3350935) (lf 14496563288) (lf 684626317392527492)) (node (lf 10920940896786848202788) (lf 900814488306286627) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 869299194305118384) (lf 7896071241543333707806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643))) (node (node (lf 26939175854093) (lf 3408183) (lf 7969930285327948841008) (lf 26939175854093)) (node (lf 131403519221927) (lf 900825483422752832) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832447000599) (lf 3178857) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 7084324422609508073488) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730823) (lf 8265105231896812109908) (lf 16040730823) (lf 16040730823)) (node (lf 16040960235) (lf 91268994875406) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483200005) (lf 16443416757) (lf 11006902308) (lf 2483200005)) (node (lf 1368227) (lf 864774695634100248) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 8264961083723387158552) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 882796796832153638) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 3020005387) (lf 3244303) (lf 8560036937906308562980) (lf 3020005387)) (node (lf 8633859947400709554314) (lf 819750800632234030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 761933) (lf 130851011411976) (lf 761933) (lf 761933))) (node (node (lf 114910844559503) (lf 3195205) (lf 8560226106682844512324) (lf 114910844559503)) (node (lf 3288719405) (lf 954873077803057219) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 82472767504396) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171532435) (lf 3195253) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 7379508356586416799760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 1107970729612066824) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 7231799298206673846292) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1543577607) (lf 16577798329) (lf 129754184122416) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1008913529116033048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 6420241643651337650206) (lf 1581245) (lf 1581245)) (node (lf 53332287332425) (lf 1044936279022436408) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 774698310208405636) (lf 3391773) (lf 882795695508586532) (lf 774698310208405636)) (node (lf 97318390292645) (lf 864790095440904244) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7379562415175108132908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321375) (lf 7674593206973476683784) (lf 15101321375) (lf 15101321375))) (node (node (lf 12013707411) (lf 3457357) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 106114751766673) (lf 963886879429279828) (lf 106114751766673) (lf 106114751766673)) (node (lf 12175328511995280900106) (lf 7379562420672666271798) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1892455) (lf 6789140486433576091660) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346057) (lf 3473791) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 7527172381168909221904) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 792718756098211854) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 9933160468) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 548871) (lf 7852679219) (lf 972858891963138068) (lf 548871)) (node (lf 972878684850667668) (lf 900809545336029200) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726246480931749908) (lf 972862741730230294) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1677795333) (lf 1720445433782452286) (lf 114362497499206) (lf 1677795333)) (node (lf 7046750217) (lf 963857187447791646) (lf 7046750217) (lf 7046750217)) (node (lf 12819226783) (lf 7822230222052832739358) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 1108013062084804712) (lf 14564368585) (lf 14564368585))) (node (node (lf 10671497359) (lf 3440941) (lf 7969930279830390702118) (lf 10671497359)) (node (lf 61026184060943) (lf 900827140072210486) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 7896017207143898185774) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709958095056) (lf 8560172030501967134728) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117110136316053) (lf 3473755) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 6420178585559972954128) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 8265060184905422045248) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 7969930265536739541004) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1597579) (lf 16443662549) (lf 91270471270436) (lf 1597579)) (node (lf 10551960982613777367054) (lf 774708756306296856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864792845495992472) (lf 8264925054926368129048) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254355) (lf 1269888) (lf 65426915254355) (lf 65426915254355))) (node (node (lf 900803498022609030) (lf 3547567) (lf 15570305128) (lf 900803498022609030)) (node (lf 3154485291) (lf 918828887084392492) (lf 3154485291) (lf 3154485291)) (node (lf 106115624272048) (lf 7896107270340352737310) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827019) (lf 8559955857719852957704) (lf 1827019) (lf 1827019))) (node (node (lf 44533509398543) (lf 3440955) (lf 8707836077074692112432) (lf 44533509398543)) (node (lf 131403384971431) (lf 918841539252813888) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333745161) (lf 8265042160611307880494) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876163) (lf 1071931486695702536) (lf 1876163) (lf 1876163))) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 7895981161854204739600) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 698140414741495816) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613)))) (node (node (node (lf 10000343173) (lf 7986667575) (lf 114360350015526) (lf 10000343173)) (node (lf 3557138469) (lf 900809545872900120) (lf 3557138469) (lf 3557138469)) (node (lf 1466523) (lf 7896071238244798824472) (lf 1466523) (lf 1466523)) (node (lf 8191327264458147414166) (lf 1071947981182058534) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 5167521805) (lf 3522833) (lf 8560081973902582349860) (lf 5167521805)) (node (lf 24741897609229) (lf 878307492130979886) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045))) (node (node (lf 114910844559497) (lf 3342661) (lf 8707836088069808390212) (lf 114910844559497)) (node (lf 3288719377) (lf 1008916278633300040) (lf 3288719377) (lf 3288719377)) (node (lf 128106595131529) (lf 7896071253637961613364) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782210711) (lf 3211639) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796951) (lf 8264952072126085890064) (lf 31339772796951) (lf 31339772796951)) (node (lf 1513262256791027728) (lf 738675560435449868) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906676941) (lf 90169885884436) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2617368583) (lf 16443449529) (lf 107764488110136) (lf 2617368583)) (node (lf 100617059360903) (lf 878297595452440606) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438565960) (lf 972885282054144068) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 918828891447050372) (lf 3522845) (lf 8560262117887677497380) (lf 918828891447050372)) (node (lf 97318390243469) (lf 918833285130780707) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 8265006130714777223212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843297) (lf 747672313524437000) (lf 1843297) (lf 1843297))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 1008922871206674499) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1663115) (lf 8265006136212335362102) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 6494001588452941152268) (lf 7047274535) (lf 7047274535))) (node (node (lf 48932092846101) (lf 117660831105059) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669479) (lf 7822338300747308433424) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206673) (lf 1098963530759962638) (lf 15101206673) (lf 15101206673)) (node (lf 16040960177) (lf 9002749779680795328532) (lf 16040960177) (lf 16040960177))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443662547) (lf 107762206408726) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 918841536031588368) (lf 1302683) (lf 1302683)) (node (lf 3825639449) (lf 7379472332187444281368) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 11007123492) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 4899151881) (lf 3195139) (lf 135253218738246) (lf 4899151881)) (node (lf 3825508361) (lf 783720904101576748) (lf 3825508361) (lf 3825508361)) (node (lf 11806208975238779568176) (lf 7379517371482252951582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101272217) (lf 6493884492663606050824) (lf 15101272217) (lf 15101272217))) (node (node (lf 11745222795) (lf 3359023) (lf 8560262118987189125158) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 954863182198366262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745223) (lf 7527091332868290822190) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 8560181037701221892104) (lf 876645) (lf 876645))) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 7379409277394614468624) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629901) (lf 7822338331533634011208) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 9076734909961325903884) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1089541) (lf 2007269) (lf 108862657576996) (lf 1089541)) (node (lf 999903581552459926) (lf 783715955561054232) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516147) (lf 7527082313574408159256) (lf 516147) (lf 516147)) (node (lf 65426915254295) (lf 882795697320525860) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 5033287691) (lf 3260681) (lf 15972958318) (lf 5033287691)) (node (lf 7181033515) (lf 954857684640227372) (lf 7181033515) (lf 7181033515)) (node (lf 581699) (lf 7896161313535881281566) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131))) (node (node (lf 44533509398537) (lf 3350935) (lf 9076680890955053170744) (lf 44533509398537)) (node (lf 131403384938639) (lf 963875879145463872) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 7896161322331974303790) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 6051198665889813790732) (lf 1892547) (lf 1892547))) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 7084333429808762830864) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074081079438) (lf 792718755695558664) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1639370194860736556) (lf 6493992582353198022670) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 11074117765) (lf 16577781975) (lf 135251071254566) (lf 11074117765)) (node (lf 29140078338053) (lf 918841536568459288) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 7896107267041817853976) (lf 4362575925) (lf 4362575925)) (node (lf 9076798001593970114710) (lf 882802294390292528) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5167751181) (lf 3162391) (lf 8781478931584518651940) (lf 5167751181)) (node (lf 59927477723173) (lf 954858789453594670) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377215173) (lf 7896017206044386557996) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338135) (lf 7305649318299359805448) (lf 6510338135) (lf 6510338135))) (node (node (lf 936845489248256140) (lf 3260743) (lf 8707800060372300988486) (lf 936845489248256140)) (node (lf 35737416605713) (lf 954875276826345539) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107668906121) (lf 7896107282434980642868) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 118756651761676) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 7822239221555506102288) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 936833944040112140) (lf 14027432081) (lf 14027432081)) (node (lf 7449960495) (lf 107762072190996) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 4765048839) (lf 135256306548920) (lf 127555697705016) (lf 4765048839)) (node (lf 1035923583015338118) (lf 819741998096760862) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 532543) (lf 8264916051025648255006) (lf 532543) (lf 532543)) (node (lf 123709622509781) (lf 1107993270875504708) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 25840603766799) (lf 3473695) (lf 1044925282094219300) (lf 25840603766799)) (node (lf 130304812884133) (lf 954862082686615587) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430052551) (lf 8265042159511796252716) (lf 14430052551) (lf 14430052551)) (node (lf 70925010280529) (lf 7674638242969750470664) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3556974613) (lf 3539285) (lf 3556974613) (lf 3556974613)) (node (lf 7717953587) (lf 5829855753602429288464) (lf 7717953587) (lf 7717953587)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 6789194529629104635916) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560988180) (lf 774708755769425936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 8265096187314162008080) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309199059) (lf 747682760227078164) (lf 16309199059) (lf 16309199059)) (node (lf 15906709713) (lf 7231871355800711905300) (lf 15906709713) (lf 15906709713))))) (node (node (node (node (lf 1335429) (lf 1108019665060905138) (lf 130851950936086) (lf 1335429)) (node (lf 156136825323532) (lf 963849490866135056) (lf 156136825323532) (lf 156136825323532)) (node (lf 12416639157) (lf 8264916047727113371672) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 13154607172) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 84122371432581) (lf 3285391) (lf 135253889826896) (lf 84122371432581)) (node (lf 7046897713) (lf 864785690750451747) (lf 7046897713) (lf 7046897713)) (node (lf 11806492703664705568816) (lf 8264961087021922041886) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 761931) (lf 81372987424776) (lf 761931) (lf 761931))) (node (node (lf 11745353871) (lf 3375413) (lf 8560118009296671146032) (lf 11745353871)) (node (lf 97318524510375) (lf 1008906383028650038) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 843843) (lf 936823497874341896) (lf 843843) (lf 843843))) (node (node (lf 17044108140563) (lf 3514795) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025198314593337364) (lf 8264852992934283558928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 8265105225299742343240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908937) (lf 1044912087954685964) (lf 1908937) (lf 1908937)))) (node (node (node (lf 4630585349) (lf 16443547829) (lf 129753378816036) (lf 4630585349)) (node (lf 319523) (lf 878300893584719896) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 7084369463003828371480) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151126) (lf 1107975678689460260) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624270987) (lf 3244301) (lf 6494001601647080685604) (lf 13624270987)) (node (lf 15772000427) (lf 1008900880973979692) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 6715398563727063498796) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 108860778528776) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389090457605734408) (lf 3506497) (lf 7674737355146901635140) (lf 10035389090457605734408)) (node (lf 8781505959783715651726) (lf 1008913531800387648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 7305577262904345001996) (lf 1990851) (lf 1990851))) (node (node (lf 100615582834823) (lf 3260783) (lf 100615582834823) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 7895990169053459496976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 972862740790706184) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 8560027918612425900046) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 13221798021) (lf 16577896681) (lf 108863462883376) (lf 13221798021)) (node (lf 810742502000967812) (lf 963853888912908312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499765) (lf 8265060162915189489688) (lf 499765) (lf 499765)) (node (lf 48934106603545) (lf 1071953478740197424) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 95117487743109) (lf 3375385) (lf 7969876235535350530084) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 1008901980485607470) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377182341) (lf 7527091331768779194412) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 6494001586253917896712) (lf 6376054815) (lf 6376054815))) (node (node (lf 1543675923) (lf 3195211) (lf 1071965571556163654) (lf 1543675923)) (node (lf 11879702701) (lf 1008918477656555596) (lf 11879702701) (lf 11879702701)) (node (lf 8560262138234951729288) (lf 8265060178308352278580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901))) (node (node (lf 13745439023113) (lf 3359103) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 7527136352371890192400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843409) (lf 1107970729880502284) (lf 1843409) (lf 1843409)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355786375) (lf 15906611389) (lf 108864805060676) (lf 13355786375)) (node (lf 3825524773) (lf 900806791724818462) (lf 3825524773) (lf 3825524773)) (node (lf 4228243487) (lf 7527055295275178770462) (lf 4228243487) (lf 4228243487)) (node (lf 15101272279) (lf 972891879123910736) (lf 15101272279) (lf 15101272279))) (node (node (lf 9961448974183116652550) (lf 3326245) (lf 8560081975002093977638) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 963869282075697204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 7896161321232462676012) (lf 118210990497927) (lf 118210990497927)) (node (lf 12987084341976450695248) (lf 7231952413996934955016) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5704425477) (lf 3490135) (lf 5704425477) (lf 5704425477)) (node (lf 16308936883) (lf 6715299469142098378768) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 8265096208204882935862) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 878297594512916496) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 6641539518842936737816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1044920335634071572) (lf 1744981) (lf 1744981)) (node (lf 130857723298000) (lf 7231916391796985692180) (lf 130857723298000) (lf 130857723298000)))))) (node (node (node (node (node (lf 90117) (lf 129757943038128) (lf 8560226080294565445652) (lf 90117)) (node (lf 119309428007049) (lf 864780748316999696) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 7822131139562495524888) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 747682760361295894) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13355901063) (lf 134156258083004) (lf 134153572876356) (lf 13355901063)) (node (lf 7046832167) (lf 954849988058832926) (lf 7046832167) (lf 7046832167)) (node (lf 12953575583) (lf 7084360459103108497438) (lf 12953575583) (lf 12953575583)) (node (lf 123709622493385) (lf 1044953871208480856) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 87420906365063) (lf 3195179) (lf 7969876236634862157862) (lf 87420906365063)) (node (lf 61026184060971) (lf 864791194952532022) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453701) (lf 7379508373079091216430) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 7305793433487435923464) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 7895891089861657165840) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939107644646129676) (lf 8265042170506912530496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 7969876222341210996748) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597575) (lf 13724904574675183108148) (lf 8560027923010472411158) (lf 1597575)) (node (lf 34636696838159) (lf 1008913528579162128) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526453) (lf 7527055291976643887128) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 15838961772) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 130857453863016) (lf 7379382255801213173892)) (node (lf 10920940896786848202760) (lf 900814494413422636) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 869299194305118384) (lf 8265006123018195828766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635))) (node (node (lf 44531361898509) (lf 3424567) (lf 8560226095687728234544) (lf 44531361898509)) (node (lf 105015240155279) (lf 900827140743299136) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333810761) (lf 7527172397661583638574) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892581) (lf 972852294893371400) (lf 1892581) (lf 1892581))) (node (node (lf 30238650327059) (lf 3211625) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025331) (lf 7379472327789397770256) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027382927) (lf 698134917183275016) (lf 14027382927) (lf 14027382927)) (node (lf 15906726059) (lf 96766553096206) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630683653) (lf 2023543) (lf 96768163708966) (lf 4630683653)) (node (lf 1400995) (lf 864780748853870616) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 7379562404179991855128) (lf 1564843) (lf 1564843)) (node (lf 135804653068487) (lf 891803996086911014) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 5167489035) (lf 3326223) (lf 747687706687225892) (lf 5167489035)) (node (lf 1417261) (lf 878301994572759086) (lf 1417261) (lf 1417261)) (node (lf 97926681115943860034904130) (lf 7895990184446622285868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 134149546344456) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316510998665) (lf 3227973) (lf 8707800059272789360708) (lf 97316510998665)) (node (lf 35737416622125) (lf 954873085252239432) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 7379562419573154644020) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782145171) (lf 3228021) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 7527082309176361648144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513262256791060552) (lf 85221279006728) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1941709) (lf 7305586274501646270484) (lf 1941709) (lf 1941709)))) (node (node (node (lf 2617319431) (lf 16577667257) (lf 134152230699056) (lf 2617319431)) (node (lf 1368103) (lf 774708756708950046) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 6641602572536254922782) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332377) (lf 1107986673805738040) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 918813498284261508) (lf 3440925) (lf 7969885242734605287460) (lf 918813498284261508)) (node (lf 130304007577771) (lf 864790088998453300) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 7527136367765052981292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 7969741112153366380552) (lf 1827031) (lf 1827031))) (node (node (lf 14161191059) (lf 3539277) (lf 8707908156658962727000) (lf 14161191059)) (node (lf 12953460909) (lf 963886874261880899) (lf 12953460909) (lf 12953460909)) (node (lf 1679563) (lf 7527136373262611120182) (lf 1679563) (lf 1679563)) (node (lf 7449944167) (lf 7231862344203410636812) (lf 7449944167) (lf 7449944167))) (node (node (lf 48932092846103) (lf 3506559) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107957911) (lf 7822320286348798918672) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432081) (lf 882790748645785614) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 6493992585651732906004) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 155659) (lf 7986896979) (lf 90170020102166) (lf 155659)) (node (lf 7969822186296669536392) (lf 900827137522073616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 6641602569237720039448) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 1044920335768289302) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 1677860873) (lf 1720439936224313406) (lf 118760544075846) (lf 1677860873)) (node (lf 3825606693) (lf 963877533244899358) (lf 3825606693) (lf 3825606693)) (node (lf 864796144030826654) (lf 7896017198347805163550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 119311307448473) (lf 5460866824533992112136) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11745239183) (lf 3457325) (lf 8560226090190170095654) (lf 11745239183)) (node (lf 61026049810447) (lf 918834390481076278) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933703852103) (lf 8264952088618760306734) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958062288) (lf 882780302345797640) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 810731505810817156) (lf 3490139) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 6641539514444890226704) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323533) (lf 7896161332227578953792) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047258185) (lf 8560226075896518934540) (lf 7047258185) (lf 7047258185)))) (node (node (node (lf 1335443) (lf 16443662517) (lf 96768029491236) (lf 1335443)) (node (lf 105014031999119) (lf 774702703288090648) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 6715425574329711493144) (lf 516157) (lf 516157)) (node (lf 48934106587159) (lf 747687708499165220) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 900803498022609028) (lf 3178761) (lf 135255768875116) (lf 900803498022609028)) (node (lf 3020251147) (lf 918841537910636588) (lf 3020251147) (lf 3020251147)) (node (lf 106115490054320) (lf 7822338308443889827870) (lf 106115490054320) (lf 106115490054320)) (node (lf 1826971) (lf 9002677715489687502856) (lf 1826971) (lf 1826971))) (node (node (lf 26939175837705) (lf 3473723) (lf 972874285125926960) (lf 26939175837705)) (node (lf 131403384971407) (lf 954868685058244672) (lf 131403384971407) (lf 131403384971407)) (node (lf 99135754527527676485877828) (lf 7822338317239982850094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876131) (lf 1098953084459974664) (lf 1876131) (lf 1876131))) (node (node (lf 84023517546404981246148614) (lf 3244397) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 8264916043329066860560) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040648847) (lf 10402988040) (lf 16040648847) (lf 16040648847)) (node (lf 59930162339885) (lf 135249460641806) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 11074084997) (lf 13798700558169410289718) (lf 118758396592166) (lf 11074084997)) (node (lf 6778363941) (lf 900803493190197272) (lf 6778363941) (lf 6778363941)) (node (lf 1400987) (lf 8265006119719660945432) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571222) (lf 1107976778201088038) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 42334217707533) (lf 3178773) (lf 792723702961012772) (lf 42334217707533)) (node (lf 26941055082509) (lf 900827139535339566) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 7379508371979579588652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645))) (node (node (lf 792713258540826760) (lf 3162439) (lf 972885280242204740) (lf 792713258540826760)) (node (lf 35737416622097) (lf 1008916274136809539) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668971721) (lf 8265006135112823734324) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517))) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508531) (lf 7084369458605781860368) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 792718755963994124) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 91269397528596) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4764852231) (lf 15638143161) (lf 108863999754296) (lf 4764852231)) (node (lf 127005875364007) (lf 810737553727979550) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 12691760790363645214744) (lf 1044942876092203076) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 918828891648401540) (lf 3359007) (lf 972867688056160292) (lf 918828891648401540)) (node (lf 130304007577765) (lf 918833290969448500) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 7527172396562072010796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018385) (lf 6789194527430081380360) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008922877850550356) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 7527172402059630149686) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 6789149493632830849036) (lf 7986864231) (lf 7986864231))) (node (node (lf 48932092846089) (lf 734170311808974864) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669463) (lf 7896125277042280857616) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 698140415546802196) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 9076536755975767752724) (lf 16040927441) (lf 16040927441))))) (node (node (node (node (lf 1106053) (lf 16443662515) (lf 108861718052886) (lf 1106053)) (node (lf 1269907) (lf 954852740864573456) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 7527046284777389129752) (lf 4362543129) (lf 4362543129)) (node (lf 119311307415701) (lf 11141341222) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 13288603718) (lf 79791760533807327459983364)) (node (lf 7046897701) (lf 810742501865848876) (lf 7046897701) (lf 7046897701)) (node (lf 96718788228421268288241712) (lf 7527091324072197799966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14564270233) (lf 630578723212591112) (lf 14564270233) (lf 14564270233))) (node (node (lf 96217938911367) (lf 3457327) (lf 972868787567788070) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 954870335600754742) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933166964745) (lf 7822239238048180518958) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 891787501600555016) (lf 942181) (lf 942181))) (node (node (lf 954862087049461892) (lf 3408225) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 7526983229984559317008) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 8265060189303468556360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 936825696897597452) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 872488965) (lf 2007253) (lf 114360215797796) (lf 872488965)) (node (lf 999903581552459918) (lf 783709902542848024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516139) (lf 7822230218754297856024) (lf 516139) (lf 516139)) (node (lf 65426780905495) (lf 891802896575283236) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 5033517067) (lf 3326217) (lf 135256305746036) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 954870334929666092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 96766150443016) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 10035244958226898321416) (lf 3375425) (lf 7969930289725995352120) (lf 10035244958226898321416)) (node (lf 7010555477762724118670) (lf 963877535526600768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 8265096203806836424750) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 6493920523659648335884) (lf 1892515) (lf 1892515))) (node (node (lf 87421443301511) (lf 3162479) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 7379481334988652527632) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065159822) (lf 828747552714588168) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1639370194458083372) (lf 6789140487533087719438) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 13221601413) (lf 16577781943) (lf 11141120038) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 954852741401444376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 8265042148516679974936) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 891809493645049904) (lf 1777753) (lf 1777753))) (node (node (lf 81000834017446539126980612) (lf 3211543) (lf 9076626836764408348708) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 954870335063883822) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111478853765) (lf 8264952087519248678956) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 7969732104954111623176) (lf 794719) (lf 794719))) (node (node (lf 936845489248256136) (lf 3293511) (lf 936857582734803014) (lf 936845489248256136)) (node (lf 4362477585) (lf 954875284275494988) (lf 4362477585) (lf 4362477585)) (node (lf 8560262142083443769540) (lf 8265042163909842763828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258007) (lf 7896026197850478526480) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206729) (lf 972862741059141644) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 108861583835156) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 9597689991) (lf 1108019664322756792) (lf 130854232637496) (lf 9597689991)) (node (lf 1035927981061849222) (lf 878301993499017246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309039) (lf 6641611579735509680158) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 107762542444612) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 25840603750411) (lf 3490079) (lf 6789194543922755797030) (lf 25840603750411)) (node (lf 130303739076749) (lf 954862087988478004) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 7822338316140471222316) (lf 15503794375) (lf 15503794375)) (node (lf 106390194929471084095537232) (lf 7969786148149640167432) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5704458261) (lf 3359063) (lf 5704458261) (lf 5704458261)) (node (lf 92487031301390908245950482) (lf 6346364587667236257808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162629) (lf 7896125297933001785398) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 7674638245168773726220) (lf 16040927463) (lf 16040927463))) (node (node (lf 10330573028832560988168) (lf 774698305241579536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 8265105194513416765456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 792718756500865044) (lf 14295916691) (lf 14295916691)) (node (lf 15906709681) (lf 7674593213570546450452) (lf 15906709681) (lf 15906709681))))) (node (node (node (node (lf 1597573) (lf 2007157) (lf 134150485868566) (lf 1597573)) (node (lf 156136825651220) (lf 963877532305375248) (lf 156136825651220) (lf 156136825651220)) (node (lf 106115288719513) (lf 6641611576436974796824) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406084) (lf 13288824902) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110510650499205) (lf 3293443) (lf 13959692368) (lf 110510650499205)) (node (lf 7046832137) (lf 864785697394393132) (lf 7046832137) (lf 7046832137)) (node (lf 11806492703664571351088) (lf 7379562407478526738462) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 680011) (lf 6051198663690790535176) (lf 680011) (lf 680011))) (node (node (lf 6420178585566483398790) (lf 3391797) (lf 7969876242132420296752) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 1008906378532118582) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 843811) (lf 8560262102494514708488) (lf 843811) (lf 843811))) (node (node (lf 47830433718291) (lf 3539297) (lf 47830433718291) (lf 47830433718291)) (node (lf 93091568025196665124454420) (lf 6420241635954756255760) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 6493920524759159963662) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1409392645) (lf 16443416757) (lf 130852890460196) (lf 1409392645)) (node (lf 352291) (lf 819744752580083736) (lf 352291) (lf 352291)) (node (lf 1548467) (lf 7527091320773662916632) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 90170356400164) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13624500363) (lf 3293453) (lf 6789149506826970382372) (lf 13624500363)) (node (lf 11745452171) (lf 1008913530458210348) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 794717) (lf 114358336749576) (lf 794717) (lf 794717))) (node (node (lf 79724190736521) (lf 3522881) (lf 7969885260326791331908) (lf 79724190736521)) (node (lf 8781505959783715618958) (lf 918844280247222307) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502125705) (lf 7527091336166825705524) (lf 119310502125705) (lf 119310502125705)) (node (lf 8929278100447367282850) (lf 7674512144379207122956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118207768879239) (lf 3285391) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 8264925050528321617936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 1044920334828765192) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 6494001589552452780046) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 7231862348606289805445) (lf 16577896665) (lf 114361021104176) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 963877532842246168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 499757) (lf 7896161310237346398232) (lf 499757) (lf 499757)) (node (lf 53332287348809) (lf 1098975076504469552) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 112709673787525) (lf 3408153) (lf 8560172045895129923620) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 1008913530592428078) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 7822239236948668891180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778271) (lf 6789149491433807593480) (lf 778271) (lf 778271))) (node (node (lf 3422740499) (lf 3260747) (lf 1098987169320435782) (lf 3422740499)) (node (lf 106114751783057) (lf 1008918473160097859) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262142083443769480) (lf 7896161325630509187124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 9396289548) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759301653) (lf 3383707) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 7822284257551779889168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 698139315632504846) (lf 15101206673) (lf 15101206673)) (node (lf 1958119) (lf 130851816718356) (lf 1958119) (lf 1958119)))) (node (node (node (lf 10134610055) (lf 16376496348) (lf 114362363281476) (lf 10134610055)) (node (lf 2617548809) (lf 900806791725080606) (lf 2617548809) (lf 2617548809)) (node (lf 516143) (lf 7822203200455068467230) (lf 516143) (lf 516143)) (node (lf 123709622509721) (lf 1044949473161969744) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9961448981879765196806) (lf 3211559) (lf 792724802472640550) (lf 9961448981879765196806)) (node (lf 8707709976289488486540) (lf 963877534721294388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 8265096202707324796972) (lf 15503909063) (lf 15503909063)) (node (lf 12987084341976450662480) (lf 7305739390291907379208) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 5704687637) (lf 3539287) (lf 5704687637) (lf 5704687637)) (node (lf 12282388627) (lf 7084234350616960499728) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 7674674273965792755724) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280507017) (lf 810737552788455440) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 6715326495137909162008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1098963531162615828) (lf 64327403610181) (lf 64327403610181)) (node (lf 130857723297968) (lf 7674638249566820237332) (lf 130857723297968) (lf 130857723297968)))))) (node (node (node (node (node (lf 155653) (lf 1990771) (lf 8781623037976501747732) (lf 155653)) (node (lf 828746454143238280) (lf 864770297789153296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7895918115857467949080) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 792718756635082774) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 13356032135) (lf 8658018415) (lf 135253084520516) (lf 13356032135)) (node (lf 3825524745) (lf 954870333990141982) (lf 3825524745) (lf 3825524745)) (node (lf 12819292335) (lf 7379508364282998194206) (lf 12819292335) (lf 12819292335)) (node (lf 15101272277) (lf 1098997066737025112) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731956871) (lf 3375405) (lf 882796795020214310) (lf 9731956871)) (node (lf 26941189316623) (lf 864791188510081078) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 7527082325669036064814) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 7674728314962298044424) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 99516071190661) (lf 3391835) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 8264825971336519286800) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114897932) (lf 7822338327135587500096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1204363) (lf 1675403389523623988) (lf 792716006379618326) (lf 1204363)) (node (lf 1288081174635470870) (lf 711652308504789016) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12416622745) (lf 7822203197156533583896) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 15973179502) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 900799099506311300) (lf 3482023) (lf 134155988795496) (lf 900799099506311300)) (node (lf 10920940896786848186376) (lf 900827139401121836) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 106115624304824) (lf 7527172388865490616350) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810587) (lf 7674512142180183867400) (lf 1810587) (lf 1810587))) (node (node (lf 26939175854089) (lf 3359035) (lf 936845488106897456) (lf 26939175854089)) (node (lf 131403519221903) (lf 918839888039215168) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933703852041) (lf 7822320302841473335342) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925349) (lf 1044909888931430408) (lf 1925349) (lf 1925349))) (node (node (lf 47830836371475) (lf 3228009) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 7527046280379342618640) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 698136016694919176) (lf 16040730767) (lf 16040730767)) (node (lf 16040943787) (lf 101164599672846) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630814725) (lf 7986896983) (lf 101166210285606) (lf 4630814725)) (node (lf 1466531) (lf 864774695835664408) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 7527136356769936703512) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 972868789379727398) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42332338626565) (lf 3408145) (lf 6789194542823244169252) (lf 42332338626565)) (node (lf 26941055131685) (lf 864786796906020910) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 135249057988616) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697043081) (lf 3260741) (lf 936856483223175236) (lf 114908697043081)) (node (lf 26941189365777) (lf 963880277192015939) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107668906181) (lf 7527136372163099492404) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615985488007) (lf 3277173) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 7822230214356251344912) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 698139315498287116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941677) (lf 7674521155976508391444) (lf 1941677) (lf 1941677)))) (node (node (node (lf 4764803079) (lf 16443580633) (lf 135251742343216) (lf 4764803079)) (node (lf 3691372583) (lf 878296495940796446) (lf 3691372583) (lf 3691372583)) (node (lf 1548469) (lf 6715389548831227346974) (lf 1548469) (lf 1548469)) (node (lf 48933972287513) (lf 891820488761327684) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7527046280383705464964) (lf 3473693) (lf 8560181053094384680996) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 878307492533633076) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 7822284272944942678060) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111))) (node (node (lf 12013723795) (lf 3178833) (lf 1044953869396541528) (lf 12013723795)) (node (lf 11879686289) (lf 963886881576763476) (lf 11879686289) (lf 11879686289)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 8560027917512914272268) (lf 7986815079) (lf 7986815079))) (node (node (lf 31337759285257) (lf 3539327) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 7896107262643771342864) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 972862741193359374) (lf 15101206729) (lf 15101206729)) (node (lf 16040960233) (lf 6789140490831622602772) (lf 16040960233) (lf 16040960233))))) (node (node (node (node (lf 286739) (lf 7986896947) (lf 96767089967126) (lf 286739)) (node (lf 972878684850667656) (lf 918823943845543952) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 6715389545532692463640) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319301) (lf 1098963531296833558) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 40133852274697) (lf 8657838145) (lf 127556637229126) (lf 40133852274697)) (node (lf 3288637449) (lf 1008893184392585246) (lf 3288637449) (lf 3288637449)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 14564368537) (lf 76974940848136) (lf 14564368537) (lf 14564368537))) (node (node (lf 96217938911371) (lf 3506477) (lf 8707800042780114944038) (lf 96217938911371)) (node (lf 61026049777679) (lf 918841538581725238) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709823844560) (lf 7674737322161552801800) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 954846693886673028) (lf 3539291) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 6715326490739862650896) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 8265096213702441074752) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621353597059760200) (lf 8707800028486463782924) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1597587) (lf 16443662549) (lf 101166076067876) (lf 1597587)) (node (lf 855771350710796430) (lf 878296495538143256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 7084360455804573614104) (lf 499763) (lf 499763)) (node (lf 65426915254343) (lf 792723704772952100) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 1138699) (lf 3211529) (lf 15838740588) (lf 1138699)) (node (lf 7181017131) (lf 954857684640038947) (lf 7181017131) (lf 7181017131)) (node (lf 1597507) (lf 7896125284738862252062) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715))) (node (node (lf 44531361882121) (lf 3506491) (lf 1044931879163985968) (lf 44531361882121)) (node (lf 105015105872015) (lf 954868679756505152) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135164195684672269221896) (lf 7896125293534955274286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 87421443301523) (lf 3260781) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 6641611572038928285712) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 738675560167014408) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1639370194860933164) (lf 9530507278) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 13221568645) (lf 16577880279) (lf 127554489745446) (lf 13221568645)) (node (lf 3557072901) (lf 900827138058944536) (lf 3557072901) (lf 3557072901)) (node (lf 855787295240175770) (lf 7527172385566955733016) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076770979996205891734) (lf 91269868027942) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 3020005381) (lf 3227925) (lf 7969822192339821985828) (lf 3020005381)) (node (lf 59926672416805) (lf 918829992434565166) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 7527082324569524437036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810637) (lf 6789140484234552836104) (lf 1810637) (lf 1810637))) (node (node (lf 936828446616682632) (lf 3211591) (lf 7969930297422576746566) (lf 936828446616682632)) (node (lf 4362477613) (lf 1008916280780783688) (lf 4362477613) (lf 4362477613)) (node (lf 119311039013001) (lf 7527172400960118521908) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 108861046964236) (lf 6778560549) (lf 6778560549))) (node (node (lf 7895918115861830975622) (lf 3277175) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 7379517363785671557136) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 882790748511567884) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 96766955749396) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2617434119) (lf 135256306680024) (lf 114361557975096) (lf 2617434119)) (node (lf 819750800901554310) (lf 878300893987373086) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 12691792317210438467608) (lf 1071964473856475204) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1171471) (lf 3408159) (lf 8781695104366632828964) (lf 1171471)) (node (lf 130304007577741) (lf 918833285130903604) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 7822320301741961707564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555800657) (lf 7231916385199915925512) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3556941843) (lf 3391829) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 1008923970718318659) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 7674593209172499939340) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330428896601853558792) (lf 878285499884830736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 8265060158517142978576) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 10403086356) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 738671711339446292) (lf 16040927409) (lf 16040927409))))) (node (node (node (node (lf 1138821) (lf 16577880275) (lf 118757322850326) (lf 1138821)) (node (lf 1269899) (lf 954842291477438480) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 7822194189957278826520) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 11812429872) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 84122371432583) (lf 3227907) (lf 127557308317776) (lf 84122371432583)) (node (lf 7046733833) (lf 878300894926897196) (lf 7046733833) (lf 7046733833)) (node (lf 11806492703664705601592) (lf 7822239229252087496734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8265118743802991411352) (lf 78074452492296) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 10671480967) (lf 3506479) (lf 1044926381605847078) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 963870386754863158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 7969930263337716285448) (lf 827427) (lf 827427))) (node (node (lf 954862087250813060) (lf 3473761) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93089501971846011145191444) (lf 7822131135164449013776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 7896161336625625464904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908965) (lf 8560262104693537964044) (lf 1908965) (lf 1908965)))) (node (node (node (lf 1409359877) (lf 2007221) (lf 118758262374436) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 810737553325326360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 7896017195049270280216) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151174) (lf 972867689868099620) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9597722763) (lf 3178765) (lf 16375611508) (lf 9597722763)) (node (lf 11745468587) (lf 963864884028997667) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 8265105202209998159902) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 101164197019656) (lf 1810525) (lf 1810525))) (node (node (lf 10035389090457605750796) (lf 3408193) (lf 8560262128882793775160) (lf 10035389090457605750796)) (node (lf 8781505959783715651750) (lf 1008911880586788928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035271) (lf 8265105211006091182126) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891))) (node (node (lf 100615985504407) (lf 3211631) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702859460757) (lf 7527055287578597376016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978771065127054) (lf 882790748243132424) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941739) (lf 7231862345302922264590) (lf 1941739) (lf 1941739)))) (node (node (node (lf 11074183301) (lf 16577650871) (lf 101166881374256) (lf 11074183301)) (node (lf 99517413499013) (lf 954846689523949592) (lf 99517413499013) (lf 99517413499013)) (node (lf 532541) (lf 7822338305145354944536) (lf 532541) (lf 532541)) (node (lf 53332287348821) (lf 972874286937866288) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 95117487743115) (lf 3277079) (lf 828752499980042276) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 963877534318641198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377247941) (lf 7084369473998944649260) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338079) (lf 8560027915313891016712) (lf 6510338079) (lf 6510338079))) (node (node (lf 936845489248239752) (lf 3342663) (lf 972886379753832518) (lf 936845489248239752)) (node (lf 106114751783085) (lf 963882476215304227) (lf 106114751783085) (lf 106114751783085)) (node (lf 7969930299079227113608) (lf 7822338320538517733428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 8264961079325340647440) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712329) (lf 1044920335097200652) (lf 1712329) (lf 1712329)) (node (lf 1648378493627318318) (lf 114359142055956) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 10134560903) (lf 135255501242552) (lf 135252279214136) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 864777994370547742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 972886381565771846) (lf 14564384981) (lf 14564384981))) (node (node (lf 25840603750407) (lf 3522847) (lf 7674638259462424887334) (lf 25840603750407)) (node (lf 6936768500368374268044) (lf 954862082686738484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 7896125292435443646508) (lf 13490512007) (lf 13490512007)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 6420151563962208682000) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 7969786150348663422988) (lf 16577798375) (lf 16577798375))) (node (node (lf 10330573028832560971784) (lf 878296495001272336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 6346391613663047041048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 882790749048438804) (lf 16309215443) (lf 16309215443)) (node (lf 15906513073) (lf 8560036929110215540756) (lf 15906513073) (lf 15906513073))))) (node (node (node (node (lf 1138823) (lf 64329148440629) (lf 135249997512726) (lf 1138823)) (node (lf 156136825651212) (lf 1008885487810928656) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953526455) (lf 6715398552731947221016) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 13959913552) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370117) (lf 3318163) (lf 127557845188696) (lf 110511187370117)) (node (lf 7046897673) (lf 864785690951942188) (lf 7046897673) (lf 7046897673)) (node (lf 106115691389105) (lf 7527136360068471586846) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558297154291384394) (lf 6124985639985762959368) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 1187857) (lf 3424565) (lf 882802292578353200) (lf 1187857)) (node (lf 105015240155303) (lf 1008913531129298998) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745221) (lf 7822284274044454305838) (lf 57730333745221) (lf 57730333745221)) (node (lf 942187) (lf 8707836055084459556872) (lf 942187) (lf 942187))) (node (node (lf 30238650343447) (lf 3195235) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 6641602564839673528336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 666610818766503950) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 2483134469) (lf 16443547861) (lf 134151425392676) (lf 2483134469)) (node (lf 417827) (lf 819738699561877528) (lf 417827) (lf 417827)) (node (lf 1548459) (lf 7822239225953552613400) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 792724804284579878) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 7453250302387237781643) (lf 3162383) (lf 7231871364596804927524) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 810743593928343587) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 118756383326216) (lf 6241820749) (lf 6241820749))) (node (node (lf 97316511015049) (lf 3547567) (lf 891820486949388356) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 918844288233209928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 7822239241346715402292) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 7969660049559096819724) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 6715425569931664982032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 1071941932593037320) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941733) (lf 7674593210272011567118) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1105927) (lf 16577896633) (lf 118759067680816) (lf 1105927)) (node (lf 1026915284114751620) (lf 1008895936929988632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559221) (lf 8265096191712208519192) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348761) (lf 1107982275759226928) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112711552868493) (lf 3424537) (lf 8781532974780047196196) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 819754099167117364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 7896026213243641315372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 7231871349203642138632) (lf 15101321431) (lf 15101321431))) (node (node (lf 5570224147) (lf 3375437) (lf 8560262142076933308496) (lf 5570224147)) (node (lf 12953460911) (lf 1008918479804039244) (lf 12953460911) (lf 12953460911)) (node (lf 8560262142083443753096) (lf 8265096207105371308084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346069) (lf 3408255) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104703966975552176150) (lf 7896071233846752313360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1712273) (lf 10403037198) (lf 1712273) (lf 1712273)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208351879) (lf 16376496316) (lf 118760409858116) (lf 11208351879)) (node (lf 7046750245) (lf 900827138461597726) (lf 7046750245) (lf 7046750245)) (node (lf 516127) (lf 7895990176750040891422) (lf 516127) (lf 516127)) (node (lf 14564384969) (lf 1071971070926241872) (lf 14564384969) (lf 14564384969))) (node (node (lf 87420906365067) (lf 3227943) (lf 7231952430489609371686) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 1008905283517022260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 8265105209906579554348) (lf 14430036103) (lf 14430036103)) (node (lf 12987084341976316444752) (lf 7969822176946659196936) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 83418980840614172431630340) (lf 3211609) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 7379382255796850196496) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 7527172407557188288576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 828739305840508940) (lf 16040911047) (lf 16040911047))) (node (node (lf 119309428007063) (lf 810727102260609040) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 7084261376612771282968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 1107970730417373204) (lf 48933972254741) (lf 48933972254741)) (node (lf 1071986469257216176) (lf 8560117993903508357140) (lf 1071986469257216176) (lf 1071986469257216176)))))) (node (node (node (node (node (lf 90119) (lf 7986913395) (lf 9076770943156391444500) (lf 90119)) (node (lf 972861642219094152) (lf 878307490117713936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543159) (lf 8264852997332330070040) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 882790749182656534) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1122313) (lf 1720445434319323198) (lf 13154385988) (lf 1122313)) (node (lf 7046897703) (lf 963857187447529502) (lf 7046897703) (lf 7046897703)) (node (lf 12819292319) (lf 7527082316872943042590) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493337) (lf 118757658722392) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 96217938927759) (lf 3391789) (lf 891803994274971686) (lf 96217938927759)) (node (lf 61026184060967) (lf 900819991971561526) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 7822230230848925761582) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709958095064) (lf 7969876220142187741192) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117108257235077) (lf 3440987) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 6346391609265000529936) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 7896125303430559924288) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 891789700623810572) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1335435) (lf 2007283) (lf 972859991474765846) (lf 1335435)) (node (lf 1288081174635470862) (lf 878288798956634136) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953526425) (lf 7895990173451506008088) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 16510050422) (lf 1761367) (lf 1761367))) (node (node (lf 900803497552822404) (lf 3514795) (lf 135255500439656) (lf 900803497552822404)) (node (lf 1400875) (lf 918828892922937388) (lf 1400875) (lf 1400875)) (node (lf 106115624304816) (lf 7822320294045380313118) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827027) (lf 7969660047360073564168) (lf 1827027) (lf 1827027))) (node (node (lf 44531361898505) (lf 3391803) (lf 8560262124484747264048) (lf 44531361898505)) (node (lf 96218744414351) (lf 918839882200670272) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 7896107279136445759534) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 1062924287440945160) (lf 1990885) (lf 1990885))) (node (node (lf 30238650327047) (lf 3309929) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573477) (lf 7822194185559232315408) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 698139315229851656) (lf 13624729743) (lf 13624729743)) (node (lf 1071986469458493610) (lf 114358739402766) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 9463472261) (lf 7986798647) (lf 107763280150566) (lf 9463472261)) (node (lf 1351717) (lf 878307490654584856) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 7822284261949826400280) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 3020038157) (lf 3457297) (lf 7969786163542802956324) (lf 3020038157)) (node (lf 26941055131661) (lf 864786790463569966) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 6715425585324827770924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 9127854088) (lf 1843421) (lf 1843421))) (node (node (lf 114910844559501) (lf 3293509) (lf 8560262135479863541828) (lf 114910844559501)) (node (lf 4362477615) (lf 963880284506996808) (lf 4362477615) (lf 4362477615)) (node (lf 119310502109321) (lf 7822284277342989189172) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 96766418878476) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171532423) (lf 3309941) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772796967) (lf 7896017190651223769104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513254010118275088) (lf 10403020812) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15906480301) (lf 9076473705580984451092) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1543626759) (lf 16443580601) (lf 11812208688) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 783715955963707422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548461) (lf 7084324430306089467934) (lf 1548461) (lf 1548461)) (node (lf 53332287234073) (lf 936856485035114564) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 918828891648401546) (lf 3490077) (lf 891802894763343908) (lf 918828891648401546)) (node (lf 103915728511141) (lf 900818892459933748) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736550504451858498) (lf 7896071249239915102252) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1826975) (lf 9076545756577952743432) (lf 1826975) (lf 1826975))) (node (node (lf 14161207443) (lf 3211601) (lf 1098997064925085784) (lf 14161207443)) (node (lf 12953460881) (lf 1008922875703066708) (lf 12953460881) (lf 12953460881)) (node (lf 1925323) (lf 7896071254737473241142) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 9002749775282748817420) (lf 7047274567) (lf 7047274567))) (node (node (lf 48929945329673) (lf 107212047671312) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 8265042144118633463824) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 1044920335231418382) (lf 14027399313) (lf 14027399313)) (node (lf 16040960209) (lf 8781388850795878055956) (lf 16040960209) (lf 16040960209))))) (node (node (node (node (lf 548883) (lf 16577896691) (lf 101165136543766) (lf 548883)) (node (lf 972878684850651272) (lf 918813493921603600) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953542169) (lf 7084324427007554584600) (lf 35737953542169) (lf 35737953542169)) (node (lf 117112149942421) (lf 1107970730551590934) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 4899086345) (lf 3162371) (lf 134153707094086) (lf 4899086345)) (node (lf 7046832165) (lf 1008913529518686238) (lf 7046832165) (lf 7046832165)) (node (lf 70922862534705) (lf 7084369466302363254814) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101272265) (lf 6051162634893771505672) (lf 15101272265) (lf 15101272265))) (node (node (lf 10671480971) (lf 3522861) (lf 936839990548758566) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 954863187500105782) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 7379517380278345973806) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 7969885227341442498568) (lf 843877) (lf 843877))) (node (node (lf 954862087250813074) (lf 3318163) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 7084261372214724771856) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 8265105220901695832128) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908967) (lf 8781587004781436207116) (lf 1908967) (lf 1908967)))) (node (node (node (lf 7158066364012550996100) (lf 16443662517) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 783709901133471768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499755) (lf 7379508360984463310872) (lf 499755) (lf 499755)) (node (lf 48934106488855) (lf 828752501791981604) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1006739467) (lf 3227913) (lf 135255903092846) (lf 1006739467)) (node (lf 3154468875) (lf 954857689941966892) (lf 3154468875) (lf 3154468875)) (node (lf 565315) (lf 8265060166213724373022) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667))) (node (node (lf 44533509398541) (lf 3522875) (lf 7969876246530466807864) (lf 44533509398541)) (node (lf 131404458746023) (lf 954870336271843392) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485861384) (lf 8265060175009817395246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887))) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 6715398548333900709904) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 747682759421771784) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13429720636300764741676) (lf 6125057700878335901710) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 10000375941) (lf 16577880247) (lf 130853024677926) (lf 10000375941)) (node (lf 6778429477) (lf 918817891968114712) (lf 6778429477) (lf 6778429477)) (node (lf 1548349) (lf 7822320290746845429784) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 828759098861748272) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5167489029) (lf 3277077) (lf 8560118002699601379364) (lf 5167489029)) (node (lf 59926672416781) (lf 918841538044854318) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 7822230229749414133804) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911))) (node (node (lf 7674638247921714299016) (lf 3227975) (lf 8560226107782356140102) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 954875282128011340) (lf 3288702993) (lf 3288702993)) (node (lf 128107132035209) (lf 7822320306140008218676) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 114358605185036) (lf 15906709733) (lf 15906709733))) (node (node (lf 7896026205551489900690) (lf 3342711) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508503) (lf 7527091316375616405520) (lf 65424767508503) (lf 65424767508503)) (node (lf 1712333) (lf 891797947766325260) (lf 1712333) (lf 1712333)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764917767) (lf 135256306679992) (lf 118759604551736) (lf 4764917767)) (node (lf 1035927981531652258) (lf 819744752982736926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 12691792317210304249880) (lf 1098986071620747332) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 17043571204107) (lf 3440927) (lf 9076843009546522525732) (lf 17043571204107)) (node (lf 103915460010125) (lf 918841538447507508) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504384708614) (lf 7896107278036934131756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70925010313297) (lf 7305703361494888349704) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5704425491) (lf 3424597) (lf 5704425491) (lf 5704425491)) (node (lf 3557187603) (lf 1008923977362178134) (lf 3557187603) (lf 3557187603)) (node (lf 44535388921925) (lf 8265042165009354391606) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 747674512547692556) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330573011789929414664) (lf 878288798419763216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 7896161305839299887120) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 738675560972320788) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 6494001592850987663380) (lf 16040730801) (lf 16040730801))))) (node (node (node (node (lf 1204357) (lf 16577880243) (lf 127553416003606) (lf 1204357)) (node (lf 156134677839884) (lf 954870333050617872) (lf 156134677839884) (lf 156134677839884)) (node (lf 101717107974297) (lf 7895981166252251250712) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510330671253) (lf 12349300792) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110511187370119) (lf 3260675) (lf 129756331606096) (lf 110511187370119)) (node (lf 3825606665) (lf 819749701120606252) (lf 3825606665) (lf 3825606665)) (node (lf 11806492703664705601584) (lf 7896026205547059920926) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778333) (lf 6493893499862860808200) (lf 778333) (lf 778333))) (node (node (lf 11745222791) (lf 3277107) (lf 7969822198936891752496) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 963877534855512118) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933703852101) (lf 8264961095818015064110) (lf 48933703852101) (lf 48933703852101)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183))) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 7895918111459421437968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 8265096218100487585864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 972854493916626956) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2483101701) (lf 16443547861) (lf 127554355527716) (lf 2483101701)) (node (lf 303139) (lf 810731500307120152) (lf 303139) (lf 303139)) (node (lf 1414164371881738282) (lf 8264952076524132401176) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 103366625961301253300994070) (lf 1044925283906158628) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 11476787339) (lf 3195149) (lf 16509829238) (lf 11476787339)) (node (lf 11611234443) (lf 1008900885470511148) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 6641611587432091074604) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 107761266884616) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035389090457605750792) (lf 3473729) (lf 972878683172438072) (lf 10035389090457605750792)) (node (lf 8781442908838841073806) (lf 1008911876090257472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614601) (lf 7084369478396991160372) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315))) (node (node (lf 118208171548823) (lf 3244399) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 7822203192758487072784) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 936833943771676680) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906726093) (lf 7305649321597894688782) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13221666949) (lf 1112522164304265398) (lf 107763951239216) (lf 13221666949)) (node (lf 125906229502117) (lf 954870333587488792) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 7896125281440327368728) (lf 4094074925) (lf 4094074925)) (node (lf 48934106603593) (lf 1044931880975925296) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112709673787531) (lf 3326231) (lf 7305793448880598712356) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 1008901984982138926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289221) (lf 7379517379178834346028) (lf 117111747289221) (lf 117111747289221)) (node (lf 778327) (lf 738665114269679624) (lf 778327) (lf 778327))) (node (node (lf 1204243) (lf 3457353) (lf 1062958372301406278) (lf 1204243)) (node (lf 97318524526737) (lf 963882483530252364) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560226109437932765320) (lf 7896125296833490157620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 130851279847436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 7379562399781945344016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 1098963530625744908) (lf 14027399313) (lf 14027399313)) (node (lf 1958123) (lf 118757188632596) (lf 1958123) (lf 1958123)))) (node (node (node (lf 11208302727) (lf 134155989614776) (lf 12349079608) (lf 11208302727)) (node (lf 3288653861) (lf 878307491057238046) (lf 3288653861) (lf 3288653861)) (node (lf 516151) (lf 7379481342685233922078) (lf 516151) (lf 516151)) (node (lf 119311441764505) (lf 1044943975603830854) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9961376916589078724614) (lf 3309861) (lf 7969786164642314584102) (lf 9961376916589078724614)) (node (lf 8707709976289488486564) (lf 954870335466537012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 8265060173910305767468) (lf 127008023060679) (lf 127008023060679)) (node (lf 12987084341976450695256) (lf 792708309798223880) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 3556941829) (lf 3424599) (lf 3556941829) (lf 3556941829)) (node (lf 12148170899) (lf 6641512492847125954576) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 7896161326730020814902) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 8560081960708442816524) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122774184073) (lf 783715955024183312) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 6420178589958019465240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 972862741596012564) (lf 14430134419) (lf 14430134419)) (node (lf 15638077617) (lf 747678910594203668) (lf 15638077617) (lf 15638077617))))) (node (node (node (node (lf 1204359) (lf 64328208916533) (lf 10067378198) (lf 1204359)) (node (lf 1279072875734794252) (lf 1008895936393117712) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12416639129) (lf 7084333434206809341976) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 14496784472) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187435657) (lf 3326211) (lf 135254426697816) (lf 110511187435657)) (node (lf 10920724719606016802824) (lf 878307491996762156) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 106115557171377) (lf 7822284265248361283614) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3359031) (lf 891809491833110576) (lf 9346855575561)) (node (lf 97318524477583) (lf 900825489529700416) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 942147) (lf 8781623031379431981064) (lf 942147) (lf 942147))) (node (node (lf 47830836387863) (lf 3309923) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740197) (lf 6715389541134645952528) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415751) (lf 8265105227498765598796) (lf 14027415751) (lf 14027415751)) (node (lf 7449960523) (lf 90169483231246) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 4630618117) (lf 16443547829) (lf 135250937036836) (lf 4630618117)) (node (lf 1351843) (lf 878301993096364056) (lf 1351843) (lf 1351843)) (node (lf 1548443) (lf 7896026202248525037592) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 828753601303609382) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1155085) (lf 3211535) (lf 7969741127546529169444) (lf 1155085)) (node (lf 15771984011) (lf 810743601377476654) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 761941) (lf 127552476479496) (lf 761941) (lf 761941))) (node (node (lf 114908697059465) (lf 3178821) (lf 7969930296323065118788) (lf 114908697059465)) (node (lf 1450033) (lf 954873083104755784) (lf 1450033) (lf 1450033)) (node (lf 119311039013061) (lf 7896026217641687826484) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 8559955859918876213260) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 7084360451406527102992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 1098963530357309448) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 82473304375316) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1006706695) (lf 16577798361) (lf 127555160834096) (lf 1006706695)) (node (lf 1026919682161262724) (lf 1008889885857701912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559213) (lf 8265105198911463276568) (lf 12953559213) (lf 12953559213)) (node (lf 48934106505241) (lf 96767426166832) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112711552835717) (lf 3375389) (lf 9076680879959936892964) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 878301994975412276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 8264961094718503436332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 7305658325498614562824) (lf 1843423) (lf 1843423))) (node (node (lf 10134659219) (lf 3391821) (lf 972891877311971408) (lf 10134659219)) (node (lf 11879702673) (lf 963886874261880867) (lf 11879702673) (lf 11879702673)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 6493992581253686394892) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 3441023) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 738675560569667598) (lf 14027432137) (lf 14027432137)) (node (lf 1958063) (lf 135249863294996) (lf 1958063) (lf 1958063)))) (node (node (node (lf 13355835527) (lf 16376365244) (lf 127556503011396) (lf 13355835527)) (node (lf 3825606695) (lf 918841536971112478) (lf 3825606695) (lf 3825606695)) (node (lf 12953575607) (lf 8264925058224903012382) (lf 12953575607) (lf 12953575607)) (node (lf 119311441666201) (lf 1107999867945271376) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 96216999387275) (lf 3326247) (lf 8560118003799113007142) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 1008905279020490804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 6715425586424339398702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 8560117987306438590472) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 99516071190675) (lf 3277145) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 7526956208386795044880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827885064449117683724) (lf 7822320312737077985344) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 819744752043212816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 7379409281792660979736) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 10403102742) (lf 64327403610133) (lf 64327403610133)) (node (lf 130857723101360) (lf 7305793440084505690132) (lf 130857723101360) (lf 130857723101360)))))))
set_option maxRecDepth 524288 in
private def p37854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e4041864509fd002e00580f893931b4c8ed499d86fa2062006c76b0f36212c4e489cf13aa24c44ce88d70e4200340d549a993aa26a2955c5630d6516d692e85b18b621aa42da52a9809a1d44902868d014d4a9e3a48601104522f64e988bc936f272c4db52a5859e4a8e3a3857924914a86100929f8092029a930c75124c14a7608580a8a4c3184c930492593b6249421b529b82b207742fe804302f94a660f385ff0cd54a5e94b80928e1f1c3c2755297916624c44aa84e9896213a294ac241234d4a4e3408208a52321541fc462583ee029a310c6210d421892947c84f0e754a3644e8822930305642fe81ab0cd6235c4988980a517215432644e1896e1382944c4eb250f03e4460894ea4db1ab43548646928325044ea807124d94a1602185fd02b213240d5893f11a3274c46843ab879e212a1d0c3ab07421132941c5630b6549263cd87ae8a731ddc25c853924914a0618f91cca4ff1cc4399802ea4fb190435951d189721dd429c91d0a4f71db43ea52798eda13aa171c31b05c602dc160527780ca497a93ac931139d49ce4ea899d0e41251e1208272913b22744a35271a4ce1cea937d209012549b64a69212a4d70fa41395261896e4982934c8e111d9499e2b387a6a41348244a052658072480a930c05724c1498e3bc91d2a4c31514270525f89621dbc31684eca4bb0c848e6525b840602a292cc01300461d6c30884e0a4af46a44a6525585da163c0725203895e1d242fd84c88c9f12e429992028c9b1934353864ea4a719dc928c5ef0c95493e2fe84c8a49b1d6c3089204a30b12dc8c2524b83f601d405343fb8f0201e427f43f987f211041fd48c193962302924c63f09fd491e00b8013039523564dd88d48787154405443bf878610ec1df52458da611f44439243a2ee0892920c6e309e2191a8d3c085234d48fe0db86e50c9548f62ec923b8dbe1c220e9c0470142007407241cf83a6007c0e75239a47248ec81b829120e148ee14a829d205948e675f8eb505263aba91bce991d860e4c7575235847e014412c523388de1b548ef52318ac616ba917c15f031517962f2868f0e15242e4df890a817316d42d680b90235243e49e890ea45b1d7c130460f8c1e1aca915c0b501c148a6087802e9f1b032c7c65227890a0fca912c15f0399488e37186b282cf08440b386b284eb1e0c13a470d8d3e1a8c2d6470b8e1a1a7c385492f93ca10dc49e892ea4430f6c90fc9df124727444914233891208ca90ec0b501c5486e2f88818938327544e0521984860adc01752178902128290ac0210e75484e3b884eb896213aa908c4b100e213b24e2c9bb1389483e1ba844ca41b09043bf873aa4171dfc03b82708c17182c902520993aa22b2903d1ff12c9252e4a589d3115525be4e8896ea40b12dc2a39203809a138240ac73b102a1aca249c46d0925480622a8494898f12bc26344e78962139a8ffc9d31295417e82f91ff209a09dc81b51ff851e0a0c814505fa056417c13e9042a3fb1a943588594a3f701cc8fcc0790b5d47de5c18b7903522dc28fac0850b5d47ce25787410a32131a8f8c5630b2947be36f87049023204435951eda3da04bc0908fa6a3db3cb40948f4ea3d7210443f40eb82be0632073c0e7002a03aa8f4c5bf0269461e2439186a3bf477c37b51e78d9213342ca51e588ea067411251e38f32177c401482d907a20b439d51e18df2477e24b8585932e266449c4231842208c22bfc57f0d3216128eec6cb1066220a255c639114623ba0cac6cd1101063e0c78017032912a611f804b0eba0ebc12f40ab895610e425440a98156004c054489380ea02a226ec05709b9224600888931121476e37c91d99112475e4ec899091bb274446e51d58ea2136a8e9c24107ce09ca458d1b91161474631e84fea39f183430a86b2a39b09043bc8270a39702dc193811a92ff1b242cc4899913225fc33551c9896e08fc02c802e8b1b1d5c2c684da938f1b2435949b393a626ca44ec89d138d471e3af805909bd47164c7894691f3189c33548a1914223e205ec21501790c6618e8319089946e64dd897e915323d437c88a9133523ae8dc88eaa3871f3c19c51c18f0609ca8dfc24104e946f60af81caa377046419c51b993b626428dbc181030e00ba8dac6c90c3908ce3738211023208ca8d9c2410f0a09d28d8c7a905ad46be4a188b9939622e28d6c461094d46ae4a288cf9376233a4d5c9cb135546a64ea8940a34f1e14139497393b625ca4bcc8e11325241e4eb890692ef26644bc48a3914625da8d2c6cd0b35468e4a089d512f9468648e89d111c5467e4a089d51345467612182450899466e15a82faa333119c3e68882a32f09f481f518988d64622452c8a5118e04d28cac93511c3275c470416782ce08c28c9c399126a246e4eb891aa32312ec25e86b2a31f17b431c518d86ea462e15a8463089946261b683daa30f08440da8230a30b1d6c270518393ca124c49dc8a91275244e4df89129223276c488518182be00ba8bfc211046545f62f7861ea2f724cc8bcc9db11d545de4f188f3933223ca4ecc9db13b145d64ec89db126545ce23684550686125c0638939043a229e45388e6a2e3031c8b7c21d118b04d424dc8e113ae231224cc49b085612628b6c6bb08aa086a37ec6d508de089237dc6fd0d2e1bea8b5c40908d612628b4c5670b59) (ReplayFast.packedGroup 6 0x4bf2981c5fd17c54b8e97181ff20664ba498392cb21b626fc2d8930525f54b8e965930720664ba486d89bf0b624b8c981815126130c849055307a59626fc03c89bb260607fc97b5303a01640d403390371f9240bc7a19029127a056401d84af015e08e497650db939a01e44cf90db21b2146487452cb9f3e438c96592eb260e0804101924d20664ba42d887ed02a24c0a983d2cb21c64bf681992e925d626fc2d887ed02a24bea965d0e325964bf41008203249a16c481992e926064c1604a815113a64bda981c3bf178240b47e4839120794bf696592fd03fe40cc97490e3137e4bec04a81510b624c0c4e99028a60740c42589213129a4c0603482391f923d0c8058159007602bc44852fda0664ba496590e325ee01dc97e92ff93aa054297ec9bf25f72f9497cd031206a18bc80552f7a05246168168287206d186630c9184a597013403c84ff0e46138434689bf00f20fec97384ff0e46013426f85630b661a9c02684e109be1b24965929f25eb20cc30f52eb80f2267a871c04d25d61d44270868d21c601e486b9032a1c74bac026875109c21a3497590e320654bce3f685b0a5d740cc975807922e14bae81992eb22e14bc671986b2a5df235400852eb809a26fc81984ff07f61c8c27092eb04064b82975c68d2597082430c8872a5871b9c1174fb78aea131a387c70f098d26fe4df8fb700ea4b0c4cf92cb0092011c02692eb20653ede03a92c3133e4b2c024804d002e40cc4e681fb039a0744243917f0d4e1a7c370869510ca188a7dacfb70a063ed2976c88f127d26fe03a92cb002e26fa975c1fb01324b8c974cf9f02463d0a971cbe5231a4a14473861d17ce2f8c32a9034a5874b2c00b8075137e01d40fc92c3205923f647e82669ecb3d9428c8f62a1b7148c28b90daa5974b2c03a92e2a40f481c90952e78efa13fa7dccfb90a1a3eda972cfb90a323ed285ed0c10a3242f2903d2070b914b8e05381f920594b8681b852320694b7e16392dd870a225a96dc57523e54b6643b880f10e94b2e1ff80752066492c81a92c3133e16c486b88e70fda40ac82080ab0de2123c6c152c3a06e4b2c2d892c313a60a6481552d78de241021dac3b50c354b4601d85fd0aea1312966c75709bd4b2e4dd903725870a1c81452a982be26fa942c6a70d5a16ba927c9bb22e146262b4802ea2e340dc2869030a1c7267c86bd0350a1640c24edc6e122fd275e4eb90c904fe43024ebc287053242e24eac5b113a70c844e8c77f04e127364e690e30a0643624e6c5170a16435a4e5c8cf002126fe0e681d1090e1b9c8bf49bb8f0a13fa4cfc77709fd239e8f786df11cd26660ee9284930307744c0499781024b4230ac5330c29263e22d9170931b15149544589896e16224c5c07d2599262602392ca930f01cc9614253846e094a261c4af0985131625784c4899712bc265498588024622133c23904cd13b625884ec89df12c4277493d8a3a493a47ac93d11e923a649e88e8919324f4464492b933224aa498c999132d227e498889e918724c446148b3926222ca44dc98f1135254e4c789529177263c45d4961937e25824abc9bf12ad24064df8900918f26fc463491d93a22472494c9d71251225e4eb889692bf275c4af492d93b624b248fc9db123d0dce4dd8372930726ec4e64969939625a2493c9d5124d0ace4ea82b2916f275445b488f93a6223a390c99f0e411a764c6869c92b7261c34e495993121a72496c9830d3924ae4c5869c9253261434e456192b61582493c9590ac110de4968436922f24a421b4903925610da44bc927086d0dce48b83728567240c1594011912e004244ac8950021223e44780109137226c008489f913e004293cc06b24f10f0e10183c287f712e41fd52778a2649da916c23f2459482e120920aa42701c490944dd896e13722c6c4b70b19475625b91d4a39701f48e54169842605a2160c243058109c6120827084df09041374261847e098212fc23f04bd096e11f825a84bb08fc12e426d848209b2271c4b709c513fe25c84fe86ff09141bf4259847e0962117c211045d08d61088234845b084411644df896e137a26dc4b709b50fc604083f0939f1e044e752638102498a171c24305c54a0603e9280a36702148d951c7896e471a8ccc6cd233116262c484dea5ab111c22183f4a5a700bc3988270a5a309040e7810704d9224e09e8892a59f06b401752cd827a0292965c14301414b2607e802e85ff01dc120831f04e10be617c843d05fd4b1e35185b28c2b013425c875b0c9e137c30a860d25554b163ef87fca347480c8d1866ea58704f405052c1827a496a95fc7df1001493e021924ea57b0094070518d8d3e239e35185ae865f12148c6432991ce10dc4cc892c84e701dc120920b0efe0ca41978272a57701dc93548ff926223fa139c27307c30f8422652758ac616628e0c84b11af49d446b43f184820fc48e052b99122253295bc6ad0ca10fa612083e90f0609ba95ac6e70ac616b2957c24104e609c41f08318a4d70904935496d93ae25b2927c4af0e82493a3d1d1950921185e25892ae8c1f185c30744c9895e1322171c7a305c509d6040824107e209d2959c76709d5469e12091a6a563044401752af8c5e13b28d3c3e7234d49ae3c1926aa55b05640ee81aaa53f07fc94f527d8c8649f229cc0830a71476e2d486b2939f)) (q (ReplayFast.packedGroup 6 0x43722e1c06900ee1e1404a9033000a09c409487df2046019c3b04005812a00142e190309f6b02542e1c53b206900160348077012a14048198fb5023a23f4974903113a6262429e85330f0a4a5481d81d7206e40bc13883c50ec61d04180878d134626844d291a9136625a449e87d51f921e6c0fb903920160bb403380050b8615b407340058b7e1d044d189a1235223448f984c3000a437632a81aa9f6b40ac04a8fb521ba01a403b8989206602546b6c501206214cc6b6902e9f6b01a403b89d31f6a16c481ed03d01294376818903d8a7a40da7dac09500d201dc4e98fb500ce408e28090310a6640ec817900b0ec61d040fb8fc9127a3fa68cf878c9f6b40cc04a806900ee274c3b0c09d013e01dc28090310a661e1481d902f04e21d8c3a083010f1a268c4d089a5235222f44b4819901f2171c7a180ad0ada038a2e2c483094d01a67cf9029206601a447e85c5012a14043b085510a9240ac817903500d6484c182894f118203e4001894d2352480c13f902d1f67219c81e47618ec20a0c81b476180d240aa337c747015e00fc16780d3235e131a2e2c0950ec201a482f45b5850643a21d8c57323e5026e65491f280d33e7c81485b51f6a02542a890352066025411c80690a02484c4a891b921ba19bc4a691a9096214f42a883b10b8a026c0a18f4321be02bc01f8575112213140ab85f903190ec697480471312007c03a900b25f24b5c336866903c607742fc85fb205a3f240c883b12079171681980950a02484c4a7896921ba19bc81185c50ada15d42b98f432072074e17681d28cdf14042a89035242625448dc81d70cde07dc805862f1f6519be96b866f0cda17ec2fe862d1fd221647f550df9f924b447a150dd8a9240ba7dac0950b6a1d8629e90308b6b3ed42da809521ba40a481890370a02484c8ff89a10ec240bc3a0878ca1bb151c81a50d7a4be18b49854fb5a05202542da86530aa61d848c28fb5206d42f6363887a9f6b3ed404a8501206642f4026811d25d20284818801d242649548ff903913423eba85ed033012a140481192072061408e96b9032a04323848b64fb5812a07e47da4fb98e7e1e327dac1d70ca61404819903125f2484c4a891b91f674b5c3364faf8e7a1e322dad0290b6a3e7a648c3e303a116d604a853b230a40d404a80790a0240cc64885b513124ba481b8d6d9e8606642ba8ca9928625a42e3462b8762186a2dac09503f207fc81b80690472075c2578501206616d405f900b1f92010c49e85fd02b224fc4a2888f119e46e4058862a8b6b1404819900b1e8616d47e44c91812a14cc81745b5808602bc2ba85b48c574a6c337866b08b21aec10e86eb0c5626fe49688de8b6b12bc0ac85fd111e24fc262416182c20ff2100d1ff242503de7e4902d03d240d204ac0f700ee025405480a7008e26ec97f4183830605a20ccc03f25b503de7cf902901ee02544df82010b6a402c909895511fe1dc403581992586066c1e28c9098a31d24264419998a206640d48c9184ce0c1481540f781ee4bac81845b581ee4bac979419b833632a40ce8d6c833706840cf8c9081ef3e7c82f9029012a03dc054811d028640c410090332426253c4b48f430b62171c2bb87e9207106669618bfe81ef080404a89bf206601e497380a9014e0474018804d008e0124961900b00ce16d40cc8ca914f6066c07b80af1e8506660339037205206640cf8f43205e08e45a280af25d916d60338a4b20523d0c81d9301015e0c3445f80f887ab121c11a4201812a40cc1ea82011f5e01dc4dd90d71f6908061ea8201012a40cc2da886b07aa40cc04a85b525d63ecc13f92f31f6116d67dc92e500f2435a1eac09507aa01dc4dd902100ee029c02380a90b6a0542810c3d500ee493c81943fba04603e21eac3fb040221ac1ea4f65809a1d4426f43d5a05a0fec1ea902925e64c3247ec12920551d863b4877121c90fee819917107ab02544df903300f20fec4cf92e709fe1d848108067014e02a40268047023a42f47b280af21ba0c3486f80f907aa230447e50dfa1de146486f50dda1da146486e5021a042435e02680a6840340cc86b8079133e4b8204ac0950406080497e90e3137e482c8188865077e402c7e4903d25ee0e4481652f79aa218cc42f903ea417482c97b53058efe4bee3ef827094f3120c11640959f3e4c1497e90e3137e4bec04a8a790ef209c486dc7df0b6129e653c89bf21c64bf497d8143260a4c3c0ff9031201640d4317918d21b636544338fc90bfe40f2987d029205a4c3613f902aa60b4c1497e920b8b621f7c9055305a60a3e7a985c951237219b2982d2fd21c629e44df92fb0286417a97dc5b125864bec98280f125f21f7c6935307890e08b2982d2f919514bde10192f6a5fb01e44dd899f14f24bf40a1903720520a0c81552fd80f24b8e02380a4a1c740cc87192e325fa40ca965c0770149436e94288670c3d275e4eb90cf21760a0c8624a799e8640cc96590db04064c1c53c902f260a15d4100902f231a4a148f888651f92188c81e86011b214c167a190332596436c101930714f240bc2ba9304a5db4bb496d5305a0664ba42d8918d23e24c145f04a7980f2267c4dd92f681ef03dc53c9022a60f4b8c97ed0310a0640ba971c079133e40bc28c9036a047230444a5021a046146481050db9f3e40cc97192cb21b6) (q (ReplayFast.packedGroup 6 0x19e438253d18bda196430353cf8d3e1a8c9c853c788a60d0c9e3456f886a0e6a19dc69b0ade181219bc33b08860cda9e6c6e303621a0432553cb82161f7c1af8338a7930d049e3c2a905b54f163e18592a47b1b1c91e53c38f0609ba9e0c7a9276d05a62fb8168a77f13f491853bd809202929ddc42709494ee636393b788c222029dac6c70e0d4ece350864aa763117421084a4a75f01f413653ada52a16c29d5c47d0db622221cbc91d072d02f62b480bca753118425253a78eb209729d2c2c50729470e07691c2920b249448282d6a74720d41dd53a1884612929cfc75904b54e76132830e8ce31b0c338539b8ba205429ccc90d114e087a9cbc48106ba129a9cac83310fd4e4e2b185929213247448453918bba1f7c08585b2a71f20d443f53858ad24e129c6c26310860fe29c5c269244d4e2644d87208f731f043dc873aa70f11c44434f818bba3e029bdc46726f5035606c80d5005d4e1608080bca707157c49653818ade180a9bfc1890c3d4df649188eea6f71b1c9ab53798efe09ba9bbc07d06714dd63ef8334a6e717cc0b4537184f643e24b8c8e912e14dbe2f4870aa6db1d6412f533d88be0d5499e536b8bde19229b4c4fb0e754d9e13283d8a6cb0d8c91dc4270155176e2ed923aa6b71b1c9ad53638d8e4d029b0c67b23dd4d7e0c483bca6bb01f4017535b8dbe1c1a9acc6df0bb61b1c38453578f8a22029aac7c701ba0bea9a9c42301554d46434887e92070db41328903269f244c188492f90920db4497534b88fe4d2a9a6c47f08c24d2e20e84a4a69311ec23e8c76a67f118499f534788fa221c8bbd177044d4d160b8821a894312849a1c44305ed24ae49589e2a6831b7433c8706925f24bc445533f86b64cf624084a6a677212444353398716249299bc36d124919c636e8670a65b4cb42be533588ae1af4068817b043d4cce34286c30e0d19c63388706a663041c19c532f84c60cd2996c96111c925de4bb89e2a657210c44353298eba096a46dc8e111b54b3630f861b00ae4b32993d1a107394c9602a8258a647065c990c84307ed4c7e3a9825aa63b096c12c8723002609c298dc47f083612928f4c0cb01e20d1411391e92633231c478522583ee489298bc753262b012c12e5313a5d614f40de80a6a5d714f4975518180f64602628c60118a10cc603e8330a623249448282daa61f00d428f90e4a5f31d7c97c52e980aa4ba2986c04f03254c2e3af8059065d474e04091d2876701541d9922e876f01543ae83b704bd4c064ba8634a5ff1d7c02c84e28f4b1e9416052fd875e097a97cc05909c116263a885410b114bde02c90e28c33015c30c458980a616224acc96112b14bb63a892b8a3b7169c8ed52e98ea64b961d6825ea5c31d342634fb78e9a3eda2b2c5650f4d4b6e1ba83f68403080445552d7810a4aba968c08121c54b2695d92af0e46097c12e839f05c20c6422683e504d94aee17383a904b14ae629884dea5531e14138528f80be49e44a5809285df0ea4177527b80ee029a92ac5510096492a4adc96f12b5493e3ae825e80d301a4052522386ea12141fb520b8d3e192a903c463233547ce0d88168a35f01d40fc80a6a30b012c03b90e2a2e31d4c12e50ef8bde488a876c6c924e943962fe84c885df0bbc12c44ed8c5e142c27650e38ef21d4c197c94704e2097c197825ca1bf0d0c5b950dd8ebe097286bd3090b6140f6174825ca06b0774818c6170c5e226644c8950a0170564057803b2015408e03a81f90141402e25892b90c2d3ed602582589397010c257815913964a6a7d9c89f12aa13ba6b6c07701412756371864693a301e429e80a4934b01342a480a48b3b0ffc10445978b2e1a8c2ce48fda3e2158c473c69f0b591e5e0af92c924490cc619889d08edf121c1fb461780de185a3b0c8072406212c4c189448007000c7cf46ed807e15d4376471d9216240a387c6f71252264a376c5c712ce25948d491ff0e1d1bae035927906124a1a334c78304e1170e15e873a81f71a9c35685b2812b1aac35885ae800b495c93c4003800a000c03580950a0240d42a88547206e40bc3b3874109d603de8ff89a10f1901a634980a0800b000c035903309ca01a403b80950a02194c00284bf0aa61de4138894706020f142e180f72576498c81f92f924be03ec4a891b90cd217ec7d945c380061394034903300ee275447e40f7812a01a400184e5206601dc3298005097e154c3bc894704e201ac1208501205a4b5c07b903f07e21d84805809f03c6170a07bd02d0ca6435c0eb81e301ee4aa480540fb8de21bac376806b0ede497c316894f12a223044db898301f603e442580b10e3a202c23e892913ba49ec44445c38b62239c3f08a610b851d862d888e70fc2288c2e1c797251d00160028095205e152481b40058ca6000c81984e5012a14043c480050aa5055e27285b0800b1d9c03584eb23fe26847d78005023a23f497490390b1e0bb407340058ece01ac275894f12d24b5c2e4400380063ed48184003800640f48184003a06240cc002812900d2025428085330b86000c2e48969134a0a6481787410f1a1d9481692bb207d000e299878500ee4a541388485078a12e4094833f048240bc3ef8741060214046b6903b0672011c3b182bb0f1a00bc4d189a102ae46a445e88d1127a3f24954900b00ce03e400184c90cc6) (ReplayFast.packedGroup 6 0x372412a8e15042608540178299051e0a0c73980a10e5239b2739cdc91c2a0854109802f0e52026c12a85e705060a3c14c80a71cdb49fc7088e131c2e097c20b89469c3b505470c4dd18a0a3a0a6e4ce210dbb510c04dc6dd260a026a2cac02f097216ba04dce1d04aa1b741208e150426085404d8e7b285e12e4017804b051e40ca04dc2550dba090435882130d56085404d804b1ba1026e70a82550dba387404d86b10d4a090473f8595089610fc22282f5285e4aa419c8dc91cda042ca0c4e6d9cd60a3c7184dd1805e373e25c85ac81370b0c1dc809b1ba10ee602594088137090473f8e6d013614646ea82cb1c6d026e1208e7f1cda084c10a83b91b9e12e401780311b9204bc1658575013638da6e4cdc9051e375270ec6b104aa1b7422586ab088a1de41388947067238742d64dd19ba20b2c8194e6d9ce6373270ec44508924bac29e929d0a73107c0de8538800f15d40034b3b9c220a2c70b46dd84aa3854225843f088a1a9470e8b3b05ea48247368335285e497c975853d0dba129c73e834d198a22347144e7d8d621a945628d191a4239fc2dd85951a3539b673e8e6d23a1373e35886ab0d4a1abc6e782cb25e1482673e8e151cda474470983071c4947462d58e1a9cff084c10a84b7009a00ba73ece151676502c35886ab24be1f942d94e7997c203445d14e6d9676502c7368e149ce70b2c7184e6d89ca1ac435585ad0fca497a59dce1d042a084c8e486b10d4a165411f8255009600bc59d8e151b8e0854109823f009600bc8e48e190d4a1abc2ba8503167a384c141827f1c42385c2a892e90c3a387c6f685fd16a52cee25c8e1a92cf112c22282150422046c2d5833487731394a1740078a0600fc2e386ed12ce001c45b80d284ab3854a22940b28660ee412a86b10d561f942d642558d62084c3528215042237546dd8e7b1cee00cca18850f096201947368255059638dc11f91c90b2a155c7358b3b167a030401780551bf21314456809305020a5c0eb81d91c8e503c73044c5a35222440b784c484ab37546dd8e7b1cee50c473680650a1e00cc35882130d4a08541468e37047e47242ca85571cd633ac59e802f00aa09546fc8d4d02e205ec0499209098939b610982150aea39ac8e48e67851a38da1dcd4331c42502c3f283b89b6f209c40c43b99cfa1aac35783b9234e21ac935864b1b6b1e644cf43b987725134a228e671b6e36f46da8dc30a2e36e48e8944a9ccf39b473391d11ce6146c74088851cfd39ce73988851ce1399e7338e690a3639e2733c51f0a4a399aa26c7990d62511435283b90b2a385421f8445289a368c6db8db51b6615d46e184a3091e35f2a26ce15052e385a29cc85507ed0ee610a82131cfa511470a86b1089610fc35591c90a620bd44dd85b3289a50c4a2783b9287e1aac35791a710c2192a1dcc215042612e4120802f00ae14c48e4886b042203b43c2843f08920ee429c91bf02162e445d18bc1179a11641b6847d0db6089c4768897058a0b1c6e4544f9c2a511473e944d042a084c8e4944f051a40caa27c525289d14e6222844923a214e41fb544f842a084c8e4828d287e21ac71a544d8a6226ec6de929510aa370ca25c8851b8150e63a784490d5e1e8439d886710c2206273ed449288a1ac422586ab088a0854108944b066a50e42d94e6d9cfa146c736544b8fca502aa24d4331c2a36ec1408e46a88f0a5c730540fa81e382aa22d43328863882a1ac53f2869510e3f8940a913317f444c544198a249946fb543f851a0a5c717543d90ce21faa1dc85910fd50e60aa811aa86f03445cd54358c22136aa19ce15053636aaa18c13102563742a17c6b10d5616b2375c0af02421baa944c06b251150b602b922ea8571e84906542984fa38b2a13c4b709721562a12c65304261a9435782151ca218ac6f9861d0bfa077452b8a53005d18ae10986a50d5e0634315818aa8471d5ca0d542180ca018c0308e531c7a469c702541f853a0a5472792e51c5950763ab853f2837161c26f4e5b9caa12e472984b71ca21aac35286af10ce218472d861b1cba191c2fd862d16c949fe109821524fd506609785751749505e057812101a5505670d85071c4132a665484c68cdf15e43375413935e47142635411a82201640268daca82336d40258e30a81f0f9c923540d8daa4f5a31ec63d07ed502e21f86a511015026109821504ba08fc394802ea80f11bc24a5405a4be1524a01d40304ee0a346d754039c560a046d6525fa4be0a3c1418e2aa4bf38dc13b8e46a3d71b2c23291ea913318b444c925ea8031e149ffc08526154ff61d7825a8f7f034410e47b78f6e1efc39d47558eae1d5430d53fb8dca21540e4864aa1b71754278811921b54fe635d9344838f07040e3802ea7ef1b4c35d8928a7eb0aec19c53f38f7a1ed439d53f1905e20fc39d53ef869e022c09c53ed890e1b940e48230a7d7121c0da822c845f1b940db822ea7d31b940db8230a7cf121c0e2822c8b371f0c2cd53e58d7645029f1c6bb22824f864bc86f6a7bf1aec8a093dd92f21be2464c8c913354f6e1a7808f02714f6635686a90c954f5e11382df91d61bda16cc2df085e0b629eac9d922f211f49d582270f9e03b42db52b78dc64adc2db52459086065c92253d38b9e4a0a8a0c45b018e087278bd1411e2e14248a74705820a13f42d846dd8dba)))) (q (q (ReplayFast.packedGroup 6 0x1aac3578b3b028249ac32583b90dba088c6f38de51bb637a46f192f10b16499236ece0b1c0e37ac7048e0f1c1a1d0498785fd100e4a32111c05f04463a0c7348dd31bee3a14978811f03b249bca204223844618c47448e711bfa1d04987858ba3564a6a111c2110b1608ec11e8ab5150e116c11189048b171b746fe858b1bb11b7602f862104221b746fc8dfb1bea3714978876524ca17ec3b084af015e252465881a3113d1b762c58dd51bae37349789265100e22722c5c1e100be047c05789cb1cd639bc97892991162024a1dcc6ab0d5e192c01894111b72369c6d18da91b4a3704257929b0bfa056405780670c62232c5af888e85db0bb46f041419ca201f40a042ed800637444c082ed002601f46ef858b023a047c1dc8dd48b1736bc44c80031ba22cec6ff89811d060bb40428e770c5e144c71b803703c2018494b42ed9b5e22640018dd1167637fc4c08e37006e3a0c0f080610d561abc9358e890c960bb42c588ab0126140428989bb1ced162e31881e100c247fc45e88d124ee39dc954929506020c7c1e28ddf0017002c0d542ed800637444c0811d0dba377c08f81271baa39ec176858b01cd2cee10986ab0d5e084404083f107ce469c32381d48283050436e4981852a384244cc0031676260444c8df0930336cc4c08dba9677000c72087f51676004c4e98dec9b5f000c21f84490fea377470987591c820bac02a825b077a219459d8e511c292cee59d8dbb1b5e0a1c6d94e158d621fd47098e4100261aaca054e139bba000c7098db313021fcc6dd4e139bba384c3f98df09c27000c3f988989bbb1fd40018ddd10d61ac43558dd11ca2502c35586b123ea37421dcc2150771377672080511bb937b635586b11ca216ca6e8cded1ba236ea701c04f0299227644e92a69bbf379c14a8dde9bff382c14a8e009bc3000c6d54b3b967637826f8ce61052a38ba44cc29d113137b66f68e4704f638da6f6c289052a38aa6f0ce61051238fa6e8cdaf04fa36b259dc29d050a391a4c0c293053a36b244ccdbb052238da36ec21504220c7c08d43c183ee02821dcc2ed01c10bce3ac82f304b9000e36e87f30782384c03b80031c2a09541dc8b3a8783000c70b827f04f20f0236ec0031c2e38841498299078338443158e1480071aac357800303ae07fc10181f907821b74120926b1cfe192c6f08981137637446ff8e1b1c3e37b470c8e2700de22624c0c2411cfe07e410181ff04260854280809d24fe00bc4a384b9078a37fc70d8ded00de386470f862f130137863bc8dc9883e251a36ecdc90db90f06039807700f20f0436ed209013618ac70843c18d561ac46f840038d621aac00186dd078201cc03b807900ea380c70282831c610f0636e80030426084412a8047014e49fc1dc8de11bfe07340e583eb078137866f091d31c0238141478e0a87730bcc1dc4e319c1637c673685b69bdf046c2db4dc9887e1a94a1e46dd8c56000c10982111bfe01d40e583e71c221fcc04d462b809639021e0c6ab0d5e14f42a886468007000c0238ddc80bb20d41e04003800601744c48ddc8b2b084c10a8dc880bb01e4001898700ba025204dce1304fa3882001c05d1c6237bc36e805d032e1aac35780a70142026c09d85951bc214f42a886490c5637c40018277284a39522cac6b104261aac10a82410b2937be36e805d1c62029c73f82411bdd38c635886ab23f5378692f8de09bdf1524a028de19cae50a471e46dd80ba1ac435587591c82097417991fb04a9017602e81450292095403b843f0d4a50f4904405d8dba065c35586a50d5e02a405085010a9a153c29b805d00e601dc324862b0c3a37c46f787591c8209741798de11cd637e473b941b1d05378611c8769050637846e58e551ca6402c6f94def8d5e1a9430e86ab032e19246f78e311c66506c71a827d1d0538ce73b827d1c6538c6718827d1cd537be6fc827d1bdd390617593a69be31abc352861d0d56065c3248e451c8639046f8941b8c5e17f40ee8c5aa5fb1d7497e54198eb650d2a0ac50909d54b8e0a292e2a81f084c10a8241010a00baa05c9d30b65394618f807d13a639428e8c6db044d394635886ab281d377635886ab23a2377472887f528160c7ca07d2a90b59502e7288ddd0fe6502c09e93051b55502e6ee8e510fe6085410893051c42384c6d5807302360d641dc827d1c21502613e9032a60b38841448e129ca337748e88e509c9b397c1408e4c9c9339641408e489ceb45ec24a4e5184aa01fc35886ab0b5a095403e80731b561fc473e4e259cae14547294ddda3a239d43fa87f10baa37742ee8255002639446d58e251c41394636e80790152080c6e84e258a4214a414d8e51283a39526eec44b088a0ce470a8ddd1b8e389471082830dd6384c9548e1aa5e314842948e68a553021495451f9926a124273ace7523a347443f287e70fd2095435886ab23f236ac8fa8e7ca3f31ac435591f8a413385471082831c2547463f487e504aa01f403994489cfb39f471e829b1c8d39f614082891cad39d635886ab0b6539ce14b8e3e9cdb008401187732871399612a8e151b8e04840958ddd00e636aa6e8ce651ba2141c28e8e749ccb399473585111cd137466e88e769b931ca4395802e8dbb1d5c02685432835095636e8e1504aa08fc120925e84ab0954736804b1b9238541478e109cdb) (ReplayFast.packedGroup 6 0x43966d993230449402e37387df201543764708351207b24d424b500b82324f4a7ddd3ab238647427dbc1b71b4520e615c844c84af118c12b883907753ea637193d29c6f1b6c71b4fa183664b3a7cfc0730149229645288f09ecb0da43ff4e97822a48a2744c36b12493a1623c82269d07045c958411384260ddc8c5410d82260432710c0f108f2388273fcfa5275e411273ed3c71cf7242c4724e77810209c2739d195092d39c60da8da29cdf45ec24b4e6da2f6089a6f5c67d1bd539ae2038d169cd3317c0d48c06821b04340174e67988235ec0cf8c989ccb0de440c4e6387760ef402a825c9cc32adc55d873a9cbb337c2048c189cb7101c58e4e598f321fe272bc6ad0b59395619a8e490671394e84a903304fa4122728cfa11f3e09f47d445c3a33a170c2264e4f88de11ac64c4e4d86960d446624e4b80a245c2721c46d1c85392603e89469c8f465424c4e45a3da3d1c82d81231f45390e2358d169c7f04b47a34e3d86f2113271cc4b70972154a71bc0f1044d38d61ef8d9c9c670ae439d4dcf8976373a718d409221938be8bd84909c5b014c2714e2b80ee09b2712c4cd0b2538263448e089c4724ec24a4e218db2089a70fc46f044d386e2e591e69c2f24ec24b4e15832e0822709c2b90f4d383e028903c9c1b06a436c82249c1706243104e09899a1882703c73b1bfe381613583f49c03091c16c4dff909e214c39d4dfd8fae1f6c39d476f86ea1dba6fdc5d5100137e627885529bef1b8c2d94df588c60d6412b8df3856a0bda6f8c5d50ff137b606593ee9bd713c43264de98fb21f7439d46ed88f247a2358c5030dd91a662a786b086771a6419d4de78f0a4b5a4c6c4831319233e36888ce9bcb1d8c7d747039b961c0a6f1c5f72799378623093ba8cdf0484337459b8d9a166a6efc6db268d377622c93449bb70d949aa44ed80de13b201ec03d1f6d324602190e482cb05946484373847a0dca159c23b0565249e25989268ac312cc2b04dd988b61efa6d9c6db1b6536be23b8dae9b571b7c6d548b188ca22c23b2c0790ec9375e02292e09bab1d749fe4dd38a3e4992628c04318a1374603a922485df014417749db8906276a6e6c76d06121e6c3ea4da38dce368a6e5c4b9281d371602c90dc9b8715247b249bb810a26ea6e0c059245936f623e917913b236f26dfc48327d136f636d8db3044a210c0cb864a8f7f1b043df4dbb8d821e8c3df4db98d8212548ca87be9b6711f44434db188ca062442083bc9b5f1b5c99d4dad909e214c3db4dab8ac617342d94da988a60d442484da78d7e45026d2c6db22f2276411283cf110d0f7e36083de9b47122408c82349b3322345afc6d30ded2cee36886bb0ded2ad60e49306895712ac1124137844e4c6409b4a878db2067c11249cb821205324c6c361094d26063738967821245fa482c6f711f3475c44348cf8caa463a465c83b26fd22fe2c286f8916f06d424383f2916320d443e489f88c2120c9dd489d866a0ce405a935c91331f340ca47738b9e49d21efc0c904390f1e23583430552124421b83c7061d0f761ef843107b91d9629b92e285e31d64178825c8ec301dc4c6474fa5d61b8c29e87510c9e3d9436485ef25551c6e022874d09911c0e3a8853125720214270899f0dbb1b242b190ee8d63178c96546af80ee1e0c985458b9f623eec13d8e968893172c91843b98f8e038a1d7c07f12cd0bce011921485db1504a11414182f605cc5bb40318e82131a001ce230062000c6f08e7d05da088c12a808500063784176822304aa39f403e814085db0bb472b82951c590bb614d8e668283378435886ab0b6e1e8400184490d5e39f43bf814123a60bb414d828d1cee379c7058e37096201940928759044609546ea8023002600cc057920d04be09741d683af058637e440c81d902b20fa418080f9117e230445b8891129e22bca0b871b282a024c2b68e6b0a02471a176c003028238947028e531cae508414a87671c5a13ac3ac822312aa09547328dcb1166004c0198093283e07646f9414182820a7414d8e4e8283511c72b4003887e1a94a1d82ed0282088c12a80130e9e097c0018dab05e6397414b82811cc6392c736877908320ee2176c0030282088c6d5825501020bb4736825501061ac4355807b0b6d0bce17980031b561de43b9858a85e70504111825500261d3c12f80031b560bcc73684190772162e72488851c990ee6225844500fa0ce413742f38e9e050411182550026097c01180031b5608fc225844508921abc1fb82ed00fa09bc19c87a10e7620ac40c42ed85da39cc71e42ed85020a14727422380a20bca0a0c003044636c46d68003051636cc6e188611b821f940a042238006088c35586af05da38b4a1f92631c0221ac430864b1c6a38e43188e351c761aac35287f10f3240cc38185250de23662176c291051a393c17683b9089611141f4937724d50ee61768e5f1cb2221472e42ed8ef20904a1c886b1cb5088ea018e3d1c5a09ec6d840319c461fcc0184141910a36f2018ce231b5e000c109821111320bb412387591c820bac02a93fd002600c412d838102824c14a088dbb1b72369c6df87410a3a43942fe8945119e46e44e2929b254e36a44038dc107d6072c0ea81d711f1050671182ed0eb20bac12d838111324ff46d78e4100b20154310803100260144123833f0006)) (q (ReplayFast.packedGroup 6 0x892a53c46510821b2c44154a588fa3692a51c0472595474623e91d0a9431a4c2ae549f881236a2864c0ed219145ee8bd92f09cd739ac6b4840b18954326864833ca93b1f7c9e9549b88d61242a4cc4f125af1b8c96b5435823250d2a4bc353069e33a2a4ac1a1033a32d2a49c7cf01da0cda9d6d3ad066d524626691b4a91f098c0cb83d6a8a31e3ca284e239c46222205ec2bb017952361218241066909a67418268a917159c8775489a6fa0f5a8bbd3ab08fa1b6c8bb527f8d2649fa339c849111507162f786730d92133430d41bf838a06fc01754879d6202041994269866e4fd4134802e87a711dc36d8db307a60892a23c04f00a20efa758d44706713abe75f8eb104fa3abaa29c6cd0f861dca6d3cda708ca1ecca29811d06d220d42c88f471cba1e922c8c7b3023a20d423288b110fe164407347a5818e032467b40b7816e1e92a42c08b1895369e2118da6a90705cc799463592ee18d2a40c5f70d654a6e3739191253551fe2298496a8fb098c1f9547b91de51e646e81f0a6d316cc2d8856726d14c162439304a8ef2d645ae802ea1cb1b6c23e917913b24392a3ac8430ca1516e2b185cf0b661f5ca2d4e5ba8ea38da726ce4d1cb63482a3ac8f3086d50e647788dd03d939663e78e58a5731a8c34f87810b59397636694749cb70d2c1a28ce89b4f50e472d8465106a1ecc08e91eb10fa21fc3d486cd01ce369c6748abb156e33dc7008e4d01923d1c7a487f325723972a3ac7c3110550e672d8d211c0230a408e87b3198a031c726845515b62b5c232883510fa21fc366920901ce23847a389350fe651d495cc7b50f7a37fc4374e5b88ca20d48f5887d23da1ea4a3b8e5b1b4f116c06383450552369c73dce7b05b5396ea3b883508ca21fc35a86a30d3e21f43de87b50f5247b48f587b308f64ae4476943f1cb54ae63d98cf7156e2aec470895f28724ae40b583bd0baa0de439d8dfd09e616b2a3bc46523da47ac3d98cc51b4e237c8bc943f106a119443f887d0f662b6c56b86a30d3e1ef463f86db08fa089c0768e6308820de42518dfd0fea16caa3ace431a2e10242485473818e51c615482d4a2fb19d48be546fa4ea164c029922aa8db1b9411a546b8d261e6443b54698ae6375aa33c6c90b25519637393d2a8c713ec2d64e358dce461a6d3c45b1b4e38d2a30c8a713c5517e73d82d4a1f30a4c87c545d8baa49fa772cedb1d920a4c772545b8b9e16cc3ed873b0f6e1d6c2c9545985520ca2a2bc47b22f238daa2ac90b05a94eee9dd8eb5208a0a2483841d5841e081434081d4a8a70d241a78cc4a8a31e0c437544fa32a1252a25c5ed09571b6425548db91b607d29b8c6bf2895432694a85b69deb06cc9614ecb9d9643249b88ef49d973b2c14482952171513635f8455289705cc10d544984fa4112a23c7e3128e0cca9c5c1b927150e9e22383a705ed51161a983491a4112863e284a0a87b108ca1e542181165082a0fcef721f609ec8654ed988c60e7ca0f4ecb9d9609f476c544382e64f42a20c01b005a0632a1fc483094920fe231883f0f9621f2a1ec0ab08c612942208463106a22c417583baa8771f143fd543981920862a1ac7df066d50ce74b92c2a86313cc2d8542f8b9e1ffa415c5f5109a20ac73252718f7249c2921c47d0db6490c9d554298d021932a12c5071e193c967748ef705063c92a11c4c1229550861a482651db1507e172844c87730ee417a541d846201ec8bf541b808e0282a0ace970459504634f86a30b6d503e278940b8dc616b2955d2ab1dd1497e371925ea8131e0c03e8270a80b27746d753fd80e64ff4050540380e602949fec01502354fbe923807501414f3636c847d1b5e06a492153c7a78e0a441429028a78f3ac413c8eaea7774eec14382851d7d4eee826829d1d614e9e48f88dea6ff1a04967535d836a4d7445b51898dce3a5c11a85b3036646229bbd1011dd20a4486152778dce08c493b917ea6bb0fdc3c1827100fa08b29aac68104194d1e03a81d0a68b210c445533b80ee251a46cc91f11b14c8e32981f4a633491c8114df586b20ad48dd47c18f8237d28ddc4892375463e32c918ea617065c11a530590aa07241fb52f18db64792970c081256d4b5e9428648a59f4f0c8d9826d01021932955ced704fa3c92735c413080e310272dcc711c6e3312700c353084a1ecc95587b31cd64a9c2388e01126a47ec232883510fe1a8c34f88b10f7a489472d82450882111c1bc93f31bd21e3c43787830f020cd43fa85aca3771f7c8dd52b999ee33ec67892b181924432735c46523da1ecc2388e6b25570dd4912c465106a22c48fac7bd1cc539ae700893523f639ac8fa840719bd38064708455244a3802953c46523d94a6e74b917e8f671f1445847b18f46085a388c7b30e221ec294cc6e313754a3641d8189077d1dee3bd8856a4ff1e642ad5277835a3a5a8fac0c708ca47ac45891ed23ea1ea473e526f857a499a932c5bd27b5497e72b8648a45b39cc1ef52299caa1e0c19a4e0191c2482422a83df120e11948fa8cf71082031c700522582d6062410d82170d7e031c67d521588d648363d183dea4131b3436591f49c03220c1df87a91c0147ee22a8490a3eb115471a83df1b4e33da8f6c7c3032947a622a83dea3af01cc03d8206a38707f41184e239c4627928d5c4f10b6144362de84c10afd) (q (ReplayFast.packedGroup 6 0x4c563ac9314a3e70ddc8f95591970e0d34ab65071a0e240b2ac7c0150026046aac6c5bf1af9562e4708dd8ab131d5c26d4e2d8eae38b2abbd5652aed3e9e09281211d193e967d2906d02463d2275dcfa72b0e3d3c08f8ebaab0f048c0938e8cab0b01e4ac1c04b0149433e47582249f4f3e9c796812d1d290b7e36a82df04493bfe0258f9e9dcb3bfcac190cf04fa0a5477255839dfe0a741438ee4a19f3b3414490ba9dff433c77f827905223b9277fd0ff04f63bfa867d0cf21820a1476a4e97830a05fc74b5579aaf2560c13e82951dc5560e7698289217d55e68748f1b04f64442abad5752af15606ac08f4f02563aeaac0c12f02623a3271fd05b1c7e3aca320c07f0f02095427f864123b555fe13c902aaafb2ed41a18ba4aac70d1468f555daac65572abdc9310df155e66338c75068a2e3aaaed55d19760d3c5d8556386a6558aabbcc750682319aabad57518c20d2c5c3557586860d445c45573a2523dd416990c6aae31b54237956f8df223ac113556d98ce0d3c5c7556b88d60f62ab4c4792819559e2e085bf1a454d9e2399366aacb0d1c1a68c60a7af1b5423793d6aac70d1c1a68b9aaac3198c5f1555f86960d44604555d86920d045d0555ba99a49a47065559821208ba00fc01f0026064aaabc10927d5536624494d8aaab1b640d48228a71b158c06e85d112fd434e6ec919528fd1c76365871ca1a3434444290d286231b6c8bc89d9122208944458311032e4e32aa9c4871301537e0bd94df299955461a082a90621553e6e2939f2a9b48d42cb53c18d1a46dc10753278d4a4f0400147e3a64e5332135c26b0fc60cdaa5ec481235952561b68171297a525413d953aaa9705eca6094cca97b0db422c817125e252f41ca549588fa0674a4a49678dce120c4b35495a9124bc2734c36d2a3d242648483949ccf39a4733547d89be1882179d47d05e61cea734d4951cd13e8e7a38eb3023e3e8aaa4d24f04be1d6443e534783f208c27bbd497268d0096012801f023520568c8881485e70bcc014811a8f971f2c418887c9ed33da474882891eed4df61b6921f88ea4df2339c477109219cc90f9366a9b71b2c30d5183a30636ba1c6d4db071a087aaa3c81b10f5551614490faaa871f3caa0c4770ce504de07881369c6f11ec71b553f903652da18bc485062d54f6994939f10f954ee23b86db033a50e6a1c8224aa731184a7fc47f29fd54de1b694b6aa6b11849ca553388a20e62a98c45108a6334aa97c1c91b4537e633e8df8aa5b114424b552b909a17d43235529903621b2a93c84d10a21ee277ace971dea00baa92c7811029548e2de8138aa4305d49e8551f8552115c44b551d880a0e62a8dc907112e0e2c16b489988ce2262a8cc4670899531e05f94c6a96f1164a5b94cca8fb009c010811a861f10d41b5947d061d0f6e20283daaa2f11cc99b54ed88b253b2a8ac17108b253b41ca51a1a3423772a89c36d0651544622c8171298237723e6c4670f9a51248cc550f8f8a512443e52c78d3e4b1a711c4711c4554362028394aa17206c1cd46738dae19ca916c4552459542640185a50ff5541e3e282f6aa0b2384a665503881e513c6ee55018d02215443a54ff883a128a9cac6cb272952de0bd94b6a9fb0dec1fb54fb8f8621ea8bec83322f90e5e1cb8916a95712dc25d94ab0b3553e647688e1042d53be36694eea85f1f0ca1754f782f63cbaa62c833298953d63468208a9e7091c1cd54f1a342085aa77c7c9106221eaa70d4cd19f551be36687c30ac651ba95ec83329c11c76419887a871b0e341c2871d05a9013e02792bd2619536e22b94da8f7f0db419487bea9db247448b54eb8652085aa74c8a72281539e1c482d4a9cb013c91754e38d1a186aa3cd47911c553863468876865711ac6d440b7889a0cac05b532f8f9e4cbaa6fc8df11c6249448e93a4a9bb0b1449254db91be2394492890b070710d41c182d4a9b3247c49282a71b4604640cb833304c60f5aa6bc2c5086d4c8e0439322a9ab0fb419950e58ea6097a414c82924353eee93491d0862f45e44ec90e5088e3eea189c31708660c4aa69c855037a4a449549428a923524435691e6a8e70924a3954d1837a1b8c929542f8fbe50baa67c83710ed533622c86bf02f6086aa65c46b09293eee23e8fbaa99301240c54e0d88ea3832a63c2a705f553163468870a987238410d54c191c624741ca537d83521b641ed937d044952fe1ae9216a97b247447754bba97635042068d68a977100c2038d4aa96f46841cc5497802e007c050548588064402a24c2fb05ee01449275319804e00640715071a89241c2904c4bd096e186a2c6c58d23f71ecc3d24da784fa3d4a3d2c375083248922c6cda7046616322c8d2691bb1163641a8591296e163423287b31cba21fc3d294971cd64c6472791fb126a238490453199cd63d2408e948529763a3498c8f40a92f1ecca5b9496a977328c625819d1ad152de6d393a189022082700c1731d312096240835d2359208623293a08b1b1644a5b87b31c0233a4063858c8e27209438988208b1b109441a84651cba52c48f5887f116236242c68d831b1a13047a554b988ca4e3aa5bcda709023782a5ac45305ad52ce3739190a96320d4a355025833a4092a57c3bd00aa0eeaa56c01d00260392a55c029003603826d2c4771b4a237aa54c6db08fa) (ReplayFast.packedGroup 6 0x9fcb018ee89197232c7858f230a2e3c62465c8cb0a4a147c8a248cba296146c8af480590be1dd442c87952c32095417688051e464554381828522252016280879510be1dd442c961904aa0bb4402852511961e5426f96190b9e0a5c89248cbac321fdc8a98703050a443a402c79509c2137c36496191e261c0c77488050fee1fcc93a961b10f309e476b48058e063ba4b0c827f1ded0bb62808599096e138426f85f90ada21e428585131e563c642c482ed0fee1fac7498f271dee3ca416787450f361ebc4d689c505163b5c11f90e504ba0e04231882305f6201471948799e46143c2e7915e8b33166479185092295166628285131e15095642f859904aa42843b2c505210d1abe357914b0a06457a357c4e50a16585a320d0e121d5122e13c828b1dbe43da12ac59910be0954849876510f109562cc885910be095489e915522b63e1c3a485170bf600fcb0b87f70fe21fac88f915722b24a942bc9609135d09564e887750a0201e42ee80a725d6556442a884d0972218442c86af04aa232c08585ab0156122c3ff864127e521e685090870a2e426a320c64110f24672465c6af0bba0542357c5dd0fe61fb409e92c710f516663ca85012c32138426f86c90d5e232c2cc85e31cbe4c5c71d92750fe60a2c6d64e5f8f8e4e322ccc79509be1384b0c89d1259602a48838599262e09e471d4599ac321b2442f87c704f209fc71d911f21ca1fdc2cc48cb8a021abc4654dada23e397c3a748cb8b121e5426f84b70eea5864465814301ba36b498b8e3b051609e487d4e3b9c761d3c87348cb93a24b2c883827904fe439cb0d911e8d5f1abc465850b0b12426a465c85f21411abe280879509be1384364961910be1abc4658e810fe649d2740c85f2c321abc740912a9b5b090403b933b0cd2213c6d68de90ffd3a06743827f0516444c8c290ea91971fdc34c912b04fe444a357c5010a16587474096192c4240cc357910f1196587c13f9124ac4309e4145910f224a01dc965835f0cd1587e272813d25e5232e3ca84df09c21b24b0c885f015209fc13c912520661fcc87285998b321ab4465561d8f2a173c26f561b85d23712725c2e91c9548463b89210ac33218483b54138af200fca0992a4ac2f45142829152ac2b40b4822827b1d69584e0228252ac0358047915611938a1c4a739ce7322d9409e32a8b3a939f45544e79295204e0f34889560faaf64e1a77cc4390876273c4dd83f29dbf441c28291049dbb3be42828efa9da33b7c2828edc9d9f3b3c2828ed0a77b1ab4351861a803f007c9de560d8de240cab05c45d2b8e128ab04d1c5099523e636988f8ac0f1b2430d5605829202aab01c9bb10aa4a528d1c5fb234558068758291226d57fe10c95fd92f21bd2870d0e70a0a4382afdc46110f957e6213946aabef49a411251ef9bba49a454345d38ba647ba9afc375082e4d7aafac46123d9220e3e1871c8f271a243c98552907b1eec2b247c98f9220f444155f388b2086aa04c07d239949c693885b0a60f5024983555588f62412a51c25904b6004c3918946a8770d8ca1d47cb88ce1f2a9fcc4752aa949be0a194a2931b117c4c6491588b24fe205ec11101791f863f0926e878f24541e344c5895e1312481c47312052276a46889ca7ab1b6c9ea492f88ee24ba3cbc07b0f2d266625789989b77116c6dd55f1abe235fc3318c42abe3199c3308c46abdf11dc686544f88aa513a885c28f04ee442aaf6cee32b4557ae42a8646abd311ec53451d98da6476437b55e788b60872af2c5632b415186a30916cabc7576c5a38655168557865a38b09279a29f2aefc6930d0213fa946c4252519577600e801301d1576e32d866116c94b4e12092d2abb3376466a544fa89e08728f9c17f23e53bc6778827b21e9575e3ad84e2aad303c4ab455d588de2a1a900c46f2401574e68693cd1a3d57464dd85b09d0b03c474255b38dc61922ab0c01d002603827d3ccd5279a339a7d1c6d511be23848bc8993044e04a437c4e959f463e9c74a812b1e5949c66fb84fe9c5b163c7165135ab6655821f8c3f10c8d0afe15f87a6a22f44d48938ef3053a445a15cc73b057249c2ae7c6d323c156de22a91e09e373c1cadb8f1aab9b1ab4351861eab97116c10d55c984660da2abdd57b13c523e647c86f8a60f0fc498393c2ab8f110421c83baa7cf4de49f38270ab8b1b4c23891e09dc309dc1468ee0ab7308fcadc55c38d26156aae0c4711391485e22e92169cab111c1ba8e54ab7f308c8b98c128be73d547a785731e95060e2f981829b73116c6dc54a78f8a529aab0d56116f956f650885bb1415518e3719462ab77115410e55b984860bdaadbc5071e1d56d635c86b71b09564635c86b71a5555b6ab683532b2156ce3338661170156c63318d90ab5f2dec3318bdaa3e717dc8f955ad8d721adc5f44e579cae1942ad5d1c709b613743ad83bea26b44d414b82991e3544d677e829b226956a6abe8bd8ab4f569c623865d1b15569e331865518910e9e23183a6ab4b1ae435b8b52ab03116c1a68dba920b1b4c4824e3fab0238faad1d0c721ee09ec77955a18d9a164aacfc7bd0f86138a771d59f1dc609dc769559f851a0a0485f427584ea191aacec0c7154d566e5c38dd9172527deacc89f7068627c2accc35106962a42acbcc9d2b2b3764633559381b600ba0c1c3770305))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c052814911423b443b28ed30a0a41ac76ec48f20b13b4e834848f20ad3b4628087ad00464a7c00d91af014a25f425c84b710ce21842f486210c9a452a3b2c97d097212dc3b2909291433b4425c88a10a3a4232768c4b70a0a144483f4ecf92fa3b3c25c85050a2e4222767c4b9096e25f483d850b20f1372637086b2939b2ca42608b2e92fb1ca400d897d04be1ecc12e497d8972422c00d80230a021eb405284b712fa27347688149224e141c88d49cd92fa006c01185010f5a029439884bb096e37244e685010036008c3d680a5096e4b8c0a487f10bc60be47ba911b1dba44a26e4c50112fa006c01187ad014a372497181490fe255ca6e4c7ad0a021cc401184bb096e27364e6813d0fda49c24e6d1210a06446a4bec97d1b921fc44e64dc9896e4274283907c92fb0cfc01187ad0a0212ec25b8dc91da24b8c17c897d1da6451c8b18f950af24694555497d897212dc767850712fa0b3c8a44ecfa1d20b348b14dc99d9e1fac4e6c01b00461eb428080a70e6212e425b8dc90a0627347768277083e251c8814dc98e62008c8198277051644246e491329ddb4364145912e9dbb15e45554ed38a0e0a3c86c4ed19da244fc283915c9da3143428191469d9f0cfc3ff801b00461eb428085dd014926c60ce81a115151eb678a87ad0a2644ea450c4b9096e41e23d6cf0d0e5200b400d84b71e1e3b3c7838f1b0fe21fdc3f588b11e3a3bcc78f825f03261d1c3cd8ed31d4e0b343d689b11142584c14583931dfa219c7904ecf897212dc786872900363c0c3f887f71da222c412f88671d9e3b74777850505163bb2777c28b1ddd3c0e25c84b71e0614142888f089da34d6c787914b1e1a1cc439484b90046006c25b84bd0fe222c443d825f0d3e3b3c32390b510c2251c76e82791da13c3e419914c9e1b3c347874f1b897212dc78d514d896e12f4a6d514babb62dbc32b8b6a93ab12e425e89d49e2303245554f039e061474788513b896e12e428f90789e2b12e425b8ebda0fa422c2848ebc9e1f12e425b913b1e0e3c3c2818f14a27712e425b914b0a1e146c89d514b897212dc89f85092299156625c84b70f321a4c04f8558a16b12e425e95eaa15b067c7df4f2b891245fa6e7c6df1b9d095625b8203053241a2006c4b921263cac28084ad0046006c284850521364284763825510ca21ac85b90b520ee1d2440387eb0fe20294053924b216242b409f81d7203e3eb403383cf0c660032895c4b9096e44ac83c850d20fd44ae28185192119449625c84b7210e140c8494f2782e63f5a786cf27097212dc786511f8a425092786cf0d1e06142c7824f0d8a2e14147864f278a3e3c9a88ec23b047a225a883c359240d38a6714909a9c731e642ea8e38a20b175c87050fb81924cb2870c4b909761b9c87050e791c625bc30250e1821216ba809c45d094d3ebe23884949f0f288c2c68b009f0b16e47434f8393de16fc53f4f7f89724634076810923a229f2714ce290dfe1c048c84f2b896e421a794ca7d23ca2c22793c4b9096e1494289913889971e6405243e58c02132a0ccc1990a323fa21f0c3e507c105160a2941a9e4701dc94f4f138dc21c1a4e7c747139d18b631690130c624242316c62f0c5a4072785cf0b1fa217ec7ee4f0b8bfe17f48414ef78d1a188206ed1c701ba3712774c7850b612506281894128d1132602284c893831b1c4e04dcb80b2372ca004edf8406029a261c4c32352268c7d743c180ea0f0276bc53702925612358c06b02461ac24cbc3e7132d3a4e03592b2939f00fc4e74001934626848d491ff00013a1e3cc8e389d03078c8184e5fa92e064271dc869094938ce02a92e49c07052405448ff91fe099a31ed2950c7a26ea6d6c4b92a49273e2bc84c6938f214432344c38e8a17ec2b984c29383118443f497d92fa141c2888f8292fb3dfc28e8f84919701dcac144eb911a4e1a000c5030ae61d1c2758001098d21e63cd82d30f5d208e7578295051240a2402c0491c051d2e22394d48e2f05cca3c9370885f117c1b184a6862b125c21783148d5f11bc36a91e08c871194363938e8c831b8424182308c4b06748f2840528f5094e2b189c6808301043a582528b3f40c431787170cd6208c4e0897c85db01d4024862484ab14043ca88590eea217c12a801b002600641768057009a1904b018271128e167c6ff87f10fd60af42b287a72b9a4752320d61904aa0bb4026886100b2122a2cfc59f0c824554287915e8c83144c29291528b3f3c8c78c850b1e25122e9bb828510f10bb612a801900361e543ba85012c32218442c885f05da232c024804b09164bacb01884d10aa190c6fe82b926d21cec2cf813d0fe602a43f0958f1b7e0da22cfc3bf0c421abc2cf8e3b0a02145c8b3900921d6273c1c786011a79167e8928599851640ca245c6af22a644f428b915485db0954280961910be1fdc176804b0916580c320828b0b3d122e12a82ed008e1fdc3f8804b05f2217c00c801b2c32166424586408b3f44ac88f8505223916663ca87750fd61fdc3f8961910c24bac2d1884d066e17742cf873b0f4e110c21e84a32aba43ec13c90ca85db14043fb961910be16646d642558f2a1dd4280885f04aa201446587f710b258641768dad9b5a38ccb018e3b0a3e444c140912a9c77441413f911c9c6744f428f91549b5b1fdcb0c8f131dee) (ReplayFast.packedGroup 6 0x29dc349867d0d12291ca2081cd166642b45974ac9911a2dac19f87e906ce0d941af8b29153e2b24458908f05522b9447280d108b60924a2a48c38842230a78cd14522a6142478c4a23a13616962d286bb144616e43e795c121d22722894c45f268610ba890c6bb16522cbc52380c9223f198c7764a238b4a1f9c45885b90baa288c74ac88d1645288e3d686d3111a288a580c88d140d288e5808ae48b4b1fbc3f38b6b003600a42ea85dd0b4a038c05595fb0046006c05288691d2a288a88dc34f04923d7a888c0ed22ed3cae0838f2aa21311ec8ec91038ca63a1a874c47b0fbe2b2285ac0bf02a142b60b990aca14b05cc797508f897612dc852845b0d76423c10e50a5953e3764594509d817e053a84ac46d092d423e05f91a4a11703247a74b1782e6402252dc6bb14c126c64d88b17033e29ca51fca2714b628fcaad8a38a1131aec22a86aea0fb57f4a664f178352512a006c4b7001a421a782c4b9096e41f478b85070a2a3c12841c0c91ea141f625c84b72272447c8a7507ba6e205cc46d4f21805a006c25b84bd0d9620cc790501b903639827c3c96113293b462c284949c1703447ad4b6b95b62264a554b5d8cc61bd459cc97926e12bbe34687ad137a2c8a54acaef1bb22a5258ec6bb131d2c0632986bb0dea264c4708915299a291c3468b2e957705d43124a618dea25e448a4a238f5a41ac50548eb91d61bd23b2c40b04920db4a88459b84923f2209bc479026d0bee41d868d1c15098625c84bd0d021b9476842559576288c7c3876514c2095425d84b704c2116459c8471081e0bec49a88e1042e0f7c05f859b16b92aee3b28a6104c22ce455d83ff081e2c7458091eb28812aee5b58261167211c400d802d0052008c56d94771cc2560455d4f21a3d6062c3114e6188ce1f1443e4b6b96d6098459c876514c20ffc41a8f0d16392dbe233935696d709541308b3908aa006c016802900462b6ca3b86c10436238c46e876514c220cc80d8b6a969b11b42484adb8bc625c63668ece8ecb00b4011801b00522b6c5808f8708ca1ecc8f591ed15762dac13086bf28ee2ce46ec89710ec92b6e5a6883315b62daa303d4cd12e2181a5a6cadb16d61a348a64adb88b209541c08f0d1e42086c470893511c625bc1308b3908e21d9420682fb84c22ce417d84908ecb095425d84b70ab22d343b286530d022dbc2f6860509822d743e185e32b410bee19f826116721cdc398872900361ce40148a23069636a456d8e61056a226423387c501c60bea835c799284d406e12a84b9096e3fd45a685e70f32155c99185529feb19947f7c09103e93f8e49a8da89f2b0d9c9a94f75898241ea790c4b7097a1b0435f8b5d16d61a348da4f0d805a006c25b84bd0326062c41986cb29c52c76204840f163a2c04758c3751d8509867908f0d005a006c1308427031509867908f0d1602107458e836d084e098274ec6cb151f1f149db42619d623c841ff8a8f15b63c34580845904aa1cc4011801b04c20e5420e8271163a09947f7828d051e3a747fa8799014d09867908a8f15b63c3458087290036107412f8b1d04c211cc15394ec84c3098422f8eb12a0d09867588f21151e3c34394801b04c22aec56d8b0104aa1cc4016802304e209241a090b91fc609940c5841b16393c860558eb1867e2a3c56d8f0d1602116412a836706c657d45118abb16ba51cc06386c127312a3e1ae84811e1a2c0412a8729005a008c00d933d0156129c55d826107fe109c20e843d14c2062c58e8eb1292a09245478fe3020e0d3c5114df38f8a37ca786cf0d084611741c0872927623e1c055844106c2398e41a8e629e1b54d4016801b14c20634211845d04aa3f3c205934b16393b76241882084ab09545308edd02e22c0276ec25502d618047864ec3906a387623283bc8c0312dc25e88410d96188a12acf9520fa3dd459c8f2109721a04349868d16de2d345b58e1d03f61804895825509822d740068ec30a0e174484a4ec3a0d642240a48edc84ab12dc83f907b04aa052482b4601897212dc432885f2036180480890790c66421270ecf210d1a2dac3498b4d1f2a12e425b87310e52008c00d90830c023b0c43293bb1c3a0cbc91c5083897212dc83c90691d6e145414b850f20fe415c3fb907a9f2b420c7904ebf8a123afa761c4b9096e3b0c7ca908ea107420c1c081fd0e52006c25b86810d261a344348b6f169a2dac80d825f0c020e4c8175083884a2c0280dc4b9096e406c841908f0a0e18cc852885f216541f6790868d16d605ec7c34f958a12420a7bacf2102d600b4011801b0d26109c0558367014a118444f931b03a93c863d68b4d02d63c3c5b5817b160210947c3809f041d3c7e8ca821a9e3b177484d4f1b8f32200a006c4b92126003428390a89e2b2cf40688aa49e1b2dac0b98a6096a72d4c0b98a509e133b1c13d90529e0f428484385fd1fc13c0e9e396149dfb1bdc37c8f852bc53bbe2df86f893ab210c4ea44eb8da613aa776c1732bfd3b4e3d68e87164538e63d68e3916453b3e25d84b72789372636384bb097a08446e4497d851e09dc88847ad92fa3b3c3d685010046006c76984272c0a0292769c0230036029a4bed35b12f93b460db864892fb1d944be8b390cc23c3c59749bd86ce48ea461c367015522864de88c301f11d964be87ad0a0212e4011801b096e)) (q (ReplayFast.packedGroup 6 0x12ec2ee85ad0dc607345a3819f203d155e44684b90bae12dc3cc8a950aad2b963738ae495df1bdc3298efc95cb08448828a4d23221ad4365845514d22d0c59c8d98959f1a247874ac98b72373a006d12500192ace0fe84b9097616e4a054aab88aa3eba54ac5e703fa12e42d8813d220620042a890a094a3470ca1f441588fe1052516d051215e0c347d549f58bba1c32300c0ed03fa12e43004729890610ba034c06906c61ca400d80ab0846097c3e291289193179c2cc46ff8da63bba300c5dd0b61075646486f480d31bfc12a95f503aa294403485b90046006ca9a80a1152a1b4c35d86f5132623843008a2d13ea3bb45594a958ca641ac5344a518bba01a2300c45b1bb2086c528816b16a605c43008a9486b70d6ca9c4aa588b64dc2534c6530f5a2b2220ac41525b5282e48a94cd14ad275e23e8a868e734aac13d829522291cde784904082cb059422644a393ae128c145828f04ee43fa251c4a304f243e2398c79910e90bce5b28daf1625075644f81d50e621cdc39c872924760d7417980690fea07f425c9411276d270623e8e5a83ab01a491d81490e5200b401184612636109c6f0889f088207547318f0c91cf042c19b45998f3220021f1c02300360292072c4b9096e3c62034d5f50dfe09540fe87310972008c25d806901ca289c386927121c203b41f1846110fe21943d68aa5167a29f42c891d087c71bfc12a806901ca289c1b388e681cb270484b806901ca1fcc1f187ad10d602aa1f1c01b005203a40fe87291e2a3dcc7c78f93110a3e444308f7b04ba1662072c069005a008c00d80291416239c1b3835d1c82039405292d320663c1478a83e29417270403484b9096e45448a191610a0e282c4738729005a008c00d802906b64b4c12e8e3094172cf4552801b005203947c68a0a93831ea40fe84b90e1a4eda034c06906ce27024facf1113e929963a39412947329fc6ec8a6493831e64473c1fd10011bfe0fe935b097212ec37f870111cd1bfe0fe8dcf138211849ad86ff2322111471d49f9a0663b8477841fd83fa273691e82548b4b4eac44486d71515155685d90c505023b32251d0f304fa44621f1cf6d04fa3e2a1d1c5ed02e60c5619d892c83fb1f3c5b585a5062a27340fe83a30052006c07186bb0dde422c59443a39422281c35c86ee83fb1f7c4e683150b4a2dac25b81fd142254d450b80691eea282a0fecb6b139a00a400d80e30b4a12e401181fd02364634722837f8fd24eda0fecb6b139a00a400d80e3062a169424186e7085e08c41f181fd0746128a0fec37f03fa4ea2251c7ad1e2a3e221f1c483085e2dac4e680290036038c18a85a50ca61eb41d18f151e9d0e8e241823106fe27342d284b9096e2aac2aa934701550dfe4e683150da6169425c802300520dfc35d8825023646349db87e909450dfe24182110e6e00b439c8029085e118441291ad094a0b043f486e7089a57ec11883a307c60dfa4e6c5a521c22dac2d286d3062a27344fc888d14d20d9c35d84a388c254d4a7f9441159e28e42118ec30882128a567c6530f5a3a1c564cb430cc6293251cc6f51322264c8bc88e11592295ca668a389593245453691e515bd29a635d8b291da6194c5238f2114c22cbc5728eed0f66034454f4a23890646b24fcc315144527364fc888d0d7627324fcc5a5062a2dac25c89f901da46344de94b90ab22bbc4898b2f147f2b9425b8f0d02f640024fcc6bb13f245e44c889cd0b4a0c543698ac90dea48ec3298ed293f31aec4e685a521c22b248e8923b14ed27362d290e10fbe0c5436987cf2af64eacaf488889227273459146ef911a570218ac5a5062a43843778b6b0f9e27e451f8b3d14fe1eb423e8653122528fe4fc87df062a1bbc36985a50f9e12e435c85bb14fa4d249d591d913c6194c4798f7f044e0894076819725ae578c419920893f31bbc2d28b6b0f9e1f7c4fc8a7f14d21ae488449f98dde16943e7847d2206244e35d91d8862b1bbc2d28b6b0f9e289c18a8a110d721f7c88489f8862b1bbc36985a516d61f3c25c84bb0b7e1f7c567847b111227844f189e5122623cc49d8e371f061b9c2d780ed147e2ca41a58314955712e4011801b096e1fb42ab855303f6028251fc7cf0dde1b4c2df8b6b0fbe2b3c23d888913c623cc4ee88e1144e169425c801b096e00a435d80e327ca476471b8aab08c2194c7c183630f8a0be47308555090612a425146ef8b4a2dac3778069144f56f42df85c1167901a625c8023003612dc743879900d2155a4d8cb010b7e2ca2377cac9111a16945b584b9005a008c25b908f24761bbc52895352a7251045a98b0d1362289c59e90e114fe072c0ce8fc10a063f0a513c67d1d0d26c65868a510e6200b4011873903a2215c5ab884903423f1a377cac916d61694446908f24763c842d28ac916d62234847923b0b7626c4a2086ee93634384a9a94410e62008c5428a7d144e54e43ef81730f3246fc85646ef8b762b2491d86ef0da600b401184b7044226c45268b4302e654e40e58b091e5206744768fc111c215d410c49b188fa0884564923b0da6169439880231d0e19f43cc8803147e4bec4d84a3f8e52006c52b95390f8a28fc12e8423106a582a4d8c9b1044a23b485688e102e637643e28ab293630884a9c89b0a15b3f347ec82831f95423e016802316523b4c2dd90e11646) (q (ReplayFast.packedGroup 6 0x9ba001c00323010ae600182b89473000c74b4a2780064f020dfc003037d286e0018ef4942f000c7d04a118006549a505c003286509a60018268940f000ca2d49ef800646224f6c00326d127a60018dfc93cf000ca0a49d5800649da4e6c0031d050436001810c8b87000c2e1489d800622724d8c00328551ee600187b892e3000c7034927800637a2489c0031bfd071e00181c6912b000c8db484580064fca3dbc0030f6d20b600193f081ab000c06a479780061e5a402c00324311eb6001882c8e77000c39d402f800600ba36fc35f066d19a62b191c6827f04fc7cf460180aa438a115c08104560fbc8de45a58096097a2cec59d1d72141475b459d8a3e144c83c45598cd20fdc136452f8802532a25ec357014912ee66780d11aa912e603b92a0896f1de499d44ad8286496a1f1c7df0ffd0bce23784550d7608744708fa320790b660b9821884c34c9c226425584920b6206bc00301ae564a0fec80503150396ad380e4834b000c3ac942a81df1fc443e40e59b1a363c32c8c4a818b0344a7b4069881a0d3424c4029882e488a00dc3ff062d00361a984988007000c12a86bb001a01a4349801b1322000c12a8029111a1b4c505406980362644014800304aa223436986bb0dee1be425e8ab32bc5006e00d802908e2000c12a888d00d21b4c00684b922f2276427588891086031411386fd032e50a435d845501ca2d1caf08631083e477c19f8309062e2b2a072c00304aa00a435d84b9001a2764275884322f2031437e8197285222343698693159e2bbc4c9899b11c224ec8b68aab02d61672062c9d9018a01a4006801b14fa1a4c014800304aa27644ea84ea818b000c12a8069003629f40068acf150a1adc3498029111a1b4c77e8a8b132619546d788e10b0a29cc8b694cd07fe05ac7588a6c803701a400687ad0d1a006c062899311c203945428adb299a28e43d98a6c81cb006c014800304aa03144c8847122f21b4c13040c5801a1eb434686810ca6000c12a8029111a1b4c57786fb0d6a56942dc8ece80470d44a3f401b8a02000c12a801b0b7225c4513401b801a1eb434686810ca6000c12a8029111a01a437d8991132626544ec896d12ae13ac421801b150a2a2c4f786b70bda36bc539841f004614040018255005222342e783e301c9008e53f84c10c06206c047852f0f1221ba00dc00304aa00a444687ad0ca61bec4c889d922f20034346868108e21b4c11386fd034a38dc077801b0d6e031200dc1970052000c12a84eb108600343d6868d0d02140444684b90046006c5b282f315a618cc20f9223014a2bdc047840d1df5031603380ed00060954014888d00d200343d6868108e2194c37d899113b21694275876b132625b44af86d303fa12e425684b713d216c42e78b57098212ec496857b0afa05743cd80c50faa26dc44a44bb8ed61a6c3cf86050c061f540ac8807136a49cc4488745007615fa25bc00304aa00a44468069001a1eb434084710ca61bec4c889d90b4a13ac3b586d3097212dc2f686330e1e1e7c3ea89b5124e130489e41a58f5a194c00182550052223437d899108e245e403486d3044e1bf403380ed13b21694275876b132a255c4c9896d03fa12e425689e7142e286c35b85ed108a069431985b10e1e173c3cf80b114221304295852d0c0a180c39f803527110986300822680d301a410886cb296501a64e681fd097612e437385ad0b7200348c3823304c200a444686bb0da600a423886f908aa26444c9899b23c22764470893b05e653348b68faf02d60ffc37780691d860dac492830315aa36bc561406995f636bc56f402d820e4faa014c00d00d2156459187ad00521a4412a402980d2156459187ad005a003400d84b700522dac3468b29122616ec36f87b3153e03a40688f808dbf01a42ac8b2316d62ca42dd800d0f5a1a345978913005a177451f4559805a1564006402d801a2dac016868d1e1d00b60348a07003600a40718b29019201a400684b71e96244c3498e38801b01a4006802d000609545808f2116d61b4c44689b12241000e36f86c7232210fc44087a9000500b6016825526b638a4016825503fa2b22311c4670f8a47722c2c6bb1b321614555402d80d200b400d8f21031a188c5238b2f02e63f82311c02d00363c840c684b713da194c53486231e0e295a311c4710da6115435d95031626264c4cd88e11276188c5554b138ca6282e7c286f893db1154016801b1e42063435d800d0da611c46cc91df1326266c470893b14162aac311835313d9188e1ff845526e2102457b8eb1162512f635d84b7097a1b2c78788330ca6188c5af816b161b40844c94b09856a0d5c19c4ae588a22b9245fc4950d7222fa572c40f09292a560b995ca94ef12249984a4d92f23662380d3d724660c248ec45578dca3caa006cf210aae140403484b9005a006c25b818d001a291c59781731fa23f4c48985030bc63f52006c70104aa223400685568e03155c3d685db03fa1c046e7455780d207f401680230aae09549ad868f0cf21a143298b23149a2d1c5a185ed1b9229f40e6846f033e12ac80c8885203d155e0348557164644140348a7708fa291c0fe84b9005a008c25d85d7281e16c40e68b330d7603b432e819f150e503480a901911de221434488a3119e2cba2abcae50aae29f40348e95149a07f425c802d0046) (ReplayFast.packedGroup 6 0x524c9d547bf8482090c2448de88d071b4c444458b8cc629a20c8c8a729ad046e6fe811b0872091411f84232745046e6fe848108fe120c08d8a6314d629bc5338241047e0d0413282492171046e3df8dfd090248ec08d8a311521046e6fe8021090648ec24080270d06046c00c819101422704120823f068209942c590b901e209244fd49c180320084050824113e2508451441918d0648ec6fe84810042009c241811b08fe0064015823f152e2b744ff82a9068a54d422b80f113823ec40c883891f351a0e3df8dfd09021a0c548923b146311fc2408ac1157e28c40ce8a3b11da52a251dc47f09022b04202836d08ae246c0b883988d0728ec4708dfd08fe294c91d80a311c254d43418afd299a2d9a341c8e11bfa11a43418a951cd22bca54ac6b7155e2a5451a4a5395ba54d4a668b0e94771b6c6fe847f0e5600644768993295248ec0518a53163228eca9a819f161e2c5435b86630bba57d437a84e3161616ec58387991bf1294e6fe846911da48ec9788a35145254d45578a529c031b547424b4f833a407a575c32926691efe40d8019004e37f421c887f0d9a03a435a9535090211fc24184690d0600ac00c81930f7e29ac56e8aeb01a2579c46f917924764bc451a4ad186da51623dfc4571c022b445878b4f05521efa700c457047e38045608b0b05524cd4068817b11be4ce47984e0188ae08fc1b68aaf159a53340bd80d111be3cc4a6e8f32955f0db422b8a938552249446f94cc8d0737f423f84831526298c54b8aaf299a237c8bc92f1247628a22e9c6830ba537fe2ef8e249bfb090c122846104c137ce37b89792bcd37a608383328b6b16d485f4de19dd609ec8794b6187262bca59fc5ed0c0d2a063318f26949340248038885200925c67e48fcb04f63a621dcc45f0032090c11f802706c60ee4adc459d8b3a3af2411c8231d5e413413d90368e673854a5445db9092487a0e6c84907b5028e9ac935b0d0a0064347802b0d22064401080a3039a29244b88a0909ff022c74c41cda6b61a4401586850d1e006401080a3039a1ccc33c84ff0e5613840c8823f0bb628d40bd8a808bb708fc2ed817515032a047e985091fa12a067518ea11d36141c754886b10ca3a7c1c78eaa8bb727ec0468e00839b4d6c342802b0cf2006434881910d1e1b1c010823f14a62bcc59f81cd15020594595840f0bb6028c509808d246e21a475a41cd96c2294c010802b0d8e08840cf81cd0bb62cfc52980190042028c509808d1d59373e20894949b93006401380e111324c62581c403081a2c0a5b2c1bd252127de44b91f891fb1164a81462f86b237ca24fd06f20ee1bc4836441793ee0c14562433d823a105c47e8b6507fe0f1420e8a9b06a618bc24f833d14c523f647e8417023a2d9600c802701c22daa5abcb5716c92dae120823f1e863d1413c8f4891fb105c08e82410032008411f83c511fa3d0c7a2834f0c5e09f413d8f531d1a27444d287f70fe63d347a58f4f12823d5247ec11d0032009c0704597859e40e41659060859f0b4c167902a882f165c063811d16d6372453188fd067b0cf4514808b048208fc00c802101423abc3f68ec710c23b044428ec4867b0cfc08e82410486105c20d8a9306d22a6c242846f08a2124449991790fbe0cf407691d09b93047412080190042091411f849f2c2a22dc050449f890e084408e919d093e57225b5c11d078a2d945b5862f8482410c11f902b0482417c00c802104f63acc81183c3014a02844e889a5201a417428081ff20b2415c036862f1f9a1d344cc4b6b8482090c1a9834915362a44240937496cb090411f8b53a05a411413b90548b2f04741208019004208fc9e380a5018e0324553859720be2d5c2a7812f04fe41222cbc11d0032008411f8241278e029405f8b53023a0064010823f04824f1c05280bf04f20a4c2cb904c96af090411f957f20852d4e8148287206e165e4d2854f0fe6165a47ec0bf023a090400c8021047e009c816904520e2585413b89d1134a029482a90690a9e3e94836811b0aea0c9447e959c87b70db41ed4b4788024df24edc6a30f4d26c62009536810701ec041918c8c830ce44d88332894b16345f344498672523408642e38dc613c4224416589061b84a0e864113b6084423093b9235a12941718164968739d41124b3d86ea105c1de469b8d8205cc16c84c111ca238c4b0896f0afa1a6c3024b3988da0d0c8694b3388de0d2c7378e84907b0af441e4b2f8ba249d2594c5c10df52c8e0cf865d05bd2c4e08492c296131224083822c96031f3c2d84afba5ae16c40cb8af78f9e490a577d38112592b9e32e86f68b9b17343844adf8cba2cea56dc6bb1b312b560638e7b27c92b4e22a80c721ba579a54fc88d153d0d5e27895b2834b0ad458483570666466c0d282f4914322843ea4acf88aa3c7c5554acb8c3e50b430d4ac9a2f21bf2561c46f156751ec1124a9f88e22412303c6bf02f6181a545c3e71c55205e3ba88170e75025e04e8097005d2a1642a81bd285129fe3b387410a0e1e3253ec2cf01a525c60b88ae68e5f1cb420c83750e5e1c8c4b84a7386a2391c8a044c98e9a17f4264477d8f421df439d4a6da1323eac0938ec4893704cc24d821c94d31adc37b4a578db611f48bc89d923a2222407687cf1b5506e60d781b901ad291e36a90cf0de928fe3bf832107c2)))) (q (q (ReplayFast.packedGroup 6 0x172671385318e9e4bca292d09f00f63f7c01a81e70fee3eac02f8087213229b42928093115e25a42e486f1216d080602f8093115647fc909928f20a24974857417d9f56017c04380850fee42443168a6d0a264a5a03fc013010e427c7d58e4b1eb2047c03f864d0c5a2e0c3fb814c80ff392c720853125da1fdc97c866912fd01ee7ef820100f601cc03f807d203a3b14848905103b2056401a8ecf207e0a04832817d213e3a7c2898edb129648420bec01321ca0e048b882c31c8242ac2a2925925f2471c3f690b30bf215b4857874502fa49244d588cc84033bac81f80590402427c2a292f9238e1844859879b20ca389c97b905110d626b613f90748f5f3b7c83a479b8ada17e472087ed22e2439485590af05860e043a2879b0f5e58444d642019c4e3bac81f899f21224bdc8288fdf1dda3b1401a81e70a263bc483282011db7392c7ac8063012604b476d499f80b214c44cf92ed0dba4be2778ceeb207e3bb47628e2725ee3bbe14090509ddb194c02c8549014e169497c8425107621c2775cecf20a23bac94090651dda0a34762804d01493bb694090650a923b82775c10b28113b861468ec49db71fdc84c4eb19d6241d2767c27720ca26947674ed38fe642aa768c1eb03ca427c9308fde934b01cc09e89a49d9f09ec762460b8c16476a766c86b20e93af628f8eb190d6427a755c865216539b614e8ec49bcb4c24857876320ea0a4c81f862b215637942a3853b0a9a421484890990003000453f4de5852640fc31590ab0a024c248578d6d0a86586c6e28de521323d6416189a30aee26a47364d6da13e1e2428090851d5642442a9876702923ab48289309215e35b483a8293207e18ac8558de5134626848d491ff127a185c7ef83c1203935b698490af0ece35b40248fdf127a24fc8ff861724f240747d5831f151535b66b6902303ae07fc80e90310bfa3f7a757c07700964b22756c76704fa0a1c81f9075009618ac2549023215642cc80e85fb0c2e40c44a681dd23523f7c4e783ad1eb20ba47da4eab8a0214dc84c8eab20a21da413e8287207e41d431584a92156130c8594eab80f21d0498492a9215e0c043b181990f1a3d644d189a1131246a44d9893d0faa3f7c3cd81ff215641d41118ea3852640fa74fc07b00fe18b274dc84f06fa0fda74bc6cb10661c743de87b510fe21b421d878f24361cea129c5f104a53a563ca94ce83a30d648cd4017802e004c0e84e9382b20f3c0ed81aa9d0f012c93d4e85922a25e456f4e8382d6087a0d2c48508760dec1be80d5034939d622a91de9ce72154a684e6f88aa24cc49a917911c21bf40ee821a84d312141344dc7867e371a6ffc6c91bfd0b6635f82d887cb010c1f24e6d8e7a49223a5c4410e95391e1988e4689430d8c25046ed8daa1bb26fcc4651bf1174e36185d2902f091440b4b65883e2d92731c6cb22f90f0602483c08f93154425c450d8a1a3a4a3a9c6cd0f9101061c980408b4b1d4c2d24e5b88b6537a188c47b062110c622b951a871b116c1c6430f88620c3a72ac2112535131602184c484d3523413449ed8dc627b2497c6d7125d391e3bf93e6857327a415c442d888239521c1c42d0705128623384a09c8b032c9324e3b883e540204ac5d10dba025410a821309fa035c01784d723f938e62b185d11bed38c6371949c962b0c5c4994a97a5520fe217dd28d1b8a0bea531ced10ded0b3e19f82cf14a7119c52947bf88722602167c241067e046c54d8b15068e27c454887bf14c6115471882cf090a101c54b42cf859e501a718c24104860cd419987cf222138a68e88309275538961209053047e4104183830d20ce3eb409e827b1d8d37e6122823f274537a6360944e9b8f090411f855504ee0a3476d4b198caa512a56bc81b13612b06200836d2a65294e3e295b88c5f465c82844cb88aa11bc36a9089092e048c73640e3847e038c16884cb082f294c20b44cb81c608fc168811d0032009c0709452882f08fc08e8019004e03847a182411e8a008413d827d1d1a132c7a943c7818e0cf61248f4285a3119c31740e3823a372407180a307720f1ca29833d023a09045298df91e8a105c1688b350b1a2adc58c847115fa10046dd42d1823a09047a284171e8e08fc7a185bf0d7237a47a787ef0fea3d5c7aa830d05a22d9c56243c787720cf407180a328a6371c6fc83c715ae2b14560959908d622348694df99bf22d6270ac45316cd0f1e1a286c108b637644c788e1114e16fc49a8b35078e2c626e3ca53156e2a445538a9b0b7e0d2c46291e88773090c11f84670f8a0bf2071c11d0032090c122802708c257d41dc80e30236294c6e3844d093a2daa6d3c241047e3d0c6d38f44914b03244524e0788aa39ca6fecb2b0cc22c7a5b3c47116cd37e65538b25159a223435d91729bd32a6c238888d24592c0e22c83de95bb2c0c570840715b92d9e44695ce962b0d4c1a78a9a961f3d447a5851d1ea519ee33d9361036e08bc2d1864c96171f9c3fa83368147190c05148a59c0203c44524b07848208fc827903b04fa428a579c1f90406192a55fc41f29a52a5622a86c1043529be32a82de94d7196c59d4a6785fa1fd417a4a53818e032455349c186ca05422cbc933126a249447082c92bcd0b3e499917913b22702166c5971eaa0b3c7a182cd1e8d28ee36a91e494630d0c24849c1a3a2) (q (ReplayFast.packedGroup 6 0x1fb42e48a2d1c0607fc277907512aa0f3447f407b806a01d48538277207e4ba44d64075806e3b1403d854300fe037403a903f051e419407b90d720a103de03a919681bb01d481f80371d8a01ec1479065006a015c039827d027a414405081ff1bc901d601a8075076e42ca03ac07b0a0201fc8488767006e3b142a3909f00ea407430b8953134e3ee203ac75f006e3b1403d850100fe42443b3803500ae389c0af807503ee472405680dd20a2028412e825f0766047440283a5089a0fbc1158e2b1f560c0494440dd806a0a1c06e907480ff00dc7628e270e9e14cc03d90a6806f00d407b90a7006e40fc97490751c4e015c03f901d25a2055a03fc03501ee429c930909f006e40fc974907503d6021c7138197041a0a14828860100fa01fc0bec29720c9055e1429050806f00d402b80f7214e00dc848870304f6414201bc037006a03dc8539261213e021c289828d04f60a44832905120ea4a049318fab0fee407453681e102fa080207bc0f7006a06e403d82390a7e427c144905102ae42443b385010ebe062471992ff010241d42fc8e81203908e60dc828920a2055c03d8789010e00d42ad82950c264bfc81f41b980f600d42678295207e38cc0dc418983120a6c8324189806a015c713829d052a41d4964903e82af389ca0080f7852a40fa03dc03500f641d406e903f052a09f47628f2320a103763af8e3280f700d402b829d05260a1c762903f20a23a1c3af92f90312097a01ac07b214e037483280f7006a41d40ab829d05260a1c762903f20a201349268e870ebe4be412e825f00ee0b9c25e935f1c55055e01a907501ee01ec85385471cd901663b38239212100d607b80dd20ca01ec8538fdf1c4e055c82885111d8a149401a903f00b21d7c95d94012592383c12e909100fa02047ac82e10a2a3eac80e8a3f023e0764308452582ae414407b85111d8a01ec14a90a68a2301342a3820324f5055e03d90a7232e016406e90651c821d7c12e80f700f6429c1448ec50a8e481492d938d238d03de03d90a71c4e03dc76281572122144481f940105124142288c07b214e03dc276c2951d8908e63b4876320a242bc04289d282af03dc762807b214e055c0dcc29d20e9055e03d90a70ece3f7c84f80f71d8a14a406e90651c4e0a5481f805925fa42cc2ff9035051240748288081259103de84f8157207e06e4848807b214e1d9c11c8743052641d407b807b214e1d9c02680dd20ca185c80e91af2046150c09e84e7a13214347d541b982ae40fc03d90a701ba419402685330372139c149907489cf01e4052813d014e09f48289309253226ec07d8af28473013406e906500f6429c28085110a46424484c81b980f205240524157a13e0374832807b214e055c288852321223b5c84c415781ba41940ab90911dae14cc0dc415781ba419431590ab0ebe383c7ac8157009a0974161807b214e1d9c39e878d134626a438841b981ba4194315875f1c1e4be487691c682af15b42bb91c70a86426206ec07b214e149481f8157037242443b382390c4e037484f851109da139a06ec0dd1f56055c0398525207e016403d8541214d08e603d90a70a4a40fc02c815701ba3eac03982390a83151c298c2990f5d13b64a989a71f7242cc2548540847301ec85381570a62150c84c81b92122427c288876701ba3eac292903f00b2161c25490b30e7e1e344d091ff09da407481181f9132e08e22c3d0a70a830a6483a45318a4a40fc97c91c70d924bd4292903f25f217e40dc909100f6429c84f851101ba3eac0ab80730ebe016430690b30e7e21cc8d7825f014e40741c081d70b3d06e60ab8525207e1d7c02c80dd1f5601ec71385330c9e471c29885a90c2a06e443945318ebe389c3278533238e1b24305415782ae3b12292c07b051e429a06ec07b214e0374287c28f207d03763af805901da0cfc03d90a71c4e055c762850f00ee372c19790910efe01ac85780dd0a024acc375894f1eb226dc1118dcd215503768e388cb01ba4e6a287c07b214e08e61419050837301e48d7825d04be56140c188050752376a0abc07b0536429a094c6dd137501ee713823920ca01ec848874f1d8a3bbc713874f1d8a02144cf81b880f708e4832807b1f563f7c09490990b1215047ac803b02ae370c8e38ec503730a3481f41578b123d6405781210ada161c8558a7d116a26cc3f58dcd215d04a603d8fab00d608e483287511fbe16e409481570a4a143c0268dc309c215b42fc81b920a209dc81f93170b4a1f941618381107642ac85987130e2226ac4e141b99b8601340dc450f9fbe08e4832807b1f5601ac09485251d8a143c14090510a6221ac2a2c29720e914c603d82390b72054c76290651f5604a47ef8e27213e079c1468b7d207e081c02c92d08a4b139471385010a921514762909f006a0a040f39051012622ac8ff84e90c5a020493192f720ea0a2c81f415780f616e40ab41b98ec24b2c0a892cb00ee1de4120933b014e107c0dc8208847301ec71387f7047214c476242399fbe01ec11c87f721323eac01a81270a4a4244287886b20ea1fb47688611a51e42ba292ce270eee21ac83a8285052241449ff903e847301ec7d58fdf1c4e427c2928ec50e9e01342a48dc30fda424485784b100d61db42e485890d3205247ac9051014a00ec057823900ea407431681591f65) (ReplayFast.packedGroup 6 0x10c01a90850a9e14f484c9091242625344a091a92156375c01e856d1eb2050c0e94041808a010481f405f800e4144022903f00be09e483a405f8086011481f8035210a21ac84f84c9128a27142fe886721660e4c3894005800a42ba022c0371d8a16943d99316808700dc7628035210a1404021909f0a2e141484c9091008a40fc2ee9584808b00d48428043213e145c84c800720a209dc03f40438a0200dc7628043207e012c022909100f21ddcaef80a6808b001c828886b20ea00dc7628043207e495480e83cd00da4c5c161804b0a0200d484285030ee242643f5813f215e28b413388fb135209fc8328e4b0c563d6495190aa808721ac020d075000e09e48284037806a421402090751d7a010c01b90648087001c7774037800e41440209075006e4ba413d903e806f001c8288043006a421402290ab0e8e3f7c987893f23fe018c13d903f1c963d6401c81e7129222cc049811f1f5604b401b9098808b001c82882810fe64192021ceb10083001c0ab40378b46484c8484007808a01fc01b903f000e3b8201bc037000e3b14713804120ca04ac0928f591f56014403e90e2808300dc0038ec52502392c7d5811f1eb100de02287f70082001c7628035210a00dc7ef804320ca01947d5805f00c225244598093052e147c758406180c24192032c0450082001c7628035210a00dc7ef80430b4642442848065012622b48d48061800e3b1403d8544808b001c762909900c2011483a817d006e3f7c01a9085000e3b1484c851b00c2011483a8291207e010402192811c963eac7ac805f015e15d404988ad2352131c38a84c480c34264762813114da4a048324045800e3b14931901d00c200d4842851b008200dc7ef8043012622b48d48c5101b901060038ec5006e3f7c0f281d920ea498c80e4007806a421401b8fdf0086389c8c2903f008a3d640038fab015e010484c8575024601ac8329309215e01c406982d31da501c62ba874d117626bc43c8ed280d73eac7ac9099006a42142ba833f0596505c0a888b90516250c83a803d0786145c84f4041806a421402187f1215615e416987f720ca505c02088bb212226bc2d092a5215d01061698035210a15e4021866f282e141445d909f11ee219402090b2800f01147ac8035210a389c8c2903f0e9a01dc8e68779267600dc7ef92810662419485780072132168c3f89091215615e453292a50a0a26bc84f91c510ca0f948594007859600d4842812f000e4244975853d253a5344085806b213e080c145907480d7145c9814045806a42147139185207e1d3403b91cd0ef24cec24283c5006e3f7c023806b008a4a041988327027622744e892cb014242442808551035e427c80e806f00e101ae2a792e2808b3eac02380770ef24cec01b9099008a01ac84892eb0a7a029c20f929280d740740338035210a389c8c2903f0e9a1de499d83c500ee00dc7ef84e50a0601c484f85511dbe01ac05340718c5a2662035ce27230a40fc01b8fdf20ea08240358eaa808b011c01a90851c4e461481f874d0ef24cec03b80371fbe498c83a93132122140c03881fb213e01146484071931201d2035c035210a140c6288045927e0a2c8ff906524f24c2485740378ef2090401a8e27006e189c022806b1d8a1f2403b933b00924bac84f91cd090a18b40af81f7078237441f6802f0f2e45fc15d86a70d3e11340fe83b501d501ae0229099006a421471380870072146c038901d00c201ac81f92e90c020edc83a807d2166077c5368749012622b48d484c70ae615d485582231eb101ae0229099052201ac83a40718ef201c2022c0370ef2011476280ad0a9614d407b909e815b011476280f9213e062481f92e9015906261488ecc81f3011476280370c4e26ec3bc80f78c5a01c693180711ced011601b86270f92153c975909f05da18b201bc037008a03dc762854f1e4503de01a908524c6407403d8945237221ac433909f2166147c0f085fb0cd501ee01a908510d6219c84f8dd32165011601a9085006e4ba481f804524c6407403d8ec50f923c8c84f85010a7a424403784e9129a46a490180dd90ce42ca03dc03725d240fc84c806b806a421428d804524c6407443590b710ce427c37890b303c2468a01bc77920ea00dc762807b1f56037484c8a6d00d600d4842851b00be00e49548e77212240740ef929681bb00dc76280ada0ea0a5c03fc7f720c901ee01b8ec520ea01aca044071a0ea01ae7138291052e40fc832805522e2439418e83a5231500de120807700924734180803705da057c1e085010a7a00bc08e80ff212202b47d5806b250e13a201bc077239a0c043bc933b090a389c8c2903f0f92427c02490750482407491183f703c60dec01780ad006e14042a7853d2132424403780711f564a0403ac28b20c901c601a908509d225344a78951235223048dc8dd701f216fc33640378092090403b877926760dec0178447239a389c8c2903f0f92427c01a90852596029c07f81a5006e424497594d1261a4e1201bc4e50a0a19346a8824919dd00d6713803500ae00dc762807f212201d485392610a92370c84f8619216601c48288779230a1a64791807704e24cec81f909920ea029c1768029150a0e3c285862d1aa101c601a8075214e498484f80371d8a152403f909104c601c43b882ed203a18b403d9065134a))) (q (ReplayFast.packedGroup 6 0xce48e9874b087a112c01c403d8bde19d437184fb138d000e08b8111006e000c44a8e6280730af441485c30f5a1e5443940038cea000c42a80371d2d000e37181170cea08cc00185a326d646f473140038fbe16643718039007a000c08b82330bde19d437191c70082494401f86488083491c8de86211076493a01fc4fb006e19d44268645007e188402a89cd030643949b692c4807f20dc41d82b9265100f637185630dba0ebc2d640038fbe166411986e3007202a433a8003248e494482f88611e05000e01b89cd0426000a01cc5ef0cea4a544e38e488007044401b86750072000c73140398bde1b8c01e403784661f7c2f786750dc600ac010801904825234134833708721114234848102161b7401b85990072072c01ed2510c92169c365927c807308fc9468add0032090c010823f014a4c6417a8e3f13e2280cac08a0c806f1b743958019048608fc33a85d50b4604fc26f93190b3a0bd420b8a08806b17bc963875513d900c694a83f0805320043d0880280270fbc1f6844c800f0564033888e800b019c05783fa800300d48428007214e000428085070a32148428e909121323b1484f800520ca00fc76b862e800b001c8538035210a00042908ec50a0e424403c851d213e140402f4001800242ac00980051d89004e0099051000e429c713829b053a0a54832907500b240fa002c0012156004c8288029000e429c01a908500ee001481f828f0526419483a8d6d0a7615341019091213226247ac803d0d6224fc7d591ff063e4acc545806f2039001600090ab0026414403b8029000a42bc00390a71c4e18ac111875900964c548328f5904be0cbc17882e505321e1483a90911db20f843758e2b065a3eaa009c007214e0a2413e82831d8a40fc3159064800b001c853800520ca004c828828904fa3b14315903e802700148328007214e389c0098059261213b481f4005800e429c713829b05060a3c14c8ec520a240fc83a804b05e209ca000c007214e00d4842800520ca0a6c141828f05323b14828903f20ea00047ac866f14ca3eac19890ae800312a485980770052001c8538035210a389c1778273215e1d8c00090910a6e14ec02190988003001c8538763005200d48428001213215340a2909f03ae07e42fd90312039000600390a70ec600d40009084800b00a401a9085000e429c3a0800520a20a2413e82871d8a40fc83a8d6d009612a4101853b0a9a261c859909121323eac2b9850d0d6225347ac91a905d248d41f283ad1fbd00160148035210a001c85387410026001401b903f052a3b146b68077040626242a68f5903324262002c029002600d48428007214e1d04713800513a642bc3b192c900a23d647f489ce8027001c85390751bca39b2002c007214e00d48428e27003a004c03e8077010a3eac7629091053a41d495d803105d20b847ac8a3f000a273a018d2bb04b209741cf87230e4a0c6413782c107c100a601a9085000e429c3a08e2700523b1401c829b053a0a2414a906520ea414481f80370082426402c90ab0f1a268c8d48031139e15b47ac805105d2051ca5692c880b31d641758e4104b6005400983a9073e4abc18c872d05820f84136404180b2424400390a70536419401b8035210a00e43a0819914fe3d644d1804123520ec48554059800e429c14e90750536419401b8295207e0a248288035210a1d047138de705de06647ac4041800e429c14a8223207d00de0038059214d00a60149091006e414400390a7006a4214030903f051e0a4c832907524de3d64031909f04064b04701804080c700dc8288007214e018481f829320ea3c8c7ef828f20ca4c24857802921221d9c01a9085127a24fc8ff861724f240747d581f9112501860149091006e414403b8007214e00d4025806120ca0a642989075213e12a48d78f230c5a1884785864d1b290186465804b006a4214937898b02923d64020cfab0d624262014c03720a201dc00390a700824194014805f851e14c4025903e80530104832909f00be00dc82889bb0c4e4a6403b8241006a421400390a70e824a5495483c5014e02940de94d10052042c80e864b1f56019c2fb8999005e3f7c98680bc80bf001c853804b0a1d010601b90511376189c3c2929900ee090401a9085000e429c3a0926f05fe4a549548fab078a02f401f909f00823f7c02f804b207e0a4c83a91a7203a019c4cc405f80ee090493d802f037a01161bd816880830124176802f02c6192a01fd26f255202f418e8301252a1e1417f8fab137601dc1208007214e12e431f8fdf203a0564033803f20ea18f41bd802f00963a8a01fd26f1eb202bc01a9085007e12bc7138eaf24b640fc08e823707f500de00390a7006a42143b48037207e012c143828320ea4194254862b216642ac020909100f23b5c05390990406010e261909e808300d48428037207e001c853828320ca18ac85580411eb2273c49f91ff00960a1c83a91af203a1da430b909f24b64b040a484e6808300dc81f8007214e0a1c83a828320ca00d48428041095a050c8488ead213d010600390a72b0a050c1419064806f001c13e90a6800f00d4842800720a200dc7628043008a40fc13b906500be3f7c02081ff00c24a7c0548e0300f2050c84c90911eb2484c92b803c80c3001c8288045207e09dc83280371d8a017c7ef804103fe) (q (ReplayFast.packedGroup 6 0x289a088c0191b59043600c81be81f3006450d40f78032285a071c0191421038600c8a0a81bb006450340d5803227ba069c01913d902f600c89e8815f00644f340ad80322752052c0191ca9028e00c810c813700643dc40878032249a03fc019122501f600c81c680f7006444a40638032211202ec0190f6d00f600c882c806b006406a403180321eb2017c0190e7500ae00c802e804f1e6427040218d3e08c200cc027006a294c08d824100320084122823f00ba029c02f802b040607ec251885f07f22b745a9402b80ba00d4529811b007a028c59a802b0042009c00c80a7006237f439584e116562a6c122805f15c2092458f80e31406090411f90c7217e436413f84c1219a01f459240318e56006441988830d1a51f2015c0e3006a294c08d803d1406009c00c802b00c6027c018818a80c700d4529811b007a2a6c013824100320084122823f014e4a7c176805f15c209240318341158a489c56e902c807b00d401e8a53014601ec031c03516ad00f601a8a53014601ec013872b04820064122823f00c607fc101805f007a027c03e84df20be40ac82e8fcd20ae219c2fe90630c422d8203ec6cd0f86178c401886710f500f601a8a53014601ec01e406380c6009a03dc34d0149018e0108019014e01763cc8035048208fc82f4031803200ac122823f00b9009e01a8a530236038c120823f00c6009c50189eb0136104c765803101461e644358a1f1412199c043402780c600d4529811b014601f4013807b14860064015823f15c209240c581711f91009e01a8a5300c6028c03e8241047e0d34765879900fe009c52e8b4901223aca03fc035048a48940188413081a28d2013c23f048200d4765941f14a6018c051807d0032009c43580870de227e42f187f101d201fa043c035048208fcad1407d806a046c120823f15362adc0528a291d96104c3cc8031154621ac04886671de5018e01a8a530236090411f8063283e028c043807d1535021e1208035047e018ca0f8a530236038c0438a03111a287a043c23f048200d40318ecb010e02b43f8807e815b00d4043815481431b34a7d4087803208fc120803500c63b2c3cc872b010e1384529802701d21b343e185e32725018e01a8a53014602941a68063006a294c08d8241048a08fc59a805f15c20924056827f05020a0c6e380a11da902b6120823f1d920a5c14d8dc72182028643587991bfa3b8a031c0e3006a294c04d91eb010e0284052888300c5029601a811b153601f41674063806a046c120823f069a2b8403182491d1e0a047ae40a18d0e4dba04dc0350236280c1a689f0810f00d45298019004e220c074408588a22d9a03fc035047e0b3202ec46523d6063402e407d911a2ada03dc03514a6290c00c802b004e11948f591ed031a2cac0748063214901c60788f2c80db165c248405f884a489201ac01900fa01b4acf805f0e561f0c26f85d323d600d41b3836506be0cfc9ca844f00e201ea03ec03500fa01b43958241003208fca2981430e3a13843cc882280fb01b439580190e3a138a036c0350bba01b4af2805f00da00d42ee935906ce0d9419f8019004e03a403e8b2500c617ca03ec8b100e101ee5928a9b00c62b145708dd9055201de124945e80e311c4446807080eb1034ac0407195fa1034038406d806a177401a8365006a01b40a1807480db00d403a813d00da1fcc1af87e9048208fc7288da7160e394c03d857500ee2a9a03dc241047e40bc823827d20fd01de120823f159a0c34814904d208e092c3b1819880eb090411f87f3104501c655b8dbb16b101be0688e7d1bb101b636691f080d7056401d800480cb122c88090d504f63c0202fc06528a600d40a1805e80cb009c01a8365003203a47ad803506ca0d7c0328a9101a22b32032c035048208fc82990411c4a09f485887ed2151018e54d80d11649018639c92ab21860a24878405f848208fc39b4059832e51d202ac0c71eb5010637085cc806b028c02a804104820064010823f006a028478140558082038c00c823f004e1284afa89f101c228340688b6a8083090c122804108c212741304041a47a038c50182410032008411f8a1f00820284446873680871224a8c404181c6280c19f803d81c611541ff841f084a27fc4fd8dc908d60ee424889f1126a56044708a0d299a220c509403581c6287c50182410032008411f8f03014a00d40718a13007a37e44fd403d803200ac1c0840d02f6064c7e74035847e090407182451b621a2c4fd840d20e21fdc24f4031848208fc2aa8dc71bc1000e00180410dc619d401a8003006252741ac835d06be0cfc01e8e96806b1b8c018949d00060d641ae835f067e19d43ef884d008600f401a87f88087000c01fc7f50e3900c6001835906ba0d7c18f8031007e01063f9871c807f08fc01f809b1c2100fe33a833f0dba00f641980e310ee280c50689f107fe00e62388dba806320cc01e80310e6a21143f040318cea00c442a8e96806f371402a8620806319d40018111022e00c42d3803d0dc600dc928884d0e7619d42f78e6306460c6c1ae88950072186c3528e95074210a201cc60f09b2165201bc6750c8a3a5a018c117022219d411985ef0dc6191c9b588551cc622548de40038fbe00f437180370062042c00140318bde19d419b8039252a00c49b54039866e19d442a848524a2) (ReplayFast.packedGroup 6 0x12d425986d30d39055e0ab9535012a1aec0f395f516a2376455887b315ea37745818a55137a28520f3c0950d7612cc25a86d3125a2574a6681572a6a12bcafa82390de20804331827b03ce15ec3d488b1146e26f44fe427b949e08fc5764239abea025435d84b3096a1b4c496896b27ee264c25786f50472180c0b9881b1cc209ec5278aa9137a4504507427b812a37642df8a2b137a27ca0abc27b012a1aec25a84b30da624b446f82ef16620c7c596829b063a055c4248b04863f1b2c4418b6f164e376454e431d812a1aec25984b5125a25ac46f84af04725334301816b02e62b8c40d8a4508ca2cf2177c0950d7612cc25a892d11be0c7459682ef047253340b98ae3047e291218ec0950d7647ac7318ae302d657ca177c095165a0b84a66823f15c50ba64378795133a00ba145c37d1b6d09ee4468094847f1a0441588b1106a1094031885110e1080604a800f04022d8c57a865b084a20d4a358b408403025432a866115f22d1421294b083f300640fbc7bd0f6a0556428884d005d025691e84af096a08fc59b847108aa07e452f809502aa2da435f937102e6080447188e10ca61964332896f126a2db45a586091036398486d879915722b6443b834307fe12420f0c0bf0f522cba0aad23d02aa220c5ad41b98dce04242e8928282ab1b0491e84af0966055447289610c462ae4068831b0b050556360923d03f2297c6ee8dd90515025691e8a8d0db6055404a8b6882ab48f411f8b3703f2297c22a84b509661afc4df9370812b48f40aa8b6d0dc607e452f823f166e2a3436d8675106617bc731816b012a4dac32584f110aa2d2c58d84092a7606745618529201e218480b40958bde48f40fc823f166e1b2c36d8471095e065c56581e10b1a1b0404a8a2082ab48f40fc8a5f047e2cdc54686db08e212bc17481b903ee067c36086530cbe2da45ad8b4b1066158c0aa85cb099a479c704846529ca40420fcc1f9247a12bc25a84b304f62d6c360892d11be25744b582ef15fe22c43d987a9157203442c142ef8d8248f418e8ab916de3984365881b05de2da218ec6c1247a12bc25980d1266a160c5b4831b8f521c7213dd23d03f212d425988830d9a1f0c5b494b910f61afc57f881b125a0c720fcd23d047e2cdc22a84710d9e1b6c36b8a8d16da55647db8a2115b20d2c2c68aff01aa2d6c8f481f911c22d2c49a84f109222a142008b1a81ab08442b194ef0b9e514c36687c323da1acc2c984390bea17dc02980bd01a909ce05f9452840b215420a40738906106c9f581b5263602ac102843b06ba01cc2ac88b6847f48f411f953516d108fe91e84af096a12c42fc86bf047e297c0b982731442163457f818f299a237c471827b12de2db430286090ca6199440d8b4b09e2118443e8fff2b3e0134a2e4273a47a08fc52f86bf12ce2a3436d847d04e6078455c819d06c254e458d423f8d7e48f411f88df299a2bfc2c689bd144108fe91e823f06350c764b582ee86372a3413d8dbf16d90c6603187fe85ff11540d486d916850bd62b18e1a85e310f493342698cee09a20ecc46d03b10bbe25784b502f61822134c6c904d1025604a8b5a85db13c42b185cb281508fe25a84b3047d0ba60cf81e0801f0ba4331800e85d3295432e8b6285cf2a0c3308a7a85cb4f646fb42e1965a198c52242cf895e12d435b8608859713f4ad94155899a1d4c2e5815509e61e4a007c65514b100260078009096a12cc237892d03c224cc0d583cf0929091625a84b3125611f412242b995121954541429b9662195459640b5816a081c8eb80470055074e25a84b31252074a14cc9dd03bf221c44488430f9e077a14bd52b0aa6133c05e428d940a16fc593428b95fe529c55c4267883a52fa04ac6dd012a08541098e19020a099a144c843050b109c081c6930e6103f608180fd005502b624180ac847312bc25a84b30d6e08e20c4c41903110a0e4468494850309941ee427f82f6181213dc4b509661b5c4964157896a12c40ab41b98dae11f40dc8a8684e712d425986bf137e2a920f3c4af096a12cc06481e684d3158c87785ef042a084c13481bb09fa4daa134c07b0056135c30e426789ae00aa130c8412331097e3ff825d904e021a125d223146d09160f082438c6236ca0abc157260107e62de81f88483065c589423f8db624b211cc95b0c0908ae25a84b30dae24ac6d7422388aa103c3d18ddc840721545384201895e12d435f817321ce51320fec375260901f62b485530ab6013403e41f9895e12cc8f486c121f507de36d847d150e19640dc41eb908600620f3c9590af9078625a84b30d3a23d411241df89e249b4a0741b991de228c0dc41d9869648b20e9c46f0e3e1c644ee88ed126a36cc11283ab280d071e04f814c837f13c457d41b9896a12c40cf8636834b022c20881f4833325f42da419388e20aa422989f6831b45e44ec8e2883130dd470e4183828a05f64bc8b0282c70ad41ac944882bf37749d383da82af12cc25a892882ab1b2441993bd0c36519c2f887bb005d05264468cba828f0d2c8f041458d721bfa0a1c40506da54fa09fc7c50ffd04f62528d5282771a447894131826205c40bd8c4e826330bc0b98d4e8033006474b40958032025204bc019012d04b600c877c8257006439740d78032035a092c0190571048e00c8814823f006451c411b8032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11840b28a51276909163e286e70422466436694530ac6173cad088110eb6473c06f80bd024a138427992b4845708ac44c846700d62e5c10887c51cc209145dc82b509120d6416881d12a321d74028921d1026021c19c424584562dbc3658bef0f8a22645f5847b048a16e42dd8be504c22f1ca6688df13b2396444442619cc21f1441f882f017a04943c887f8848b08ac5b786cb17de1f1435d86f913262384a668156845709145ee8ba90d7611c41158beb21a636e411ccdd9067e0ffc46f88e113b2264c9c388890df21bdc42187cf0b72194c100422b848a2f742388ba908b61aec8f687c308ca2f1c13089d9270e222442187cf045616e43ff833f1c0e477c0bd865300322fba115c34d16cd055e4588bc680d700241158bdd051a4dec5f9823900d62ee436d847d14321aec22a8e0723be125c499893522f2276447094a923a2222410e815901ea03cc185803b0496055a115c28d0472117c1b194ff04550a3611c806b17722ea4154824517ba114c23e947f1266249412591792952056c8e880f501e61b6c4ec888901da1f3c004947f127224c449a88e108a6286459c8beb1b562fcc70386bb15b64ab410e88d3019a2242122d5f517d609145d4424b88fa45e44ec83d3124908ae91d822a847301ac5dc823906822ea211cc239178e01ac5dc818d11be119c9ca824a84f72a3c365824ba99a2fba11cc06b1772063446f87b317520d0c5ee95f51bb22faa035c23900d500de12c9329006d08e611c8bdd04960d345d4426191be53344418bee8497119c1258bc704722f7419f889917d61b04130939517dd09860bd94cd159e237c1ff840104c1092e3d9824a84c30c5c5e9424b9752119441a8e5d17d609160738e0a84730cfca5e422b970608845e981cf204901ae004822b178e0c0423e8a1908b201ac5f9823917ba125c499893522f22384a5491d114ae2fac3608a952b7605b40bb8004847301ac5f9822b178e1b1c99e8239175101ae1158bc708b20c0423e8a190d7620945ee8497126624d48bc88e12952474403595ba8473118422c9535276e21fc5f787a9103605eca66824911ca238c485891d0ade0b5a115c22b175211f423291ed104a2fac8698bdc84570024180847d143208ac5ee8455092e24cc49a917911c252a48e8823900d62fcc52b8beb152a033c0ac800480d70024035916c847356ec36086bf17d609845f7422b86aa108c90b42058d8211f46f48da52b75080e3218bc683cf0d8ca7f4157a5de4ab206cc0ed045d0256233889909b656243ad887c801f194c172400982ae12d4259809527ee277436981e711d21aec06c816b043610ac44388432be608ac004800f084e1c3c329892d12d621c440d8835059e2bd206cc22b0012003c21380950da6055c35d84b509664fdc387865311da227c06c873305cd0366004800f113e036411584b5096602549fb89dd0d76055c369870f108636cc44382b908ee080a06cc009001e109c04a86bb096a12cc0ab86d30e1e194c398400f801254d40ab84b5096602549fb89dd0da6081406c86bb13261be42dc870f0ca62954007866103be292a102c0d90012079c47480950d7612d425981570da61c3c23e847b08ee28945198a3d083a08ac52a800f299a072442a824a81b3025435d84b50966055c369870f0cc6079c4748ddd0012036423e847704562a0c0078af516220724102422baa6a002206cc0950d7612d425981570da61c3c33386630012036425a84b3012a055c36986bb0e1e00241159535001d08ae04a86bb02ae12d425993f713261b4c38786f90b72194c14c40d9aa6a2d02004c0950da6055c35d84b509664fdc4c986f90b721c3c32989dd01b200241158a4505c22b7c3338b31164217bc9fd8b0508ee077a115c0950da6055c35d84b509664fdc4c986f90b721c3c329893513ba115423884eb092a125c444884307fe0cfc3e7820190e221d43ff882703a71e3c031400981b2079c47484b5096602549fb89350d76055c369870f04561154238849522da07a40048a2481b3075c06c822b0402002604a84b509664fdc4ee84eb0d76055c369870f08aa091400488d703a5080610084b5096602549fb815708e224d422a8495080e29c2115c0950da6055c35d84b509664fdc4c986f90b721c3c32988ed13ba29d49d5824523a252a46d987cf166203b40cb884305c9080604a86d302ae1aec25a84b327ee1c3c32988ed13ba13ac4218201032e06f437e80190571080625a84b3012a4fdc0ab86d308e2079c474916d02d624d422a849507fe1aec38786530411036606c955301b2121c0da80950da6055c35d84b509664fdc4c986f90b721c3c32981e711d227741008a05051a17049f28b21153a39c42b187c7158e37fc23d81df0535080604a86d302ae1aec25a84b327ee264c37c870f0ca6079c474893513ba115423884eb092a56ec24b884307fe04bc96d89fd299a006450a40d981b2025436981570d7612d425993f713261be40f388e9126a080422a8471092a56ec24b812f080e2802100c0950da6055c35d84b509664fdc4c986f90b721c3c32989dd160a281423b822b0b822cc40ef8b2081b3025436981570d7612d425993f713261be42dc81e711d227743738b130212260423488890f9e16cc2b480f70132272c05f80d92b76579c54e415782ae23a40f3c0950d76) (ReplayFast.packedGroup 6 0x23ac70044e1984a198461043578cfe0d5a009cb6f0d4a1ecc259801289bf1aec330907c89b30db40b8951c89af1aec5ae44cd8cce291a265c7991c7512e625c90a8877b20d41de44c98aa601342ad43bd877a52bc07544c788d611b45d744c586964252261c40d0019048635d8120897b327ca668c828973141c84944b58da6583a0e5cd7f299a350a021c2b5008502e62b185cf0b59009633f80b880271b8c0b18b6f08ce1f2c73086a1104e02f409288510f1e13ec4e387872822194434080812396009400981ca852f19f414b44b39bea1b8c5b787cb1cc21a844138125017a21443c784fb0f0e194404081c904d912c60c781411fc10bb62df83ce852f173c37184f10f320a5c1764085867e0212257cca70cc62ffa018c6cb0ace15a4018807b0c3d12b65f194cd178112a6a668bbe894b129425485071d7d12a684685211d71129683c907f0a2a3ada109c2132901128e0268057040d12866428183194905060a08b8102e22f1224fc6d52add127694286508173175427880b8891711c44c8899b294a24ec1414449972219845ca41fd883207f2222c6a1241510ae238847b2bdd106e27d88510c99105e2fa864a882b198437d43fb8b8256321f8c37b07e50fbe4218a9e828f11440a341bb88a214ba0d8c1bb036107463e281d083831b8cad992450c8d028e372848922fe08c40e080a287cb19f41f242eb8842208441a88b124760bacae343d784ca0f5a1f6c265290906c60d8802a817302e40dd925e87cb17540ef43e1868e2eb21eece6116de21749d943db811641ea1e9ce6101be0d8c3e284610f66129c2219448879f1b544548e008773012472f43ab817a1fe206fd23d01bd0ea620781710f61037e1d587c30d9a037c035858d1b1e173c3b9939300a60f3c1d487df02c648acab083b8875301ac65a87c30d9a1dcc05f858d1abe114469a834b01e2474447688e1042e22641d48cfc879f0eac1e1c7c30d9a1dcc2e7939300a6084437382452456037443d43ab81be367c035858d1abe363c1d58cb508de0f0c69a816319fa0d441e6c40d1b75058e23387c502c639821e1d1e928ae237a1d5c0df00d6363c1d591e911c224d42c68d5f08e21144146c34b05190eb63d48254851b103424840df81be0a348f6843f089e1b343e1887b113201ac2e78773272602fcab080532456037437383ad0fbe0ee62d883b59b6a1fe21d6c88d1942347c35d821d24d2380206ec56310220372146c0df111a1aec0358d870b7e03241468ca10daa0eb40738ce71e9e4f9447288c70baa39146c0428d80d6361c36985bf0d760eb467393e511c2264c37a823319ce4f9446f845b1a3e0a3423d82a9131e2b5449280ed0f5222c438e8d492b4e0db49f58d66875b16fc23387c51cc21ecc3e59395104e35246c58b0311c2264c37a8661024a02f46c083938f1e37c2179c6b90cc2130437a8f870afd037e03583ad07720ed406f847105e601ac1a9839285e70a34179947f078324d447093e481bf0ed41dc83ad0da6037a1c9c7c30d9a53bc43d8827010e20f4017878f0ff216e41c940df88e21f0c366806b0b9e1dcc373900b27260a34029922b27a61f3c44489e508aa385a028d19905a2119c3e181d100a2037c92743bba1361fd483343b980d60ecc1dac3ad0d761f143e58e6108aa209c05e81250f1e1fec3fc833f0b722d9a1d9c0e7076300247ad43ad80d60eb46c386cd0f861b4c44c8ce727be16e42e093931b021e64267887b0ff20ebe41380bc875b01ac2df86d303064f7c6a487b319cd0eae1198d348753241c228846d0552539ca8f43a583560e8646a8010873f1aec569439388aa1aecae242f385e631ba1c7c17503e10df620c922286c348bc7e743378f06215a146c28d19860d2c673433188b20872197c5bf11490bce26582f2865b0ffc43b4327884e52fa191c2e705dd0c7e40d95f8863b49a49f240098192031c67a40078012001a002c00900090046004801085df002439042e78012226a0f3c45f03cd0b860b881731ab5044e06485bd0cca1a6a06fc48904221f1c23182b506b21f048838e3d01be044a16bc08d2a450b3e25f86028227021c089844885730d4470a429b86da4d9a14cc3632025048617984cb024204bcab8428d86a2558a13dc349069e330a130d3af04da020453c422b8f5201ba035d23d00d5055e3318a60827737640bd836d0492100ca60406b97e601ac4468bdd2a6a2fbc09d889f1706055c5d487b306c639845e3953910361044a9b8bd282af2fcc035888d17ba04ec44f8b832bea54d4ad68bef17d61b4c22d80d11bb2447c47285b90b76242c5f2879902ae2ee41ae92be82af0aa41a093c905aa1ea41248156827701ac5f9888d17ba54d45f7846102762ea43d983630f8a39845e39539094e206c22c827b02f62f4c22188e306da0bdc48e94f282772e5c23e806b17e622345ee95f517d6118422d80d11bb2237c4729179121652a48e8813b1706109c11594bf177108ae0048b83084e019c50c82a901e624941b5815b04562f1c1b68bd3035654e4469833f1122094416a422b88c222c441a82038f520eec12382dc82772e5c0358bf3111a2f7423092f126962f4a035c06b172e08ac3698bf30d8e09845ee84710d2e04ec47e820284c308ac0358b9702ca1b4c5f9422b845648f45f9413b82762e0a0b2c6e10906)) (q (ReplayFast.packedGroup 6 0x89419d8855032e1a7400085eb110a0a2c3288fdb09f61f5c05e8063106221f4174843b087214441fe44d1905622c4a5c87bd00c61a8c05e9462879f07e4a06851301da14c2166c0330b7213c40fc867d0f3213b401f84e910da215421440d389e21b8c8bc89d9044e0894076819723564a143e793450ca1031601985b9018a346c622847b03f212cc67182a901a62f641fd84f10cfa1e6403e945d0aa6132490e898725fe567c16640d38966338c0fc8d8502122ad42988d631a8a2a9422d9512818b00cc2dc85bb0b7e12cc0fc80d317ae2e845ed84f10cfa1e6403e84c9007e48745df818f0189034e0fc84b302122ad4298807d1a3235fc6b08ce10ad6350a03ec6e509e219f43cc85af00fa526201fc835105622c4436885100c500ce019888d01a600fc68d8c1f18ea1b5435c81f91a3a198c37a899311c20f3a069c033111a034a24cc7992a5103be2f786e309e217543cc92412a56154c2688155017a45a2069c03f093214b436a80d303f256d46c2866309ce1bd45ec8991132645e447091d101da177429889151a89034e01f84990a5a1ae4069865303f257c427887990baa13242a984e92b3e398443688b110aa1562069c6d50d7211e452386f5033a26444c9917911c2474407680d31cc257642a7885508ca106429880ef10dd034e35c8831104e20d405e80d30bba004c2a7452d807e126464e86b90da607e464f86630dea264c470830689332ff40fc8499185a311c5fe86d5031e137c0bd8fd50baa310a24cc82b116252e43d980630af21f6c27d89f480671264296846f0daa00cc31386bb0df226444c9899b22f2238449d822502ba11bc36a8c23145e1ae425a86f92ae226444c9899b22f2238449d822522da56ec555815900ce3a4c01d80c3074114b624c8033007e31e45fb86b90da61be4295c99b1276127e2098aaa893300cc3698d1b0d721be44c988e103f234741e7cdd9299a1512019c6bb0065057622a916d03b6501a019c15d08da00cc01f83cf0daa1be44c8899b22f224ec112818d0932076c0fc852d0a250f3e23686d30df2264c4cd88e11276152457281f9079e513464443cf8f665134636415d8d7614ac36986f9132245e4a54819708f6272424f830d01da06341e788f910861f3c0fc852d256e0574258452d877622c2295c03f0da61be44c988e100663274183c3070f6656520aec5dd2552443a019c03f00661aec0ae86d50df2266c49d8549079e14ac78e8b728a573c74009415d8da61bbc37c87cf133624ec2a48bf50aaa004a019c03f0da631145208bfd0dc61ae423d89c911f21be424f83cf0f9e1f443e989911326265407680f501e62dec2ee857722f2257c4ab80fb0b6237dc62182251b7a13942af8653125205744058675188e13042bd857d0a5a14ac019873d0645161e49d85488b0731148f28d628af331145bd86ed181d15de2eb91aa860f377464141578bba4b1a01fc157111a0c1c0ab857708e21b4c9f68013007e2ebc5cd8bb516ea102422988be8aef042455a85770da61aec37c89931336238449d916d289a2aac0b584091cc6344a2bbc6d3183a1aec22a86f9133624ec20394ca860f055c44693ed060e004c0ab803f0da607e4ad686f91326266c470893b0a922dcca268ba68aeb1ae435b8c54860f0c1c0ab457388122aaa183c109156a1aec22a85dd0dde2d9c3e78307061216c48d98fbc8adf304459c8c4c82af055c68d8c1f0da607e42598d1d1976150635c854082af12cc0ab93ed007e2dec5ec8ba10d7607e406886d3223e2f6a0abc4b302122ad42ee81f90a6256d42b785591a8a361436981568ab3153c46f88e113261b4c23d86f50cc633946b285591a8d15be6228c0f1872311c616856b88f6159e154852e8ab30aa422d93368aab17742a8c7c506ca1ffa2a7cdd91bba33222a4c46d0a91152e6ec8c088a930d0ca3f4547a89a377468345459a021ecc65d454181a2447a29fc67d19c114f60b98d4683f319d40fc871c8a77179c78d45358abe16ca299c035138114c6458882b29721ef405e92c68a5f116c1b68aea807f004caae852f002614c43698533007e1ae406580e71e8e3d3c2ea87f50e3a22c4af8818f0dea3cbc4ca8131118e0b5a01fc0130a5e14c4369853301ce1aec063911f1e8e3d3c01f8d848a67311460f86b901960aa48a0845b01ce238456a8f4f13261ea42ea86f50e3a57c2298c013181e338c35c86d301ce032488f8f471e9e00fc672452f911a11c4009955d245a1b4c2978e1528fe1adc499893913b224c427583e50df6210c32980191b22199c62a452f8da6304c66c916b126624e44ec893107ca1bec3338cea8a5332ec0658d1a8a4b37645cd42bf8ad60afa28fd1b3237e1f6c2d840d3904e20c4069451d8dc609d68d982752b65070627881c0885f10bc221836308be543a28acabf26fd144e0c78fe087d34aa41f483e70c99144613686e325520fa41f386508a17142c819404d809a138a13ad1b304e9143ea9a95ac8a1b53345c5426f84de4de43bc87fa86af1b8c98392a91cad06c60d883568a17442c87a827d22451426350887e841f025c03d820e8a0f1b2c87745058d76447a281d4031b7e02a2134c6e304d113be278918c8387070c02241998332431c87b827d224d13b643b84e98aa6156c02695d684db46cc9d7937904da4f0c97044e78daa) (q (ReplayFast.packedGroup 6 0x4c0e18b751812032ca9a8c251836302423080e7031e54f40bd85a6838703bc0e480130da600cc2d0953508c2039ca9e81c309c107262dd85bf0a8a2eca0e1c18f0026039c35c80ef0066070c0e486f50cc6330468987651a0d07261608993132a238446385251bda0b320e1c85503922ad46f58503038513860c782c126963cbc7a184e10a2605043cc88f10b7e022c7a988c7051e04e2298c6d300661684a9a80ef0a8a15ac1b389672a7213846108c1b0b323092270c4e10da61ae429886f50b7631dc68781310c4a340a298c991132645e4470855925e214c22e4cdd90b7657f2077c6bb01dd170ea9e85a68b3f17742cf45af84920aa41a080d105a9167e05e87fe8af737640688e7a87b719f42bd40ef806603bc2cf85a10b5e54d41ed82a908c2004c23d818f2a7a170c5bf8c3b18620db422b83288b87004c07385c30b92355469d86630116102c22d907a8b930aa422b85c906da0ca22e4cd7102ea031c2d345c397861d945e743dbaa6a004c27d8c1319b233cc6668663080a11641ed45b58cc62aea2d7d34d00650ca619491408b3f03bc23d803306ce54d4a9c85a10ad615142cf8c1318aa30ec5578c308b3f15ac2d083672a7254d44b3847b0b3e32ac6498c8718d605d422b8ad12be5167ea9a856b0b420d9ca9c859f2a6a076c2b585a10da605cc2d792f10c4a23b466688e1154916be0b985a106ce54e469d8d6b2be6238c46e85a588223fd22cfccf31ae23554978859711d915ae1b385518bba04fa266c5bb099909b6a9a8551031e2922077c0330b4209b40778545002600cca9a86d306ae03446ec845b11ca2384463890b132600cca9a859f0b761bd49ed913481df09b401985a12a6a0d9c2ee80ef027e1b4c1ab80d11bb2116c472890b0ad616ec2cfc593185d15ae1a0905a86af302c60a85991821075633381d505ad09b62d78013006654d42d086d304da034c1ab80d11bb2116c472890b0ad616ec2df8593178115ae6ec88e113262394485845b01a2150437a86670b26353a1abc5a506ae135e2dd85bf17450d5e22c8a5b09ae199c67641c3890621540e48ab5083a070c948856b022a016c7238357239a5064437426d8b4254d4230934b0b3e039c0c7826d2a7a02a42da80d11e5e3a3404581408b6b02a40c785a502e225c22d7c0332a6a16840c7846106ce17744b3953901de04fc23d86d304da54f42da80d11bb2116c46f88e522f2242c2d785bb0b2632149788d388b270aa42c945af9bb223844c986f50b5e15043338d4e8b6b1b4c2da85af0b7631a46e78cd68b5f16bc81945b598c6331c6658ccf033a02440b9840b287116be0b88ffb04ee3fca09fce610f960ebc09f45a981a2169e1248f308b4b332c5ce8113199d168641a882b1162108c9a980630fe62144437459f89e219f42ea945d27de4ff4a4c459da4d24bc22ccc5bb09bd0a0620582808b2f11ec73445958baa13ba05dc6cb0a0e522c05d45938682092416a458981ce01522c2cddd199915f62c589791549034e2ea80d28af7215420e87308af303247ad451d8d4214722b7c5d51e9d016627880588ad7215420e8a97251515666ec8cb88aab11048fa4551906a108c43841c38392070c05745478fae1f6c3e58e61104e00ba289c1730a25138627086670cc634922a2c5d501dd14ce3c888008a633764630405993b245e437193d5295236cc3568058807b00f4732451398f64bc468942cd85b23302160c0c9286d076e33395b0808b076c5864033808a22340fc86bb008a0b0423880330b72134407782cd0a2604c43338d99133624ec57281731aa901f62ea807c896b223425a428388e20a0a17fc47505fd14b635d8e6e858315b416043e987d24b3a26cc45909b101063628040839b11dc0e64527911a16120e8c46703a1058e3d9816287a7004c1e9428b909e0a2a095c4850255144622d859689c711bc5a141cd83420732264c45b15a912ce35d86f4859b313462a8c310da61984534817b16190b06022888d008a0b0401982cd08e21ae42df85bb0b72134425984e31b32266c49d851115ca1324681451183f212c2271c1f90cc6138a264d1d91b321f3c4cd893b15ca15242a88cca896713440fc8bff189e30bca82800e85830b3401980450d7216fc2dd85b903f212cc26882c108e21b4c2648ba3226a2f04229840f14c513263698109156a04c40c784e30cc6162c8ec8993099223842a344e391fa353a264cf9d0f9e0c34382851f1fed0b062b78c2081df19f427887990aa603bc26484e30eae13a4a2e887b1006261c27740bb81760b0227dc013174912763cc803e879f1aec22a8a62801f1b544ee88ed132636cc9d594a923a21bdc42187cf032e03b400742e9988a16fc5bd40d38cfa13c43cc945d01de01f42a984c9130e01343ab9508818b11f40694045818a00cc1748d1b09f60fec5ec8c451afa199c64e847b0da616e435d81f91b0a13440b98d45031e0f3c312891508b23c9c6b188df10aa45e40008227044a221407681971fb6011424e84fd0c7614cc1458ce3017a0aa44188795124a3f747ec83870a4e41ea24ec6e3093913ee17480330b7203143698c451a3611ec64e80d311be1aec6ee84d11a890ba637186b9006616ec06286d30b720b3464d8c4308fa07e46bf95f102e60f3c26881cb1a86063c46f88e311d218948bc896f1ac2) (ReplayFast.packedGroup 6 0x36bc4c988e104da079c5c680c905b254d464a43b380d60f4c1d944e19a2a479463e4257883220d412b94af00fe043496d44d1aa6a34c21adc7cf258d04ae0839487161100ce00180330d720d6c36984d1020e13842998adf1322264c4ec88e10a9e36bcaec812b297222c4350828b00c514ce35c8ce71bb223844c9858b0df21bdc6c585b90ca61f7c6d192c701f620cc8f58aca89c337d4268c16309a22b7c4c8899322f223844eb959489a31b4c35c8ca119ce376446f88e113b2264c6d9858b0dee210c6c583bd8ca600621adc35f09020d6c08383c116124e5c21e948686b7138436993a10d720d6c18384d10df10c1e4c985f30ba509b623e8b228067000c13689670d721ba40198adf0cba26444c989d911c236bc6ee8dd9060e335465d854f2aaa106423291eb06ea210c1de876e860f0d943d987c50c4614ec6a3818f0d2a2c5a019c26d12ce1b4c35c8d1f08f60c1c67380331bb2162c37b88df1b16149632989d926560062183c6e906ca1ecc3e286231a9214ecad3818f0d2a05c48044033932623846ec803284db1b4c35c830704da2b7c4c8899322f2276447089d71b5e37746ec8c810f663192136c307039e09b46508b4f1acd09b635c86e906ce54d42928c7d196211ec331817323b224143e7884311921a541364525aa6a0d9c35c85330b161be46bb85bb033a14946ca45339322264c8bc88e125e237746ec8d3f0f663372183c6b9078214cc56f8991132645e447089d7060d14ce1e086b91942347c299858b0dee362c32985fd8e3a17ee00c85838f7a1ed403f45339322264c0c688e120ce37641b28ce687830d9ca9c40a790ea0fdc1fa878f1ced00ce4b38ce68007000c2fd80a7188a223400180a70066004c6098b7f0bf63114229847106a20f0424b40298a7614cc01487bd00c605540f1c82710d900ce053800300660d7c0b18c130bf631141a6906683b711ac2378c92814f076c4468003014e076c019804504661aec0098b9318d611c456941db8bf6029c00980e7000600cc5ec8ce30d76450406388df22f2076c0f182331939078e2fd800300661b542c18855000222143ef8f5683b71aec8a088e10466327436a85fd27bd029e0ed888d0bf6000c01981f91b0a198c35d86d302c6338c55288e11326029c37a404588aa1aec36a846f03c61bdc531804505bd12766ee8d4483b700cc00185fb0d76058c0fc8601020e2ad42be81f90da611c447e86091b32162c32981db093a3552304c9931336238449d944d155610246b8460183f200cc0b186bb000617ec2be80030a56198c0f18caa8afb1b4c671857d1b0914ae2958d98814f16e41af80a683e7022c20581f28bff170c9ef45fd8b72003a268c5b906ba13422e1c5b911c2003a1c7cddd190d0d5e6ee8aa51aa90ae6202838e800700cc1198002808f37745ce40038006011c2fd8bfd111a000c02385fb17fa1ae41ab801316e22fd42df82b88a63114c86984330af50d5e023800300660d5c36986b90df2264c47081630a1737645fa43578b7614c45ff42e98eae1d6cafd4047808e22341ab80130daa000c35c85fb181e2dec17481f90bfd0d5e023888d0daa000c019816306ae303c28585bb0a62310a285c1f90d7217f46ec435780660d7c1ab85b909a354e42e1435780664e8435c86d506be134437a865306ae1184a9e859108c252fc1af9539295247440cb80ed0c021ef43da81550c9a111494a887f1616219c2854601a76e57ec42e844486af302c23095352a7a0d5c60a818f0bce1e640bd8ffb20660a3c80144d1932623849d08dd9181654d426845f58bea36da023c0030bf6011c00986010b7616fc2a28b7c8c031b5435c86f9132623846ec8b730242303a281c34f04a91346a668c14800713442fd8003111a1b4c2814505911a2e3a268c0470bf6134428280028bff45042fec8e113261514af886f48a0b1b54282801301ce16fc0658f4f01160d3c7468f470a8a380a282c5bf002622340fc8ce501921412268c003008e17ec00981f901ce15dc2e585fd0b7213422fec8b11056018c42880011e9e1f9c4428f568b9705042bcc18f1e5d15de0688541911a2e820aec485241d000e023801301ce000c0a8c5791eb603445c34003808e1ae401986d502a21bdc37c85bf02ba078c01980032b5d05769d08003096105460238013006626444c9899b22f22764470893b104a36cca548843032e057436a899122f247944c988e12bb20df40a8452d8fbe14b2299c7dd0a6514b61af810b0b95140e0fc803302c6319c64f85410b76151464d41e388aa140c296940711be078c5644503a2da115429681e9280d05464cd893b132623844c891790d72153c0ae86fc814f042c371939102a2054c2b48502808f00cc1af810b0fbe17740a981510aee1c1402380a68aef042c2bb45fb904a00ca2fcc2a7279516d636a85b48be726444c9917911c247946ee8dd9198d174e47085588b9b09247f645cb8bba4eb22e1c10b0fbe4eb22accddd1bb2318a298c10b0fbe15da292caf71191144e0a881530a07011c07444e189020ad49e541c988e60994aa841c38bba40ca077c979096500ce07780330386308c36995350b4234ac68286630392004c166ccbf176a54d46958c231a0a05d423080e7031e031c2e141c9aa6a34ac1b389672a7231e455d8d10838700cc2d080ef0a62)))) (q (q (ReplayFast.packedGroup 6 0xa5601e865d0396066c02386d300421ae414a80e705c215c437a42e18b7616fc5eb85770b961a247a84295807a072c0cd80470da6197435c854f11c2264c37a82950a9e238c4b788e51216237c48f83a305c203441ea847b05520ff422d89251a8e0db46b243fda72a1c7422783d78f524f221eac3d5039a14b468043d58a5a3432170ccd5039a332214ac65d0d72153c47089930dea238c4b788df0746121c35c854f11c62374472890b052a351c0b884110dce042498581f0852b16ec9ca871d04f6113c21e87a919c24f2c06893c91a3100f600181cb0336011c36986b901be339c6ec88df11c227644c98295116252e48f587a50f7a1ed435095a71ace1bd423b85b902124b1c3e787db017a222c421803c852b000c0e5819b008e339c6ec88e11326238c46e80df00421b4c35c8d49052a1bc4373810902e21d942088d6707aa07c214ac6b90dd21bd4329866701ca3604419879904f6095e2148876808f000c76e896701ce095ca9a84612a7a0a540c782e10b7e011c0a0892112ea0f5c42481a1039a233c5e243d7973e16a45de4295aa6a107414a4307849210447f24295831e197417085bf02821ba414a80d11e7a3cc479a869505261e6479f42958b7e135c5ce8ba70f321164208907b1ffa0a547f242e18da6197435c86f514b6264c47082d91bb2333a12bc96701ce1184a9a800300d616fc004808b1dba063ca9e82e11e763a2c79880a90a9a150c29b85010f323cf479b8f391e7e198c38d919f14fd066e0e580030da6066c183825701bd0c1e35c8307039e0f5c647959508ee21240d088df02be25cc641918f23d6327a1ebc65d033e275c80a88ed11c25764424800110c6102c80743078cba1ae43d283072b2a320c47188e902e2296c4b785bb193609ec2748c9e860f1e9435c89d707ae23b213dc71d0d1217ea12bc6b91942339c6ec88df11c245e44c994a9147647440cb8d6701da095cad386f50b7609ec6c08835116210643cc87bd0f6a01fc437427b99ce03446a48171031e3cbc91a859a84af4e5438e843b08721ef43da807f10520ff42ee80bd1dd200ba0cdc6d32a6a11840018257104a4d2c0e7819b060e208441a842303ab1554458419b81ce1ae403585bf001209ec7a08f4f03aa17540cd4257aa6a008400183c11f2a095c183c4cd060d0ae646c82b8860f197435c8559060e237c47188e90dea247c4b78573191217b40b984e08ae705c40e68c9509d317b427044cd93ae23b44708dd90999138619d869c899b275c476847d0d7247bc16c8cce84af0f040e795350d72063c12b8c6f192e1d946454257aa6a0b841e08257099a138437886670cc636546bb85e7033a3f12270d53505c21ae437a85bb08fa0f041b395350d72376422d88df11c623a48bc89d912de52a451d819b1aee232429d833b267e1f3c3ed869d09c2222c03185eb0552210c4138e89103113366688cdd0b6a33e224fc4f309d10f560cb83d48397072c35c80030f8a2dbc73087cb0c461ecc41384cd0da6569c24f859f0dea15cc4c9459f8b7216ec2df846317ae02f409284f30e1915ce29582d91a8d14ae4708914899b39843d986230d7226341b181e70ae60f4c05585b90da2197443386f5287626444c987cf13b22384aa0891505b234f20e5c1cb0a550eae221950e8397197473088270f661f2c40d8b6f0d961f1435c81e50396320c59f8c9e8397197435c819f08fa275c2668a4711da16e447081cb0f320eaa0f2c65d0f662dbc36586d303ce15cc2dc86f51322264c8bc891f12e623844eb81e5109206840e6918f191115ce1b1813e8a571f1473088270f96127e1e9846386ca167a1d9c6d115cd0aee08885ac856f383466a426d9bb22e9a12bc6b9060d08e623983b283cb3774640415d857605720a8c375090e0844a8c82b708c620e412b4021804205440a2899b001b24ec209800c82a300840f2826d0042000c0358151047224d4470849f0a5a14ca24fc6b9047224e44988d990ca624cc4ec84eb10861b4c2c58b39003233e211cc4710da61ae424f845328fe08e4141449f8ae633720a8c1510042127c49a88e122da05ac0c4426d8f660546010800302a2079635c865d0a5505460a8847103ca194c33386631aa2356c3cc86231066334443b83ff1b71079635c8d991326238422a8dd926e233443118d5a82a311c435c88fc81d711441a68249296a00ce21a83948043079435c80030066054406f826d0cba1b4c37b8991132627644708daf2bb2565424385c506ea106441a818908ca52e49ca94af01d600822e9cdd91741171635c800301be197437b857193260f5e470854e831320d40c441e5800600cc0a880df0d721b4c32e86e90dee264c1eb85bf08ce1ecc3e28623031e428484d887d1fc21a542a688691d8e079483b43d785b2188c5ed43b388160f5a0f9c1a103e50a66241829882a300cc0a883b30cba1b4c35c86f7132617142df804791c21ae46ec82d90ae2011a2e2c3b302a2171435c86d30cba1bdc4c889d91b5e264c9ef82d9269a54d466d45c58d721b4c32e86f71326238432e86d314b637645ce82d90ae347ac5d342d992da238432e86b90bda05cc16c93f70ae2181222fd5351a0d05461b1845f0b8a05421d9c003076514ce6ec8cc282a31ae400183b304da14cc07381508a67000c1d986b90da6197437b899113b2) (q (ReplayFast.packedGroup 6 0x10041b6921f18fe0904150428d851a1e94685428d88e201d466240d983e20a3406c82db19be334c2328425106a08fc9ca946b19fa33ec67895ab109213042038cdf04ca0a7a16dc1f1051a1154360846d06860aa406882e7084a22c43d482db262224341b588a71d063b0a14fd131278643f206cc28d03e20c44360834719be11b414f83b318e2036467d81f78f7e4e5206cc46d19be0ecc638840106da05ec06c89191582206c1898cfd0d024fa40db843910fe21f40fb844486271b5c42485ed0ce64d9c3e789211252177437381090a6903661328911123e4d9c44288490626036467e449386da240c48b888512464d9a1d9c40108a20f341d98490853f1004228829f09260ece67e893503f22384a70431187020a34173c46d06860b9a146c1f1051a0c443d28cd286230c443d2955719190c46154834308aa11b459c8dd91b7601bc17f88df07fe1ea48bc831123a21f3c442830d01da2afc2ee85b1258e0a443fc92a925d621ec42c8ee6851b0a3423682ef19f60dce1a3801085df107c38e858329890b9ea5d8dba854326149d3933482a7175c0a9403593022c4c22181ad036603dc01a9384853f11c48c140cf962604240d681b3006a052a061c1b726a9024e1a690d2802311541d94007868e115436d8471092e118c4998935126e069454a917913b2240406180cf2952089c9d58db302b2019c00387d30fa20c2c18682e7002222ac44b824b101a0bbc1b9824f081a0a8414f878b012513a636080d12bce238c48e88a708020db41ca94d71b7505fe0bf81850055071e2eb81c689c30344674423d847608f4492414d97020d4460a40839626042404192c725ce463203cd2c7231a4b9caee8079029913363c787fa82cb1b1c0b244ab890a4f2a24ec353080e1242231c47111be23840c6903c88bb095420689071fc51066ac491d51005006e6ec88df08e2006c6dc43cd86da176a0f8d23d03e10ecea66840d0f450b3615482cc83e307c41d98e6110363a7462e83630ad62e1405581e70b1a0ffc6209537186d0ece0f88825183230a40f88c59060e30dc2c68f9517090c1e22b82a90682092417fc0d128be37620f8c1f102c60c1c62081f11896316460c82ff079a0eca205d3cf29710f36200846b079a2e141a88dba879b0db4200845308d60d7c6ec8dbb11be396c4ec892518ba0a9c0fc8a772a86317a17fc1f105fe0ece61b858d29724f3c5c2430783e2312c62c83071bea30641ab87a5186d0d5e1a6847107990c1e0f881630f4a30dc17fcc191896301c62c82d988de01d20f8c1f1185107d60768b0083e3312c62c81f103e90a361a182a908da0b320f8cc4b08da07c43d987c50c4639843e58c3718ba209c22894cd11c224d4231828d17090b3636080d1071a36ea0facc4103ea30643d986231cc230dc56b8c5c83eb064c61b822b1161064e1a1840106da064a0f9c8ed11c22c0a0f8c46d0f4a306461b81ef86860f320b2d34102c9079620082fe834b1b04add415b988e05ec61640b7819203445b940b18cae512a044c459080a1c5a004c6bb0012223400180210012022432e84130a4d0226369847111fa355c3d991eb0f4a366c304858a80131aec00486d103ca00840448edd0f6647ac3d28ce31b0a358c55281a110920b6446f408986ae002432e86d103ca00840588d45093a05c452d88e311ba02240d28bd88113351424e88df123e07346b188e312de247446e817108b2047405b846719c6104412481f5073a02240488d7d04f636142f6881f1952181205bcd45093a237c48f81cd1ac6121c471896f11ba05c41089395031e3614a90881b1cc221f443f8ce30f7a1ed49cf869f00fe10441248feb03e25444442819706d63f9c05b82348163259c32e80210162056c46f88e3123e23740f78d3b03e62f0a0f7c171039a06945e7415baa6a063c6ee840b1aaa34ec1b18e6102e62124055885d10d2401a058d535031e118432e86d100420f140f3841d2a7254f4a5f833f059a11ec20588df11ca238c463890b11ba25bc1838d55178633342f6817327a2022c22d80c705520ca449681ef02664f240ad880906e602c43ce8560860f05c40d2830717490d5e00481e500420ecc4c8899313b223841ab87b323d63b742be4357893a54d46ee8357199a36bc0f38d3a87fb2f3c0638cd88013079401080031b0e54d44b384611b360f4c073806b02e633d476e953d0012355c0c785a683cb1aec01081e507fa0e3c64e43fd83ca0ff432e8021033e1ecc8f587a5071e36146b185ed08ea2124255438f916220d423287b30846155441041e587fa00840f28c9d071e321c46f891f269a073464941e580420ff423e89d723de23b46a288e103ca54d4205c3570b090ff600186d30042361c65695351b36198c0b9934d1ae628ec31288ed1aae23843d98aa519e90f56207845109210086010888d00790e8e1af81070bba1f7ca1a88c92ba104fe1b2813e85c3114c2368a3085b325cc8c7429588ba4d2a11ccdd919c1072e1b6823883370d04a384047834221248c7403d8396066c02386d3007a0a54a5c91eb0f4a0f5432e86b905b225d44c982e10dea37642df88df11c62f6c4b783a282af04240ab43d58cba1ae416c89dd12ea264c37a85b905c2376446f88e312de0e8c6b2954102120d6a170ccd519ca21240d088ce85b3238416c8dd919c9) (ReplayFast.packedGroup 6 0x206c080842b2976041c6b48d2106da0aa41248396820f26f4215834d020e345c4d88d32820f064c0088d78820301b436687c310f6209c8f6843d029653bc2f18089137a107c08381811b1a328c69086bf08fa0aa41248341020209cc1c641818bc6041c20f8249081a040686a80bd24ce01fc868406d88ae02244de810100da36346c48d6906da52ec150406d8202115c04489bd03ae017c0ed8d751b3a10041b686bf2a96396c036410188ae02244de81751b1a3624270933511ca242c124819b1a420d7c24281810f5204020c0c4570bf20b720bac089137a075c02f84711b3a0d3400841079b82553207fc0ff27e903ce1bd818126e503ae15484570af60bfc8e887ab04a203d4079832281b31b8c10980d68113036407589672bea07c40838cd319be31c467b840506da067423a953519f61af41d9815f011252dc67888430ca61262083c0eb2bea07c44b381072a6a05d4646859d072905d607581072bea07c4a9a817106da101422b829f0729041e07595f501b235d44b38c991a8207c41b395351af205d40c78dd901a2237c8bc89d71af620948bc91d101da1b6c6bc8d751a2e17740628d6f083213047fc8f37060a577428f8ff081d703640758ce91832334c66f846b020e07e44418cfd19ee21240d082b8820f03ac60c8cd319d2036466f836d08d6103c2288cfb0d7e533411188df067e45e448f827703de249467e82a7051a041c2448333291e51b2146c46b071509de60c8cdf25e231c2075c0d901d6352c61b8d41081211ac17081f911064e5438e8d5f1ab210f43d48dd91b7601bc46f833f1a1645e44ec82772a820a3464642e1986e11ac20484531aba2a94169c8e1126a0d3424842c99c5a053a075c0d908ae03ac1648c4b1ad205c41698d8d03f2220c6c78d89039a4e9c28042d386da115c23b81ef1b1e155c69082a9124a14bc48c8d89074a136215cc6c102bd09ae0e6828f124107be0e681a10cb20ae2075c0d901d6312c6b48ca3080a0db423a826b06be07ba135cca31ad211d41b68c4b080a348415482492a2907be0f781f9079a363a0f7cc4b1b1a396c27440eb81b2393c075835f029607c420781ef04d607e473381cf0852403a135c36d081e05c4274828f11da4bc41358cae851f115c48d93a5112d07be207814b01b2393cac08d7481d70b4c075840f03dd03ae727888301d507be214818f02e23f3a075c0eb04d6064c69740eb9a2e07bc6ba40d9878203646748d4b0492312c208845701d60d7c0b8814b1b12376427086c111ca238ca88890b11ba10d416e87a90e3a14ec6c6825f9fea360a06cc0eb05c20d7c0a58cf70a9a0364638414b86be1b343e185e329de097c43d40d99832334c0b8847108a2103c3608a9501b247bc46f88e319fa45e446e81f923a2063c67d80ed1fea052c6788fc90f320a3c7ec42e188a60b2461b834d082611c4ac0854309210b26170840f059115360838ab507450e9636687c32a8d0b2607582e106be11c41a682c885c307c44418471069a1532075c0eb1896352c0b88ce9049234841a084110552115c17f8d890d9a1f0c441887b1b1a206c3f140eb81d6331423d838a81d70e94209834d01d6342c23882e11b76150e49a8d5911c2220c5528d5c81d70d34075847107a903ae07594ef1106096c0c7854281d724d448d89070a9e1c743d4817101d5153e49a88e107290e96614847b0a9d0e2e60c8cd3198a14d41a3822311060e92164c45509d2124438e8833126a4e7c831902b02e20e2c164454f83e230dc1a688830a9b004462e454382e2166a29bd07700022214839453599a6331467d846d06e5140627086c1043d13a60c781711f99052e91a8fb5029507562118461104220d40ea44318b2e2772205c47d03522124910954087c733a427093108767199404443a58d8233da1cacaa51bb2367218cc2c71249078623584530922078449a4313a69e27820f0c17106da0b220bcd4b503c20b520acc15902f200120b7c16f07490b4e6208c29032630da164c91b11c2085c1ca839905a60b2421842dba13a087213bcd411c1a357a135c45302e213a206cc491044624d466988e123d6513467d40cf881e464c1ea4035806a0264067405f83e20364135827700be102c669405f86260d7c16d8425106a22c402f87bd0882111c1bc8063010e514419a431386be376446f917923a203b418894bb1162017c3de8441088e0de4320431188e2560213bc26b01b211c41af81f108a20d5c66f836d04ee31c45848fb7032e33f442489851242248c44b89df054e0a34aa0427799be10041b6845108e20ecc1e68cfd03f21a0467d817b1362533440d88df11c645e448f891d295247441ca819701da09dcab5884328521114436929510f61f9436f42e7a66a05eca6042db84663232101c36b086a1194101887c851b1f3c53b426b81b207c40168485083e1e941468cd3191a034413581a4851b107c177802d090a0d5c6388cfb299a09ae46f9179295247440cb80ed1d3609061af85dd04d61f7c18c41018bba0f8a074cb15092903660f880d9198a0a3468b80d10482342c2128835297208fc8f5946b1a6634a426085dd080e56ac7bc944701d2040403c42419a2e3314229836d080209040fc8d3305434cd40bd829f91c6247412483948483345c200836d198a34d4424921f18fe09040fb8d328483))) (q (ReplayFast.packedGroup 6 0x1ecc2f687a5187204be42481090bba055c8c687cf09ca18d4aa040d780ba4a9c00480d71dba2dea06bc465001220d4a5c87b311621ea43de87b501ae01b460740d78906108c80991f50fd21fcc3fa837910de4ae4017406d868a0b4a02ec471111a01b402e80d71a0a04bc2ee813f012632da02ec88d025e017435d845508da177404180bf2b76238449a8347092d020e4c084431626272c9c2808281af009c097405d80da04bc02e80091862223459c80cd181501e62d9862927050176446846d00f201b409781090dce174494187cf01ae04242e886e72506084402e40d788aa1aec0f491d91866195461a4079825e1b3437281090ac61744918821309fa035ca29406d830a04bc953806d00f20cb21bbc8e1066727744c98daf204e344a196c06d0012308c4468c2723d6094c59d899311c21ecc2a5406d80da000a129c2530cba198c6984253984a1954613405d8fb6158c12980bd00ba1354a3341c79bb2305a0c2c185025d06b611f8079906a52e4212946b00f10616446846d106a52e4458815708aa1aec36987cf0fca4764711865306590266aac81090dce2c4c0d681b3038d01b6340806d030a01b40db8099040d071e2e8923101ae4a0c0e392e683d31aec36991d91c461a0c0f49460859f1954afe429f90360b3a128c8491b5e25dc467412f825e094414f87b317590a7e22a86bb025e09443d9846d07a61b443118bc50caa22341f091de84a304bc1e982510f661aec31188991a0e341432a8a4d23d109461e987b30c462264446834b08da1b440ec828f0caa3552097c251091a04bc14f8bad0f4a08fc35d84c7175e47ac06f8849111a2edc150c65512090a7e0978251053e2e741a1846d091a2234a3f90d312722f0c37380d51262220c06f902717890a7e35d8455106a109424687a5254e08fca3591eb01be2234236848d053e0d0cad48b9f09ae212447c412f84a20a840978cb7061f1aec187412f891a08fc06f8835084a1e94953946b2ace223423886d108aa1aec56991e1025e32e2187c471111a2b4a150c2510542223435d81d908aa45cc66684c5060b24d4170c8e105bb09ccadd42a1911a0a82169c2a909910ae635a94b885430d2c236848d0d76076422a8e0722e613140b5893912620a8406f8a6b106a1094953946b19d50a862128ec306ee110441a83bf036e1a04105804b015d04be6d7884913ba12d4470812f2b750a7e368849723be24cc32a89d9051b36bc5e8425184a222341468b7516ee1ecc95388b116e6097c5bf87a90a610a361468c1b069611b414f922d18610a7e44c839f18150a363d992a7297222c4aaf86b5077616fcadf4251851a0942147c6bb1ce90a36243848d0dd200243e188830d9a47b443d843b27da037c32e888d214221a442d88650d2a0fdc1fa85df23c602044e987f884a3094400492a7110622342584251911a0944004827719fe2264235839f196d0946446825084ef4a9c0044251869600249538251133624ec8b585491132331a128c009254e12341288adf01be220c0c78fe1052e04c212fc34b21bd09463338b2881d71b6c23c82a908ae376446f917913b22494a5491d106d60dc41b7819707ee210c44587d30fa20c2407542418bce5282114c28f11d9088e2f395c283df178caa741dba1964c7c7da931d225a551479241af835e53f20cdc36d04ca38340d49488830303b418741758cca197c6d0412b98e2092464641018d82544207ec6db018903de1d584a6807f00fc066c3650aa100d61b2803480db08bc8f980fc807f01b4953803e8107026407b405f88b60aa42a4893304961afc22d8933126a45e447091d1295256ec10d8067019a03040b7403f80da3e5402f808300da119467488b10f4a4e5466f845519f61024a2688df12e6011c67e882b00c61e3c01f86530cfa41ec0488cf0810701b41c7805f00da11949ca87a5010636246ba8d9d08e2114ca26840905a5020e02f806d08ca4e540418477025604046c6412b81a2116c041847700da52e435a8173043e237c4b9804708b6034403694b90d6a05cc10f88e311ba22c43de87b5106a04ac415815500c61e3c437886d07fe19f4ac0825e8257363c080c4092b01011e36b804681631674a26408380da52e4351869f11621ea43d28d6900de4e4468b405f80da52e441a81f1047e1094a35805f00f31774041405f80da1e940f888c3020211dc41a842528d608fc232939500be32bc6ce8d9f1b2606a442480b080bf01b43d281f11186040423b8835084a51ac11f94b908ca4e5402f8ca31b1e36346c186db035221242f686570c7225ec47a85dd045203b403c41019ad2017c6ba40db82160902044c35f0fbe239a036c089137a01b467480db1106052c29a40db811226f40368ce903ae017c67b406d80da0404013c7c30d9a21ec413888329de178ca299393017a036c01387f8820302244de8d4b03ae017c6ac406d80da4e5421c898100da0224346801910861c743d48883272a10f421c82ef03f226f40808ca31b12363c6b4836d025634841af94bb08161f3c914412b86da11f422b82a90b2e24bc1f188ed06124fe2080c089137a075c02f8caf1b3e2d1c6ba406d80da04043df91ec820f107c9ae4101811201b44de81751b1a3624aab8d6908ee14bc15382a91a420d7c244812a80db115c04489bd00da1b343e1814b10f6) (q (ReplayFast.packedGroup 6 0xbd423e8a6e86ef002400183770665071e00181c706650eee2858c0084331aec9f0821881df03bc25943b3a986264a1d5c55b0aba4a546e295ec874b36bc606439f88b61aec10d4397870208cc13bc38f04ed0e56393872310ad0e4e32a8c5486f3116c2bd42f5865a300a13bc393111a0e4c13b803d008a0e548f5846d0f661e94196902705ea0de21cac045072609dc01e8035072a47ac6014395a04e266c49d85490f662fd21c9c277007a00d41bdd2a70f661e946228c0f0b220dea1c5d3cd18710dee5fe8e0d18710de636886b70caa0b7c0d4828f18710dde9e68c3a865b4f3461e403d871e00f214fd5f5000508ae3c787ed0fe6080e2b2802e80df0a5c14f403d808a00d4953832d007a0ddc1bc822b084a1ae42368465106a1ecc8f5887d28d61ea40378cf919de115444682028457008423288350f6621f41158c1686f3119441a87b310fa08ac6374377806a0114953832d007a32b419981d716aa1ecc8f58cf51b36223402f403d9942361c01e86d503d3109423288350f6647ac43e946b19ce362c3d481e91b0100f601e8c488667002462b432da54e08fc00142f5831a2642179c4790e010bae05f82f485a70aa41a0939c853f12bc3308667180508e6636866118d108960048c0484071984380416f80123122097c2391af9019637185d1277d011601a805d18e61b5402280651a0204bc68489bd175a05bc1018d050d7216fc37a865508bd080e02e80652bea34020b7c05d00ca340402289bd175a04bc684803518e626444c9917911c2383467f81e727ca32da097c04500ba0194680803518e61b54340847d2a6a57d44de8d072b2234145d68013058232dcaf388df11c245e44c98225044e094c0cb80ed1a06024e2ea949880cb223401a805d18e601940978d010126079c9e68cfe825f0174097811d0126019455e803518e6188c0b78d06825f00d402e8c7302422eb2049c04500ba3424340806507a6188c3e2836511321f2c683853b1a0a340c26d86612845019602e80651a12024c680803518e6011423095351a0e409c4c891791c1a4c6c67f4065808a01740498d01196e04bc5d68681084e1184a9a8d07214254f428a866100ca027c681412f8d7600d402e8c730daa4f7c2e193e4812700d402e8c7308de32dc049805d0406342401a8c730d76114c441812f1a0d024e0498d048407017401a8c7302421aec2378abd008a2afc1a68cff040651fa097c655069a48ca01dc067007501760228035025e0bac02e42538cc2170437a405d84a626f445888352a6a4a9c11f87a50f5257e423e829f04261344692865b00b90a7e36a829f00ba2e6c5da81e91765017635d86d52ace291c259899311c24f9402e81a919710a7e32a86611a4d094e63088b1106a54d495386d30f5231ec63c80d1030a57e463b4213aa6a2eda097c7b3025d080e029893282df409c0acc6bb08de1b544c8899322f2238437e822702b245b2097d1eb008a00d40b7812e82b30564add416f8daa1094232883502de21fc45886cd0f5251ac0a4888d1a3a346c0f48d1882df20d42328e5d047e1e94ae9816f279a0ccc65c958b1a2107a606881858b760bca0b7cd2d198634540b3c0d1040904be63a888d106a11946308e5d047e1e9463c8c7d06ee376206bc88d1761014e36a9179294a1bf4113944f159e068c029405d8a6634b201dc45b2bce030410d803b02dd0116022805d01ad011602e8d01111a00d402e8c731a02011460d405d871e017413b888d183d017601a8277183e1aec22a805d08ca4a9c001939504a501765fb86d50dee122c8fd8c1c80a700ec002403580ba00d40298167035a04ba0b3c03500ba014c0b3889f1a01059e44f87b3084a2ec49538d1b197614a46ec88e5106a22c48f589610f523474a35910d1a3104be4b38d0081df25e49f24053806a014c76e80d79836020eafa800880a700d402e8d0104ee307a01ac05301de26f402980ef01ae017404180351991020e06b805d0da6014c07781671a922604aab85dd01062c4c21c8d37017e065c9ca884908b6351c32a85ed119e04bc4ba8881120e0f5a0b3d55900a503be029896700a6035c02e8c2d004e0022029c0d700a6059c02e8bbf26ca03ba0b3c0ef0026035c02e87291a921b4c3e28623113239843e586bb1a8e351440d88270caa17b42df84b3132625b430184c1024a02f41c98d4281df014c06b805d01de227c5df40ef80a6017406b889f19920d149f282d30d76237c47188e10f5225bc4c9871d0da6351c0778d490caa17b4259892d0b7216fc2af8d450d9a568414f887a81df1b4c9f288e113261b9c35d80d51a8a16fc58e86f501da198403e8d4280a7017406b80530e52017406b80532a6a57d4001800918621aec61a8b77181630cc2df86d12282195407740a58dce4aa472380b880a730b40048899177e33241a28c2d00121b9c2b185cf05a61ea48f686cd28a6568421c816700a602920abc993204d035e06b81ad01ae227c06b805d0da611ec3d9842502ae2e8422d82a9254e20d48f588b117b251ac5ed87a901a22f5c2dd84c10afe25744b18925121e080a0abc425047e037c232883523da47ac458946b0f52055c0368ce482af0fec32a84b3132623844af93e519c64ac4670413f8caa196c6bf40d780ba1ba406b91eb1dba52e4366800300121b4c62480e5188e) (ReplayFast.packedGroup 6 0xa3404c868b031203545ce8ba10816083c5cf405581aa07dc073805501aa07dc0738189015e382c5e18483084e48ec1ae943f060610ec08340af80e616e406a81f70132062416285bb01f616ec3468dd911be23844ec89351b5e04640da8487083e4fac079810f022a02bc03d820b013a01a45eb4119979607ac27540fb806a2f0408c87df0dce368c34585b301f650c40d98030858b1b4406a809903122f0c5ec84710d1a102c5e781b5090e107c0798e71015e55f40c3828f0416196c04e8be0841f06d420f93eb01e6043c08a820e80e707dc36882c50d760f2c1f0845907ca060c37c8991132627644708daf043633640b5807287cb035414643e1904a00d21e5c2c503ee1aec06a809903121a341f2845907c20f2c0ef43e18d760f845d043e58d7633241f0c1eb096905f60be86f887970d4c5b342c5813254d41624303979e0f845da42c58da24f7c35d81f701aa062415c86f91326266c470893b074a0a861cf82a12bcd0ae69ef86bb17862efc06893dd03490ace8058034851b109ca1f843b090648ec1ae8b9b26ba0a345cf42a188ae11c470a92df05050a3613083ec83ef220c04c41df8312338c0c18cc8816711b4059411b80f6046c6ea8ef6835f54d4686418190861a3400c40d583ee0262059c343051d026605980d51b7e08cc01a845901321b4c0c1818119ca34749f293df27c611ec46f85b90b82194c4ec81df1afd060636986bb08e20c3c6608cf3098a0d2c2e789332b6e477c4ec85c10ca6077c6764099846600d422c80d51b7e02cc04c8bb7174e2f6c23d85490552064c49a889717a20dac243853881ab02cc06a82330302227c01a84590d76347467286d308f60aa49f2832911be0dac1b689d91aca221c0da8487083e4c820c0c233006a02cc04c8bb700d60fbc5d340d58d7602cc04c848d08aa037c36880d5006a0604238830f0816330466d84c5069606d4243841f1266381cadb91df045a27640b585c10ca6043c275820b19da210c0d780968303035401a8455016602645db8471174e15241a182a9051a24cc49281b5090e4fac20f891103010356059818901aa0c3c667840b1ce2336a06ac0b3013206245e2840b1ce22f42059c0990d6e02cc36982a1299a237c47089d91326409c53486f90ca619842dc8233056636fc0db82b901aa13c40ef864d10aa10aa06acdbf0dca03541fd42b997622f5c23d81de8567227c06f40b38d6e02642468455046600d4a66817b11be238c47089d9123a24d44c981bb204e037c0db86d308e22b3c2758d991c0e1a0c1ff88430ed6194c330923f0bd624b43cf82b9090e0fdc1b5892501660c0c3ea89b513720acc4c182c51096201c1cd42b988e21b4c22a82b9061e131465c42b987ca2f32128c47108aa26444c9899b13b2238449d84eb043a2aaca3f83cb06310266aa9823304a2259caac803501320ae46bb8cf91a62064c6c542b98572102c66d8d13167235c2205cdaf22ea06ea128c6b7046600d4a66845911c224d404c8251006a11c42068494857308ccaa98d1d1aca0ae4a02425192ce0624128840b04662604aac955308d2361c6738d1f0ace359a205c0351f6e3522128c6d10caa17b4150817b2aa62c4c0cb82511ac6335499a88df11c62384496896f13260cec37943ef9c6a0a365e8843105190f862cb9404857333942cb8d64854308cc01a4189857206220eac9931336238449d85492b2d06260ea838102ce10940c4803d006a20d41f0865b0caa47aca358ca683ab0ae40ea88350702062402e8167084a00f41f791eb254e1e94a3586270542409c535842108150a864cd85870541108659c8d9087df20d41c08167084a062401e83e10cb619548f5946b19d90f861c0818900ba059c21281d31086555217dd58b179d0a864c8899313b223846ec83e11b0d06260b382fb03110a4e36a86f90b7206fc26b418984660fbc1498c6d0d76059c0c48c6708e2109411f81d318de210c150441999ca195467343ef84660a4c35d846502ce10641f78653084a20d40e9887d10ee1dd43f287f3085a47d21f7c167084a0fbc0e9441982ce062464f84190caa08fc650441982ce062436993e30dee2e3c4c988e11bb2052c64e439591c2264c56d429388ca059c1498425106a08fc3d281d310fa210c1ca87b50832194c43b881723e9106635d8a9e82b30484237845b0d761b5437b8993223a0562149c16703120a4c11f87a51b16102e9e68d6485271aec0b381890daa11f4212823f254e074c42189050caa07a414941d388ca20d443f86a110fa21bc73281d28313119421094be82bb1094232815d031108ee35d812108de014c11d824a86eb027c1ba43fda5324e4215bc2b719cd0f8e3698471051d0dd6278927e8527361c32a8d84842b03240638c6a82ff06a4271415d86ea4e2c0bf821502b909e689b90eb052609e48b284b722250f866d78d6284db09b45f443a58ba62f621cbc7f510f90dee06483fc82cf1ecc0b392a70012000c1cb838104ee4e841d2888d06f50e964468c4886fb22345fe4167a3d6059a17acc3b1bb230320b3c397254e0024001857506fa0e0413b93a10dd203943d2800307ae0ddc17a8c1702ce30fa1bed2a7072e1b4c37b899311c226444ec8009070209dc0e383bb08fa0b7c6d9819710860df41bb8dd907490bd632a82f487af300c32a8c04877f))))) (q (q (q (ReplayFast.packedGroup 6 0x1200ec015000e2e1c00e805f81ce382c5c9401d802a11c40c48b8b2ada381c0bd88831729002e09089911326266c8bc88e112761bf48b694cd2402065c0b5826d07fe53d2003c00b000e03a400e805300be07e41778fa680bf017c6ec88df13b206046d9405f8d7617740c48d451a36017c6c38e73001e165c6b1405fa79a0bbc6b14053802a1b4c6338c750d7632740ea847b2b2a1bdc29288de800f0074003809f0bba06243cc824124fe370427984f504e2208a003c01d01d2002c05680af00a62ce422a86b9023a075c05985bb1542001a029c5dd008a115435c868d00a632f42dd805f0d5e1bbc25a8cb9067e1f3c421841f0401014e02284550daa11c408e81d71bb2019c02940b3aae21abc18486ee815f115435d80af05e6062405980c119d6196c0fc8cf48167353432d81f91aad02be0228cbf1a4602cc6888cbf008a39cc029865b1a5902b600e801508e203a400586bb01e611540578b3918d21b4c2dd80ac815f01146308c770da616ec05740f3802a062463c8ca5190e31ac0ea8a6b032632b47398c92815f1be44c9899b12762384150401d86be03a4057835f0bba02243ef85130b6200742b4878524e103a6441800a815b0054abb91e0800b24cc49a817702da45e447086fd044e56ec88e800480b70bacadd400b8312016c00586bb00c21b5407980e919ca009c6c280ad11be23848bc89d913261be42dc85bb1afe06fca548db30c62362a074c0f30016018435d81890cc2195401380e911be238407a86d513261be42dc800f13b2339c68f8d871b020aa43cc809f031a4eac11183790f9e13d43d483b4818b350c0628d4881eb1f7c1af86d513261be42dc800f11923602079c00b00c21b5435d805b03121bdc4c988e101e6351c67280ad03de092487540f38016018436a86bb0dee264c4708189004e03a2030c6bb002a062464f84bd11c2264c8138ca10da61be453485b90cc2326c04f879924fe090471d84f709f237044a3806081d302b407d409991be01ce8bc89d90077090ca54400b80b604740eb807308de1aec22a800b0076036c55680e919821c042068007050633cc04c893281d3036c22a830100be336c1af846f01d1036e35d81528077115435d846f0312333c01d80450e02198432a85dd19960dd4668403b8312333c1af803b0cc2332c04f87990bce03ca01dc4550d7611bc36a8189079e1bdc1ff899109160c5c663400b88de002c01d805301b6030407a80751a5503d606080b308aa11bc36a811d03ae03d46ec806791be45e44ec86fd044e019c44340f586be11bc6b880e9883e103407440db80a6036c060c0b308aa1aec23786d50a920d0c23189331c0e08748bc89d9047a05dc0b680c10dfa089c443863101ea0e8495640db8076014c0a581790bc611bc36a917913b21bf44448887032e18c43e7884305ca34c2059c19300bd019e318806680bf11540dd823b1265014e22a86bb08de1b5414783cf0dee26444c988e1043608741c283188077115423786d5023a075ca66817b11be2384703917913260d0c37e80ff044d006e74d80da80171aec237811d031205640058af1097635540d28b3921a6237c022833f00a6006c69e400b83ae062405986610caa00ec0058b3915d2017a005c6bb0daa1be42dc804506be002c6ec80d100362384102800f1a7d002e2dc84550d7604740eb8d4d0016027c46f82da82b3115435d814b008a118c139821c801711548bc823b001500ee22a86bb08de1b544c8899304a245e411e88e10dfa00ec11340b38daa02cc0ac418786be4aa20bfc40102fd046e3e7811a81ff409c033c9d900ce2224443876b030e249407f824b06e247020c3c2ab055a22820bcc93300d1002e23786d50dfa002c11340ff849624941b781aa813311bc36a917913b21bf427588890c621f3c71c8cf88017019c2e38965117a23440054073802a026403980ff002a05e46368357195505e607f8015299a19544708935037605e411c8c6f099631920bcd4cd029f238449a80688237210c10040ff802a06246448c63190e198459c8c85008a027c3cc85e706be03ce12082c90a7501ce35d807301e603fa04cc0150d7606242f1809908aa046c369847102a631b40a78c7b0a920d0c1548933126a381c49289d9120e0e24444835b02f1053e2f1835f293a02243ef86e30b6226ec3cc809f04821ff42c7814e82a705ec2068ace8133005404c80728237322432a866119160b8c642405b802a062432980270d76016c08d86d50dee264c47081188237194c641805511c2264c3408b3b194103562ee80d4823302b467280fba99a3322056cdd9073e36140bd8d4480b703ec02d846f0d761b5432980ac820f0b1c21b405b8bba016a07dc0270ca6005403986bb0ca6005407d80ff8da632ac37b899b11d2376463640fb8ca603ce1ca94cc81ab4eb4289848501fd02be04f8152815b11442068a6281331034293405b8ca6005403986d508de1aec02d828e80e70624631834d07c5016e37b833f1326238485a95ba80ab533464f4031abb2358a00ac89f0422026400a80d501be19dc2f786e5036e19249298781059617bc33b80310a0d005606a8099031207dc073807300aa02bc2df85c1199a33ac37380f303be120c056941d002a061c04e84d30236016a079c68b0816083c66c40af81aa06245d28b9d09ae) (ReplayFast.packedGroup 6 0x188c0c7853b1fc21a5404a813121423c1c32d8c5a82db311c99a8c0e82d7017401a8bf882b3033400241538bee06c209ac11d06f5046e35b8252820b000c1124103800605ba07fc4592a9503ee22d82fe81a70a5c06940f5852e151205dc44b0175020e0eb808281e7000c19940e988e60b4a06dc6bf2885029680580a48183199c0ba40af8aea07c2056c461297d0196082806480870844021409d909a17d202fc0451a1501761c08276807b0e0401e405987020172010c56d004100260eb8008804b1b8c012405389ae2e942e08cea800b0014a9a800500be014c0c48ccf08c2109c9a590770806336a029c05f00a6027435b80af00be014c04e80052bea01a433086550182016405683db01b50166a66818311be016467540db800a109c0568b9f299a51ac1b688df10365294a5b40c180d6060c67a40af800a57d42308189173a333419380e880d3116403440ad97461164330806880a7017c00a8005137a2e1c0c48c63299a2384afa899301ce085463580530b7e03cc634405f80be001400a818908c202b4afa8327015e1b549f293df11be16fc8bc8e011a5502be6448183195502b60028461084e017c04e801503122e545e286bb08ae57d4193826d01ce2fa45db88df01a20aa423c8f7d124a0e341b6833f2a722f4202fc09d00be0014afa858880bf017c04e80ad015e194c32a806b000a109c08195f9101e214403193b70d420702057c0af08ae01a202fc09d015a017c00295f501ce036c06040f38baa3e4a06dc6550ca60014afa80e7018e118421381032bf21e641938f7d101e3e641d883db10a2018c9db86a10d3e09d41438f6e8183031c3498f9680bf027400a80052bea017a057c0052bea039c00a8189018202bc0028461084e040c1938843008a03c46ef40af815e2f0c32a80d11bb201ac46f842707b63df4a528bbc8183039c0c48b8b018e321c2ea85bf1f2502ceafa82e909b501a635b817b00d102b60028189002a027421380ad0cc21adc23095f5297e039c06080db09421b540598d4d01d30bb402240db8caa0ec2060c09d01ce00540028427031212b42248bc11cf22ecc46f8f7d055211e40c6838c816717fca6640ad813a00142138461297e02cc3408005084e11840c4953d157e02b2059c0052bea1adc05994cd11c2264c5af40b381ce00540c480af07621b449f140af9716019c5e140ad84f2580204ec9bd000901ce36a95f7299901a636a83b30ded019e36a86b901a237ca00ec09f0f32088c2f386930039018604f87990482370411185e70d26352432a801c806700cc16a40538b761052007c6d3001d008e23784530a921c040398932803b008c0c39578801f11c45314005800a03b4007806700a6005400e86bb1f760e940ef91410749014e00280ed001e019c02980610d7611f46ef940d10860ef2030c6d50312046446f917908fa089a029c0050216019c007805300c1019e00280270075013e35c82ec8077173ca3740238f321a4c88b841f0755003e00280ed03121aec22a800f00461b542378121044e23b48bc88e1126645b4add9201092e013c6ec82c700764b745e1404f80461b5400280ed08de089c8bc8933240204840078189081a2e7201dc0230d761b5400280ed08de089c17088ec80470054007800501da0624011803b18d6318c5c380c9160616fc47288c72ada04d201dc015001e008c35d80050312013c470893501da00ea027d1412b3500ee0348b8b190e0d442df8b1c80471aec1828023002a003c5c381890986318a011c00f0d7600540c48023126a24e4470893122da56ec8a0850d02d602fc5ca86d30dee1be432985b929222e441348a6b01bd008e00a800f000a03b40c4806908aa1aec5c580c72282008c1a88a7309362394219890b05220b52007c4550d760014076800f0daa11bc9eb9571044e194c8bc88f31266278c900849707fe0cfc2dc8ddf02364eaa007c005004e042c01d8015001e005435d804f126624d449c89d911c224c427594cd1b32210c1de8c6c809f318423684552aca125a01dc027000a042c00a800f00d224d447094cd1bb231e4655859705de324a007c18918c6321c59c8044800f173c36687c323da21ec3fc94ef285e10f4413822a800b00540c48007000a1aec007803b18ce2e846718cc90daa16fc0be403b802a001c002800f01ce062400e86d50076031c9ef8f2d07f616fcac38d45013a096419e403b81ce382c5ec401d8312320c5c781831939003e35d8005002a06242e786d3003a319c664803b04d2003ca828ce4807706246649453110602fc672841902f6086200ec015000a1b4c2e786bb000e0074027914127c6237c470917913b2003c01d80de809f001c0028189177e514c4418bdb009e016e0bd8fe0803b1b4c5c793e327be170464d82e301be19544418c9e800b00540c48005024200741878c6b0306318a00ec00502420054003830f2ada002e23881210312318c22a86bb16ce381c24b85c102f624d46348c6d11c2016a002c6bb000e007436a80ad031200145ce800b0dee194c5d286f90b72019c06d829304da01ac0f282ef173d001600380ad003a0624057834d000902be36a86bb17860ae46ec85b900cd02b600e86bb000e173c16e80678daa237c470917913b2264c00786fd09d61bdc318806a800b11bc36a84550d7648cc70384970182)) (q (ReplayFast.packedGroup 6 0x166446f80251721014ea9a81230012006c0298b7500062e0423c934d23ee01ca029c12300361b4c0298bb5042611f4a66859911be2ecc012c9d9050a57e4421881b1116027c3e7802500d5014e00d81232a6a1b4c029806b07a6022655f847908b2022407d94cd0b32237c0859517055204bc5d1410b825e2f3207dcbd1174e2b44136408988b213ec5e7810b17d1014ea9a812300361b4c02980fb2a6a02242cc955b02b62f3207dcbcf2ab62fa2029c01b024654d40f39539067e053c0f3847f084e143c07d8ba701b2014c0adc0cd2bf103ee15480eb046e03ea0a7c01b174a2fa422b82a90492195459f94cd10362394afd890b236104be2ea80fc8247006c36995f50f860284282871d103620c4413847d0232027ca6680df11be45e411380ed017a3ea208cc01b111a2f6a088c01b111a2f2a084c65501dd0396462833081132edc0448bd081b31b4416794cc81ab533467940cd9036027a062c6550b7e03ba032c451081a0d4c248402d88060a6a014c451081a2d3200ec4512935006e00d801d137a0a7a00ec01b003a26f4afa89672a6a0f04004838f180a316c61a8c3f08fa0db4a66845911be24940668c1705524cfc61340278d9a514c2b1806501b1006e4468027003a006c0a5810302c6052c01681f9047e1a046a38d45199200a436980e51a8500b63698d4903d2361a00dc027003a052c0818027018a006a014c35f0bce1e64014401b804e007429682ef090a00b420f8d8b194211f403981970035031629686811c762d940de8a8510aa1e649ec83fc804f031408880270005031644680cd004e04440fc801d007a046436980d51906351c6648d451bb2237c2ee80c501cb198401b40d582222afc0fc80d5197634340728d1c81ab04640888abf03f210ac06a8c6719aa2a640848ce508b20db446f807304ca100c48f8925034e068c07f94b707b20abc158824f049a2074423832281ab044455f842b0552115c1838d630682035208cd5590223009c446801d007a347c6c380cd1a920c1c673410b86da2a4a084d4cd19c90396124836d080603fa06ac4030925027e32a8b3e8113100c044401d803a26f404f93a100b9027e066801d104a00744de8967078257d40049535013e01140b58c2b186611cc0d488491631027e04f80d5181a30ec1838c1c813f11645fa8c0117f6027c601836d08060b9a06ac4030799027e0b5824917e9022623c819a803b00740b3801d111a1ecc41a91fb23d64a9c212946b03a6027c2ee8843027e1aec31381ad011210ac06a8d851ac63c5c64e40d58da216ec01b86f50062319a04fc12f1ac2237c8bc81ad1c1a326a00ec88d003a027c4418009188a188c60780d1272a10f422784390e3a1ea46ec88e52796242c9e48c1e813f007431386e90d76039406680950d9a47b43e1844f10f6206c04c821b11c624744b7809f185a036c6a3409f967e311c208839d0492339204cc15b02e214f204ac6270dd2039435d86d1001231146168c4702b605b42f6806191be238c470892d12de264c03040378d76172200ec01d0d962dbc34682ef012a179c3cc809f2b8600dc94a8822812b00743468019272a10fc38e87b50f7a0bbc41988830d962dbc31392cd0d4e1ab42f8811102460cdc3bd878f006e0254378865b1a86338412481c2812b16b43fa8198803b009c00e406186761bd200ec6bb0c4e02542f38799013e0334a5084bf25fe0464471896f003a19542f6827f00c100762f38d4719ca0924b06801c812b1aec066813f0da2189c08c88df11ca238c4708901121625bc4c986f50b72022404a85ed013216ec6a28ce31a3611640bd860704920d04154847b0c0a249428c851b070e0a9204ccd7d19c2350c68c845b0b5d025604a8d8481131f7c044810b2ba100c64c8899322f223847068030812b16ec6bf4079804e008a033c7c323c5008e011882502b2059c0118079000600240338c27186a03cc23c8095187e54d40668c5b0ace305a04ac3c10045019e01183672a72008c03c822102b200241bb86b92a6a0efc19681a9204e264c06688e105e9008e011835f02c6042c3ef80d48047056400180090046309c62480f31672025460b402382b201e40048095004631146078dd90132019a011c07902b21aec04a93cd0012053c0848c230046304a0a7c167008a008c605410982b21aec004816f02fa05d203cc079104a0564084800917ee0564004810918021ae40018c0500f20f04a9a8bfb07ae2124aaa410992ce01e60ac800900f22ff40848bf702b200240018c0502ce2fe40bb83bb029e2fd20bbc2b502b2059c5fc840b09562fea084c1590012300459c8bf5012b0d9404a407982b200240bb833f06ca0d7c0b5818102121b9c03c4181988a303c60f81798552092407d407988a205642ee86bb001205bc2368497126624d436989d911c2477c275888900f2071a0bbc17702b2000c1d1417782b200240b5809502b200240b78177188a040c6078dd908f6237c47089d913261a0c53587cf1192310a0bbc159000600240bc817708da11440ac81670012102c0be8c130a920aa41a18933124a381c1c481da82fb11b40ac8b390b763034608827b06e630520bcc1590d76000c004817502ef03cc59c8c1682eb11b422886d1068e47820b7cc23183e0d5c60440798f9e01e204ac7c502b2059c00180090dd2) (q (ReplayFast.packedGroup 6 0x3643d992a723f647ac2a095ad0012044408c80d708ea08fc06f865501a903660108007003622345df40938042001c6a286ed199101b623a801b01b100861c780932bea00240039535004201b40018c3102d630cc3698c350b7e058c32a80ef181501b62178093000e227c631889f0126001cafa8c87004211841938045068a1b4c2df9535191201b403e80ef163a1ea4645866101da4edc2ca8c848043024cafa80070036008444f8b8a81270e3c04940d99c1a06a4476944b11c209b206ac6d50dea291c4c981a905f5024eafa8009000e024c0108003186230d423e85bf0d7254d4619865509ce291c02281a906ba54e46154093885e024c0038461064e0114afa809d199a0d24197409d863a3802049c42f000e118400d8327008a2e74154842708fa57d45e180e708b603446ec88df22f22494a54836b032e024c0358681157e027420d8bbd00c60f441e493b70a3a3daa049c01b000e57d45e18dd911c2264c471896f11be54d45e286b90daa19542f686f5006e2bbc18f8bc08043001c00d8b7700422f0a03bce0122f2264436a84b280a7059c5bb40258492140c16a87a9086a542cafd4007804a024c003805300c2021c004406182c601da029c2c3000e024c012801b010e0024073800301ae037c369888d188a031c2df8f4f01de175432d8c42800f00940b180930036014c2a087df000e039c062888d00c100660b187df000e039c00c8f4e80c3058c3ef800719c61b4c2df8b0311be45e406a856f00c103560b181f905de0adc1198c66818b006c2a0888d0192338a030cce509be3382029c0c501aa014c44693e511c2264c472890b018e1aec01287df0036058c07380930da603642df86f501ba037c030813e81bb031c3ef86e31eae2214000885510a2213403187e102aa1e5441887fb10f621f419f86a3087210f48648b1c81b34f94470899311ca242c06387df1b0a046c6be80618f32175403087f9067e0eb206ac053003600940b180c501ce1a3400c80c71ea21bc47a740198d1a00649ca843d08721c743ef87f50fe20cd419c92bd022e49aa029c0c50126009400d86bb00a604640bd94cd11be238c470896f132622343698bd90b32048c5eb80df0baa08cc07e850480a7024c0628025003607e406f86d100a608cc28240c5804a021e05094ef104e021c003409f883e01fc7024093904a0092039c0c7223501863ef8dfa805b027c68e4025911a006c03983d3005a009473087c516de226440d86b50d961f2c413809f1b0a2c0c470899300c235fc05e87991be101ce4468072803b100400e407d8da20422039c073005a1b4c0a4802500361aec8a088e311c225bc4c9807d183e0024050888310363474a90811b01be03d468c407d804a00b40398149018e1b4c00d807d01ce346c2df80931a3a16642b78d1881271b4c2df80ef0ca61aec8a088e1132623944b088df13b245e4063801b0e3a1b2c9ca81f905de06bc00c87a90f7a1ed421f80df0b02550470680610abe1f3c63a8d190dce175415d407d804a00b403981490d76450447089930da6006c05088831036347404f811b01be0a5c68c4077911a303a039c02d004a0e0400d888d0da601cc03b8c0f00122454050888311c6238440d8ce5031e25bc4c980db1502046c29f80de80ef0aa4012834508ae006c016807308f60e0435d9141018e01b419488e50f52242c16a83890e3a063c1b48fcc80e722340168025003601dc0398ce32aba1aec36985bf160623844c986f50ca6237c4ec80c908b211ec19780e518ce03b49f58cd52a2e0c2c44595411086037c00c807d19ca16646704073805a223403b802500361f0c0ca80a1110610fc67294cd11be45e4700807318cd01de1548025068a115c35d9141018e01da039c6cd0dce00ec06e402d870210bc01695f500120094a9a8073000630246118c25184e1b4c0624073913e54d401695f50d76006c0738461004a0e04a9e8073058216fc58188df11c245e44c9833d1982318436994a923a2166406c86f5032e03b465e8cc30ca6024a039c3c7197d00b62308381005a0d8c07b402daa6a57d401286bb005a000c00480d511be239447188e1121625bc4c9807301f60d140bc40fb982a305c369817b024501ce22c8073182500b6afa86bb004a227c9a6810b042a0d2422c833111be2394463890b01f616fc48f813902f23194047802d051231a2085d5352bea009470088ed11c2035658193e501a903ee2c98c6a80e7031c2c940618da2170432d86f4804b03ec004802500c2035c039801b0d7611640858119299a05ec46f88e311c225bc4c9888d0da62f6409180df07a62afc2a08111025f0aa4a8b41238caa17b418a86f48217116400480d70036188c177854102220aa4446951711be0e92030c009003654d444f800316fe2e0403586d30caa17b45c083810d76050403095f281f7009400d95f523da1f0c050889900e6113c38e881b0a82046404f82a901be03ec9f6811081f75334a8b88de8113107c03f8874804b048c004802501ae01cc00d85050da6014c06f83d303f2022206bc01b111a2dea039c01b01ad014e00d86bb00a60464a66817b0caa17b406c88e311d225bc446869d06762f62029c01b0c460bbc34681110032383442188ed168e23841d24025aa6a048c004801b0da60e040298b7117122e4c5ca847b0a1a) (ReplayFast.packedGroup 6 0x2454af994cd02824f8c60a40058da6003c003801308e222640028e850062053414740138da6003c00380131d0a00c45c08c4727c6305400582b506aa1f32009c00f000e2264002400f8d76001c0098451001d004e35d80070da61bdc4c889d9132623840228daf00160164412801280b31aec00386d30dee264c470804500160154002809508c2099a02ac16300150116004801b07a6071a010c46100161204003800506aa129a009c013004100de412800a806b0e2c5fe400f881a003a013c00b000e058c002401b800e00140ac83d2802b009c1e1400b800e01e4022800700f2002c01b8058801700dc0058007006a01544b3801b07a60054afa806080ab00dc0058069023a0f4c036403580aa01bc0038005006e002c01a8007048a060c0188d2a80df00dc005803500623092036c007002a30241878c1e80d300dc003801b02b2008c0138c26803700dc003801b16e9015601b800b006a001c03c8031176d00de01b800908f6002c01a800700aa06e43e786830a56277202ac037008b00241e1800a806f00dca9a804500aa00dc0058035000e060c03495f501e501a6003818300620176afa8c5480ab00dc005803512ce0114a9a8b81006201acafa8002808b002c44f8037808a00dc005803d823a0f0a01bc6d308f6001c0058035008a0154034893313b2221c4218939126205141a58451006e1aec07991df077a00f202ac045023a00dc0058035000e060c1e18c44806f011401b8007000a09140054037800e00140058035006e1aec02a4037800e0014311800b006a047400386d30d7600dc4c988e1030653346c24045808a002c01a800700ba01b403c800b006a11ec00386bb048a514c5b9825f017e0aa41c6944e80db001c03c8b7a80bb001c011800316fe2dec0358b3900622dcc3118b80808b001c002800b006a188c00386bb000a011402ac7c50f96398441380bd024a1e3c3fc87fb0b720212022c00702b200141e98bdb0063001c018403d815e001c228834b007a0112018c03129990116003846d028d002e005802d800e01e2005c02d00162e240038045000a31845fb8083061e31d2022c02d00162e2402280071132060c63c400b80aa0174016847b00da002cafa807c801700b402a805d08f601b436980932aea002c08280df018a07e403740c5800e4f8c1478c66801701b400386bb00fa0314569800a818b001c5fe8e85190502762e78076812711ec036889900fb001c0048c0103062fe2036c0070d762dc45c5808311fa2e3a02ac007000a226400380050c4600b4003800508f60f4c036807d0f66001c002842f00aa321c0ec8c8280fb001c0a29027195501564c9899b11c224ec02a834b2a5901b61e987b30c462e2c5ca80cd1cc1016600388830c460024002806116e9013e0fc80de807700ec7d4402d805a54d4003804f000a00b4441800901ce3d6c05b8b7f02423112027c623005b001c01695f5009e22640c48005031e47b47f0844f00b201140bd81211a3901660038189000a063c7f086d516660262027c02d000e22640c48005096100b60038009000600b402e805900c2013c03680f280c3001c00480450306308a02ccb8100d601845bb402d800e00141e984670f8a01f4049804500b210bc43e881b024200b2049c007000a1aec36a8e0122f2264409087b3085e00da03ec007000a0f4c03e804500c22eda03ec007000a1f1423383d30d76000c3e5887d104e01f432986550cb62f8c09285d50f32127a03ec479000e503416f890523b24284319830d0d26424c4dd905280db001c00480af009e0e4cab4406988a21312030c0070caa01a2021c6d108a2001c0bf812116f100f68ef85bf072500de00180df000e409c37c8bdb0b7e3612018c8e102ad004e5818d628007001c0018013000900862548bda80370f4c00240198d2613b2003c88d0032001c018803d254e00248f58021106a22c43d4801b018a338c0308ce5084a1b4ca35818519c1006e00c883523d64a9c01b80210036059c212823f28d6037c36983fb013900f673087c500860d641d34031911a00c40108019254e00241be91eb006e006c64e8c9f0f6608fc2df806d18cd001e4468019007a1b44003803523d64a9c01b80310042327464f87b30b7e19540778c668033223400380d5006a00840b1801b01ae002461680370126351406585bf1f6e006406f807d1a8d035e00382b301ab00c40108007111a320a01bc021003603643d992a7106a47ac2a080090232035c212823f28d6037c44686550da2008400d8bd9006e2f5a036c07d01bd00c601080310b7201b42df80d502ce1094953883528d622341fd40d58042001c00d8077111a351203bc8990f860284a778087104e02f47b2406d80621bc4010801b01b21ecc95391fb23d6059c088823f084a037c0e9884300d900c636a80210036035403b91eb254e059c3d991fb106a22c411f842501ce1aec06f946b01ba03147a48f4f0fea1fc47a38877091e194c01886f481bb008444686d5013b04fc0774077911a001c010807702c6024c06a801b013a039c0638f4f0daa03bc0048c2d0032175406e813f01bd027604380768127008400380f680ef001c01080d500360114049862307a601dc32a888d1a8d024e0038045013a03544468092813b00840038899013a03de4468cc8813b027406ac0210036)))) (q (q (ReplayFast.packedGroup 6 0x47c409080d100cb0f7403440199b7e3edcaac83ff083e10940db86e5012e494c34084450cf6378c07084a327d211a46f5864d045e168c1f4814f00ca013c03c810b01ee0db40bd801900b2031c0b3406580ca02d406180e304ca017a071d04b2092145c8234065802202d4061806501e6023c49b82651202412c82485230545030e09e8011021102d608c801101f5026e8f48116812f4fa421c8681045e2174430884d1f6e55640db8dbf012e1424ad940978836168c2d587f91002026c1b440198dca1a040db841b01c605643d9811d045e4fa40878115088210e4221809700f602d43cc84f10baa0a5c00c81ff28b902d634081b7023a1b9400f83dd0185025e1038169012e3bfc05a82fc824b1f143e58e61104e049405e84cc82b3008c09140d39036196459f408d88aa0ea202bc46b09390076200836d01fe1afc72d851100390106013817c8043010402b85e502e20084634808d0ca619e43428c6f18da17b459f86bf299a206c471896f014218142608c6a811b17940108c6902e20e040eb936f0e162e1c2f080e7042a3cbc7a8818f0cbe19c463740218bca023434286c326661c2c35385e1004102360b8838103ae063c04680d319b606747df9363039d034e9ad86db08fa05c4329867919f2067c559840f269a3392046c1710bca533446f88e322f223740698fd70cf202344eb8cee81a7194c9ad4057808205c402e80d300ae533447188dd02b2169401b4159a99a237c8bc81d713ae03d407740d3910607e402d80ef0d8211f48f7408d88223fba020c041011a008c0ac805700d2059401b80d31606220c02d416582b2015c32f81f901dd034e0ac80570ca6034c2fe806081a7237c48f81d7039a034c077415983ae196433280ef01a600da046c6e10082194c9da404182b202340bc86e10d8e059438480410302103c0bf41818bd22e820bfc1650d8e1b840b8838103ae3f3c435886926a23f6485e843908524e7c1188fc907ce09f47e5404182ca1a1434781710702075c08e8041081e3f3c43490bd01524e7c04592368083338467280410226338a0bcc08d02b2008c034817108b2075c208808b20f63a6402b8689015102360ac838103ae063c3428689006e54d40b88059081e008c441806900b6023446d91e882b305c41c081d71fae063c0ac81711fae0e040eb818f02f205f6011806882f30474441805b01ce420a09dc35d027505de79f8f35053a3a2a0bac23300b900ce47288e312162474019413b804604ea0b7c17129e2058209dc13f004e4d3402f83630272116c08d95f52a6a014c09d80f2825304fc094808b004e017c0b8841102db3f3c75a9497299105ae208809282cf115c15483410492242416a416186da05c4a86415ba15241dc14e8ec681c7038c20b809a82b31b849994003800607c209ec0030279055e00194ba82ab000c735414f800651120a6c0031c9d052e0018e428293000c6bd4147800630620a2c003143905060018bd4827f000c5dd413980063312095c00318fd04a60018c288247000c5ef412180062fb208dc0031a2d04660018d40822f000c6ba4111800635ba085c0031ad104260018d96820f000c5f8410580063672081c003196503f60018c5c81f7000c6bc40f780063632079c0031a6503be0018cfc81bb000c65740d98006326206bc003191903560018ca2819b000c5cc40c58006312a05bc0031b1102be0018d828133000c669409580063562049c003179102160018c368107000c6ae407d8006357a03cc0031a9501be0018c4080db000c629406980062eaa030c00319bd01760018c7080b7000c67b4059800633a202bc00319f501560018b8480a7000c697404f80063482022c0031b25010e0018be6807f000c6a9403b800634a201bc00319e100d636080c9093500c622a87a3289900b60018bdf17aa10045e4402780061632011c003007d008641992cd0e39006e0018ce90492352a004c0090027000c726400f800604aa006c0032a61002e0018ce9069e2f7a004c00317be2eac1a18bba800b000c0024007869611b47178e20800b092466f4003800e000c3d981888007001c03c803700aa00140018027001e003406f80090026002a006c6d30006001c32e8adf27c6266c0068cc8801f30b41878c0a800b009c001800700a6002444184b08007001c00780032bea008a001c00f08c200140058007003654d401083d32a7a57d4041835d0006039c60b8073031e2dcc0a085cc8043001c32e86551702060c02e401b8042003e016800f000a006c013803101be07e401d4031804e002c003865d0816010c5bc8bfb061e060c60680511875006e0078005004e00c4027800b000e19741198034801f002c003800f000a194c013801b0bfa00ee35d800708e223f40c7805500b62e041878c148037009c0058485000a194c01886cb106600ec06f810310aa17bc00d8e628077197432d827b188500c6003818f01323f8200dc1c52c0e2b2c02b92512516062c355812902c1003e0a58022800b00b40029535004e1b4c0028007001e1aec37b899311c2245419880b700364f8c4418c1280371aec36980070dee264c47095f3066224544cd893b126211645b98b7b08e2149ca3f8385020d004e3ef803a801f1b4c00580070d761bdc4c988e1066202fc0e840058da600141e9801b000e1aec37b899311c2) (q (ReplayFast.packedGroup 6 0x8c38e88830fea039c0548eba8197075c01380c1867e063c033c06701f201e404184710061019e0eb815480bb019c02e80d501b210241a8802703c2035a033c02303ae005406f80270042032c059806711061a540c7905d1f9a030409840cb804e03241a8807908ee10140b8836d04d50326085835100c1002e1a9800a8167039c7a3808b819200d402d4047800e008c04591eb004e041c0a080cd0532010455288df12e6011c058c01500d5022e003808b1cc22a3c40d86b501621ca406b91a109b102c60458a8f0d6a3a74730881b2bea001c05880d9022e046407d8b0302e2238c4b793d1002a0522045c007016257d4230808b00ba035c06c80dd08b62c0c9cb88df025e04aa045c0b101160464afa81171606238c4b788e5121604d40308015029202cc40d80db2a6a03ea059d5fb0f52140a045c0b12bea022c04c805b1606237c48f8015039a03ba045c483004657d407380b103ae00d406580951bb2237c472891f118e022c1a7813301da02cc373823500fa065c7bb8849050204ec74840cb88b6008cafa803501ce11840eb836d080a05c410b88e3123a0e6440d887f0d9615e2058d5f500460504090809306da10140b884590d8257cc471891d0732206c730876500d1001e00380230db657d441280b1019e4794476842f019601a409f85970125032e0eb842f0db6479447788a311e2231ca9a95f501c6025402f80830132011c1a280cb00fa0b5c07a813c81c71b6c08691e511da2384a9a80e2821b1b6c8f288ef124606740e540cf8282045c08d811903e638da058c6db23d6009c083814123ca23bc45180470b4201aa003c023000e033a016c1d702e20d82003c00702c602c40168021021a01e4978817108ae031ca7c410d881245ec195402180420262016c475024601a4049802d25e20db40f08171045102c68f58027024602c4083400788ea001c3d991eb004e00240918107081200c2003c475000e07e408680790126020c20480bb006104360eb818f080a03e60b884291f9d001e23a80df150e23bc49181cd00f2017c049840908aa001a067c10b044205040138119081e053406783d51b520d2c01080e982c6046a067c6db126624d48bc88e12baa387c71b809b029203b4718811a805704341f8802a815b022c0b6409188ee05bc0c8821681131b1c0114063a1a2435201cc06300720c4403c403980c602241a8803881131b0404494e91219022608e82c30016006c06580630d8200cc0bd80f706360952019c4570066087a031c0cb0ada0b0c08e83ff004e055c073806308ae022400d800b0d820244056821f1e622394471890b123a0e0c1cd881b05de03dca3584dd015e13047b140ad81960e440bd8f67106603da048cdc5264a4ca47da931f1dee05dc0bd80f681131034031c091004e055c08e83ff1bb223944638e45027a1a4c3cc946b25b221d441888530112018c3f040918ada0b0c08e80e70196053c1b48f4680a7017c206804e806b031c0688120804b11c423d804e802b009408f8035012208cc056801500a502ee02f834b00f1014e05b834b00a502b600c93ed0466009401a80f9015a116444c8003016e045c0b88e6102960db440d80ce815b226404a4025806a024401280c70159009601a8025015b005402d407b82e6020a012c019004a00540014025802a116c01a809101f202540b8821711be239447188e11216247449a80ad004a08cc9f680b7085601ec6d440ad81f20254048833f06a20d1405b80532a5e02b408b83ff06da11dca6c4035803215b4001809101f200d40598df527da017c08c847b0e5201e422a91e908120d2c3d140b381f202cc9f68118816703e400c856d0006024404c8dd911c224d423b80b3293e01e2059c0f9003215b400180910132376447288c711be2444064811d01660cfc09d82d7027a072407484f10baa07d2059c461090603e423b80190ada000c04880991bb2237c22d811d01ce032410880b3124a0dac22680bb21b604f40899535010502ee04c805f01760d140c79483010502ce15382a92376017a01ac0b302b24fb42b68091023a039c00c800308b20f7c47288c711be1b040648035024e0b5c07280ed0466059408885d509de46ac1bf8f72822300ec01b812f0221049e22c8233067e288c0b24035812200642de8233006a03d401b8345007500d62b680910032000c22c83df11c6237446f817102ca120c01a80ed024e08b40cb841103d90596085804f025e016201ac56d0122006401a800280e70cfc1a48073027100d6045803482b34fb404880190ada000c22c83df11c62474059811f0216054e80d84d8823f0d8c09240b3803215b4001809104664fb40a5848d0192053c04640918032008c02a80f9012605c408f81232a6a063c08395f501ea02cc0548121008602442608ea0823f008c07c809304664fb40fc813f0282041c4d8819300c903e60118edd0466009c00c805503fa0504091840908e207e43d98107001200c2071c05f299a03ca070c097024611c408380110125025e0a78123068e04fa03dc0b7012a100408b4065a03601a200cc22f003206dc3408209023e043c08a807b2ab2083402480f902a6007a00cc1b70d0255647db86e507fe107c212809724a611146f1864d0cf608bc07085a309460064049813f0282041c1b6817b01c6059c03240e3817e) (ReplayFast.packedGroup 6 0x154c0038021099e1f2c27680e7002e107c1dc8029804e3cba010d23d0046002400e80050bfa154c2ad80210099009e013808502f603f2013c17100f5007691e802300120074010d5f500ed007691e8023000e00142fe91fb003a20c43e5886d10ee039c00b83eb083e000c0c78f411ea20774797401d803a0ebc0048803247a00140118e6110da57ec03f87d906d1007691e80050f6a04b403f81e28013002441883ae80131f9c3f795fb1cc2028485e8023000e005c07387df00123d1a00cc0e7000e005c001818f1e5e02cc0b88066802b001c0058f46802720c412e4011802e3cba003c013000e006423381510126004402a93ed00d64e5473080d3020d004671a8018800f007402a800723f601a400a812308e2024c1a6801100ea041c4418120802b007402a8019090600544218021052a024c034816b049210749a580ab08760d741fa83f7263a02044e98062804300740238054802b00642418069003a008402a8015027e04ec9d080932a720504202836d08ee116c124816112324e5c4ec891f087a222c99783d8802b01a400e847b05520064241802100aa116c1a080290282107400a888b004e27744ef8263112e228c1b5930507e601ac0cb918f2a6a041a00ac01900d2007402a8029028210741a084830f9e0a5400c8015003a0154034809302d605c4124802b024200d4360803280571b9ca3280a50b9e02e408a810f2a9e36d40158fe500923b92014c3c5008d009e23d83131115007600c8e350009006600e8121003203340138427005200b403481e7002500b60a2801308fe47ec07580928053009c09f813b2979009e09180cd003a048400c8027027e00140b1815d00d20b6404940278602006400291fb05de038200ec01d2bea048a00ec48d0139006600e8019024201540138461254e54d49a68093020e39740a18140804f4a9c0918055113201a4049840f1106041c1a680308033007402a80cd0d82006403591ef0052024a00cc0cd00aa009c091856d0052024c20781f901c2058c00c40298d821ecc03480d12bce237c8bc92f123f60502013c6c1269a050497888ed11c237646ee8069287a024a00ec47d01990066034812306220482006c0e71d7601a4090812301260b640664005800e004c0028003254e000cafa80c5001a0d4444c8146801b000cafa80c500de0214200845108d6124449a88e1299a220c07e40058026007400293650026047400e8027000a00640068163012d006622c845500f10036009801d004e00140068117016e025423580110c460412006c013004e003408c807923d2465402b400d802600740028027001a0d640ab80190216026c08d88e1126a00a200cc36d07be237c4709179123e24d402b804f26ce047471b884901aa006406f400d802600740928005804e0474002802d02ae002c006800f01ce005c01c911b1f6a4c7ca518f6880730164030921500b500b60028027023a1184a9e80e7002e00b403080990806109c19380731ee100b6002811d069e02ca002c33f000a009c007800d02ae005c0168039016e11c422e80110f521c74082402d80b2016c238920c801f025401c8098800b009c00b811d01ce11841ae813b2a7a3d0c00780051e89003e13093af00e2003a002c265000a046200ec899002657d401e8027023a002c3e1871d29de0284016825b029a021c0ab801d06d202d4132826f20be219c879402dabea01e4085836d02ae03dc07f889900350036006845900f1007608d805f027200740794017823a022a009c007004601540099365004601541c7802300d257d423081410126039c01a953d080609242138f608027008c00380550046048c0a084070046048c01180130126005c7308623103626c4083401786da005c0118883014254fc0834017804601a423580750241004e01187b3008220d48f592a7084a51ac083812101ce00d4ad5804309823de2003c007008e008c009814102460334204846b002e1ecc02092a72b02048200bc02302460504235840901260db4016801703f2041c00e805c802f008c091814108d610240eb80df002e06844248051201d00b60118093024611ac204806501be06844248051005a403a032c36d0046028c0fc813f020e064c02ec065296d0146011800102be217436080a10241008636b80b08027004c02e8023008e001c01380510106008406b8099023210242358dbb07860252010c08300420184063847101190086041840f004e07840104083804e042c02c807908ae031c00d816e80a3075c013802300a2042c03c840502e210a40564051804e014408c840908d600c4311808280a3075c0138023081e01441ac84291cfe052c09483d5126a238444c8265013501460eb862309d1004e0238007067e004c028834b0176024407440bb804e058c05d409188d61f1423380c1048e0242060c36d08d61f1423382f7054e53b40a940518f8a119c013810b01aa01e422c8171080a0db4028804f08e6024412382f705f20a9c05f94ea81230db420284592a2a531c0b7405180a20b4405b82470201004e01380130192019c1b680c100b2115c0638171012103061a8817480cf01e41a8809880bb011c02e81d7004e188c0c78125067e019a02ec1d7008e001c01380cb0f320174419868904ad0176003804703ae009c060805c8197075c02e80cb01da))) (q (ReplayFast.packedGroup 5 0x440004013818602ba008d18700050006004800f001a1f2c00a8b6f0d46384c017878f0ff2398444c807f10ea4dec0f380070016058c19f871d23f600040018e3b0d26004c008801f076e48e2009d37b11322dbc00180011cc250642dc86b508ce00ac29b8053005a02fc0098a67110a5524840804b1d8214848514013a10e056c25c81fb0f0a0fe2008cfe1110a3f6a001c18f004e000a007c00b00120d7c01180890bd242f444087f910ce0062006c01500161c748fd8009001a57d4a7791ed002610ec21c843d0ff215942f085df005e001c00e8e03031e009c010808f1d31003600788810d8e001c00b800d002220c400480e700fe00a67ab8f5b00372214000400f801a00540088831005e002400787f900161c748fd843b0872118400e85d901ce001c00b801a803b027c1b440118012003c3fc85b901ce002c19f871d23f60e5c85e887b000e005c34f86a30d6a006c20f946b0021006e0c780288023001c00b844f1c76107c4378ef90b6e03b48b7400d8012003c3fc800b001a0e5c43d843d13b5003600482bf001e006c34f86a30d8e1e9c2238443057a0074006885b002221a41fa83f71c7602044dd81b51bdd0036004800f00361b1c00e871d0e4a136c35187a7057a001c00b80e700160cfc8fd934d161e0032016c02b005a05ec07280f1020500b603e80d7011e1b5c09b402b807e05ec084401d8012003c6f8401b80120bc4440400f802a002c3ca878f005e4d340074015904e0a2c350887a801f1f841b4400b8e3a47ec00495390ff6049498f800f0026008c00540138f1e1e5400480a123da209c21e8202801f00243fd878f0f2a1b1c85e8881104e219421e802f0f4e1aa4383400b81ce001c005800e801348f4011800523f600243f287ed0e3a54e400981250029004e004923d000a02848f68867002600664328859087610e40534015800e002c98f80e7001f005c00c800f1ebe107c00d840d1ee1002691e8005269a0022006c025007e02bc01b8045059a00ea004d23d000a00ac20f80150012200c00e91fb0046151c1b48013064a0c84050887d0876489c45b81fb001900ae00a871d003a48f400291fb031e009c01581e71cc22264434800380063f3c209841100f100ae91e80150012200c01180112bea02840098368802300148fd871d004e063c011800701ce004200ad23d000a008c3e187c50fd254e400380e7002e005200ed23d000a17f48fd801d005a009a00ec009003a48f400285fd23f6008c015802d883e21dc96c8831017900ae003818f015200840478ea71d4a148c75440218152001c27f806c803b48f400285fd23f6008c004801d0ab6) (q (ReplayFast.packedGroup 2 0x1f0c3e287bd0f6a01fc00480e7000e005c0144001a3f6002438e800b067e0054007800d26f6079c0b18e610f9622645b780250d46384c03f802f0f1e1fe4008887500025064223844325aa0fdc3c280030d2607ec25280128023107c0c780271fc2006c7ed4001801e00345b7937b03ce1a7c44c871d23f6) (ReplayFast.packedGroup 0 0x923d0009000691e80230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37854 : (runProg 6 (evenMask 217) (s37854,get4 s37854 0) p37854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h63 h80 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u120 Z2891 120) u128 128),Z7249,(R u1 Z3 1)⟩,⟨Z606,Z4003,Z606,Z606⟩,⟨Z1414,Z4928,Z1414,Z1414⟩,⟨Z2156,Z6238,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z128 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7449 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z995 20),Z4226,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1581 93),Z5235,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2278 124),(R Z6626 u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3512,(R Z7587 u128 128),(R u103 Z330 103)⟩,⟨Z1148,Z4452,Z1148,Z1148⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨Z2472,(R Z6838 u128 128),Z2472,Z2472⟩⟩,⟨⟨Z489,Z3732,Z489,Z489⟩,⟨Z1307,Z4744,Z1307,Z1307⟩,⟨Z1948,Z5711,Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6993,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2969 u60 60) u62 62),Z7310,(R u65 Z26 65)⟩,⟨Z724,Z4031,Z724,Z724⟩,⟨Z1451,Z4969,Z1451,Z1451⟩,⟨Z2186,(R (R Z6326 u16 16) u80 80),Z2186,Z2186⟩⟩,⟨⟨(R Z188 u84 84),Z3328,(R (R (R Z7473 u16 16) u80 80) u128 128),(R Z188 u84 84)⟩,⟨(R u20 Z1011 20),Z4329,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1653 u80 80),Z5262,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z356,Z3574,Z7660,Z356⟩,⟨Z1181,Z4515,Z1181,Z1181⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u49 Z2505 49),Z6866,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z522,Z3793,Z522,Z522⟩,⟨Z1336,Z4802,Z1336,Z1336⟩,⟨(R u103 Z2009 103),Z5838,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2708 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2991 126),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4077,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z4997,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,Z6410,Z2229,Z2229⟩⟩,⟨⟨(R u14 Z255 14),Z3385,Z7495,(R u14 Z255 14)⟩,⟨Z1091,Z4374,Z1091,Z1091⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6789 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z389,Z3633,Z7742,Z389⟩,⟨(R u20 Z1202 20),Z4563,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z551,Z3843,Z551,Z551⟩,⟨Z1358,Z4828,Z1358,Z1358⟩,⟨Z2048,Z6022,Z2048,Z2048⟩,⟨(R u120 Z2773 120),Z7178,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3087 124),(R (R Z7429 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z934,Z4104,Z934,Z934⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5208,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2253,Z6510,Z2253,Z2253⟩⟩,⟨⟨(R Z294 u78 78),Z3452,(R Z7530 u128 128),(R Z294 u78 78)⟩,⟨Z1122,Z4426,Z1122,Z1122⟩,⟨Z1762,Z5454,Z1762,Z1762⟩,⟨(R u109 Z2412 109),Z6810,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,Z7803,(R u65 Z440 65)⟩,⟨Z1241,Z4650,Z1241,Z1241⟩,⟨(R Z1894 u39 39),Z5653,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2575,Z6948,Z2575,Z2575⟩⟩,⟨⟨Z574,Z3884,Z574,Z574⟩,⟨Z1388,Z4859,Z1388,Z1388⟩,⟨(R u120 Z2070 120),Z6122,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u103 Z2829 103),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u49 Z2902 49),(R Z7277 u128 128),(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4010,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨Z2161,Z6266,Z2161,Z2161⟩⟩,⟨⟨(R u20 Z155 20),(R u63 (R Z3235 u61 61) 63),(R (R Z7453 u16 16) u80 80),(R u20 Z155 20)⟩,⟨(R u20 Z999 20),Z4231,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1593 93),Z5240,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2282 124),Z6666,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u103 Z335 103),Z3530,Z7605,(R u103 Z335 103)⟩,⟨Z1158,Z4476,Z1158,Z1158⟩,⟨Z1822,Z5515,Z1822,Z1822⟩,⟨(R (R Z2485 u80 80) u128 128),Z6842,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z501,Z3738,Z501,Z501⟩,⟨Z1315,Z4770,Z1315,Z1315⟩,⟨Z1963,Z5720,Z1963,Z1963⟩,⟨Z2628,Z7009,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z2975 124),(R (R Z7398 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z750 u13 13),Z4062,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1460 u84 84),Z4974,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2192,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2192,Z2192⟩⟩,⟨⟨(R Z192 u84 84),Z3339,(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z192 u84 84)⟩,⟨(R u29 Z1044 29),Z4335,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5271,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2319 109),Z6758,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z363,Z3593,Z7668,Z363⟩,⟨Z1187,Z4520,Z1187,Z1187⟩,⟨Z1838,Z5546,Z1838,Z1838⟩,⟨(R u113 Z2509 113),(R Z6880 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,⟨Z1344,Z4807,Z1344,Z1344⟩,⟨(R u103 Z2021 103),Z5966,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2734,(R (R Z7076 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3018 63),(R (R Z7415 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z894 20),Z4082,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1494 93),Z5006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2237,Z6434,Z2237,Z2237⟩⟩,⟨⟨(R u14 Z262 14),Z3399,Z7506,(R u14 Z262 14)⟩,⟨Z1101,Z4380,Z1101,Z1101⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z398,Z3641,Z7749,Z398⟩,⟨(R u20 Z1207 20),Z4570,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R u49 Z2530 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z557,Z3852,Z557,Z557⟩,⟨Z1363,Z4833,Z1363,Z1363⟩,⟨(R (R Z2055 u39 39) u56 56),Z6046,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u126 Z2777 126),(R (R Z7188 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3094 124),(R (R Z7434 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z979,Z4200,Z979,Z979⟩,⟨Z1553,Z5212,Z1553,Z1553⟩,⟨(R Z2263 u60 60),Z6542,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3458,Z7546,(R Z298 u78 78)⟩,⟨Z1133,Z4433,Z1133,Z1133⟩,⟨(R Z1787 u39 39),Z5459,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2435,(R Z6817 u128 128),Z2435,Z2435⟩⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,⟨(R Z1248 u84 84),Z4655,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5658,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),Z6959,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z581,Z3950,Z581,Z581⟩,⟨Z1395,Z4869,Z1395,Z1395⟩,⟨(R u120 Z2076 120),Z6158,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2870 120),Z7212,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2927 113),(R (R Z7297 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4016,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1427 20),Z4956,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2176,(R (R Z6294 u16 16) u80 80),Z2176,Z2176⟩⟩,⟨⟨(R u20 Z161 20),Z3319,(R (R Z7459 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z1003 20),Z4314,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1627 u16 16),Z5248,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2287 124),Z6719,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3536,Z7612,(R u103 Z342 103)⟩,⟨Z1170,Z4487,Z1170,Z1170⟩,⟨Z1826,Z5523,Z1826,Z1826⟩,⟨(R u49 Z2491 49),Z6850,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z509,Z3758,Z509,Z509⟩,⟨Z1323,Z4774,Z1323,Z1323⟩,⟨Z1970,Z5754,Z1970,Z1970⟩,⟨(R u120 Z2660 120),Z7014,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R u124 Z2983 124) 126),(R (R Z7402 u16 16) u80 80),Z35⟩,⟨(R Z773 u80 80),Z4066,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1473 29),Z4982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2199,Z6362,Z2199,Z2199⟩⟩,⟨⟨(R u1 Z207 1),Z3355,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),Z4343,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z372,Z3613,Z7695,Z372⟩,⟨Z1193,Z4531,Z1193,Z1193⟩,⟨Z1847,Z5566,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z6903,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z542,Z3817,Z542,Z542⟩,⟨Z1349,Z4815,Z1349,Z1349⟩,⟨(R u103 Z2026 103),Z5982,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2758 u56 56) u62 62),Z7083,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3033 124),(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z900,Z4088,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5015,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2241,Z6454,Z2241,Z2241⟩⟩,⟨⟨(R u14 Z267 14),Z3422,Z7518,(R u14 Z267 14)⟩,⟨Z1113,Z4394,Z1113,Z1113⟩,⟨Z1752,Z5437,Z1752,Z1752⟩,⟨(R u45 Z2383 45),Z6797,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3647,Z7771,(R Z403 u80 80)⟩,⟨Z1215,Z4595,Z1215,Z1215⟩,⟨Z1864,Z5611,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z562,Z3861,Z562,Z562⟩,⟨Z1374,Z4842,Z1374,Z1374⟩,⟨(R u103 Z2060 103),Z6070,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u63 Z2802 63),(R (R Z7192 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u124 Z3101 124) u128 128),(R (R Z7438 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z4207,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5217,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2269,Z6562,Z2269,Z2269⟩⟩,⟨⟨Z308,Z3464,(R Z7556 u128 128),Z308⟩,⟨Z1139,Z4441,Z1139,Z1139⟩,⟨(R u103 Z1796 103),Z5468,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2452,Z6821,Z2452,Z2452⟩⟩,⟨⟨(R u14 Z471 14),Z3715,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1261 29),Z4734,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z6971,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3990,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,Z4884,Z1406,Z1406⟩,⟨(R u109 Z2115 109),Z6182,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2878 120),Z7217,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2942 u125 125),(R (R Z7303 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4025,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u124 Z1443 124),Z4961,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2182,(R (R Z6310 u16 16) u80 80),Z2182,Z2182⟩⟩,⟨⟨Z178,Z3324,(R (R Z7466 u16 16) u80 80),Z178⟩,⟨(R u20 Z1007 20),Z4325,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1631 u16 16),Z5253,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2299 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3563,Z7637,(R u103 Z346 103)⟩,⟨Z1175,Z4494,Z1175,Z1175⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u49 Z2497 49),(R Z6862 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z513,Z3763,Z513,Z513⟩,⟨Z1330,Z4779,Z1330,Z1330⟩,⟨Z1974,Z5774,Z1974,Z1974⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7026 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z2987 124),(R (R Z7406 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z4991,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2212,Z6394,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z233 65),Z3375,Z7489,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4351,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5419,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3618,Z7733,(R Z379 u16 16)⟩,⟨Z1198,Z4536,Z1198,Z1198⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z6908,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z546,Z3822,Z546,Z546⟩,⟨Z1354,Z4820,Z1354,Z1354⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u120 Z2764 120),Z7089,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3080 124),(R (R Z7425 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),Z4099,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5024,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2246,Z6478,Z2246,Z2246⟩⟩,⟨⟨Z285,Z3432,Z7524,Z285⟩,⟨Z1118,Z4403,Z1118,Z1118⟩,⟨Z1758,Z5445,Z1758,Z1758⟩,⟨(R u45 Z2395 45),Z6806,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3663,(R Z7793 u128 128),(R u1 Z408 1)⟩,⟨(R u120 Z1231 120),Z4602,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1868,Z5620,Z1868,Z1868⟩,⟨(R u113 Z2555 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,⟨Z1382,Z4850,Z1382,Z1382⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6094,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2817 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z3204 126),(R (R Z7444 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z991 20),Z4213,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1567 29),Z5226,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2274 124),Z6602,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3496,Z7572,(R Z323 u39 39)⟩,⟨Z1144,Z4447,Z1144,Z1144⟩,⟨Z1800,Z5488,Z1800,Z1800⟩,⟨(R Z2459 u16 16),Z6829,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u14 Z477 14),Z3722,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1287 93),Z4739,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,Z5688,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6982,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,⟨Z1410,Z4924,Z1410,Z1410⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨(R (R u120 Z2887 120) u128 128),Z7228,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u120 Z2892 120) u128 128),Z7266,(R u1 Z4 1)⟩,⟨Z611,Z4006,Z611,Z611⟩,⟨(R u20 Z1415 20),Z4930,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2157,Z6242,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z129 65),(R u126 (R Z3209 u125 125) 126),(R (R Z7450 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z996 20),Z4227,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1582 93),Z5236,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2279,Z6630,Z2279,Z2279⟩⟩,⟨⟨Z331,Z3519,Z7590,Z331⟩,⟨Z1152,Z4470,Z1152,Z1152⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R Z2482 u128 128),Z6839,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z495,Z3733,Z495,Z495⟩,⟨Z1309,Z4745,Z1309,Z1309⟩,⟨Z1949,Z5712,Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2970 u60 60),Z7314,(R u65 Z27 65)⟩,⟨Z741,Z4032,Z741,Z741⟩,⟨(R u124 Z1452 124),Z4970,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,(R (R Z6330 u16 16) u80 80),Z2187,Z2187⟩⟩,⟨⟨Z189,Z3333,(R (R Z7475 u16 16) u80 80),Z189⟩,⟨(R u20 Z1014 20),Z4330,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1654 u128 128),Z5263,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z357,Z3575,Z7661,Z357⟩,⟨Z1182,Z4516,Z1182,Z1182⟩,⟨Z1835,Z5542,Z1835,Z1835⟩,⟨(R u113 Z2506 113),(R Z6868 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z524,Z3794,Z524,Z524⟩,⟨Z1337,Z4803,Z1337,Z1337⟩,⟨(R u103 Z2010 103),Z5954,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2714 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2999,(R (R Z7411 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4078,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5002,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,Z6414,Z2232,Z2232⟩⟩,⟨⟨(R u14 Z256 14),Z3390,(R Z7500 u128 128),(R u14 Z256 14)⟩,⟨Z1095,Z4376,Z1095,Z1095⟩,⟨Z1733,Z5425,Z1733,Z1733⟩,⟨(R u109 Z2356 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z391,Z3635,Z7743,Z391⟩,⟨Z1203,Z4564,Z1203,Z1203⟩,⟨Z1857,Z5598,Z1857,Z1857⟩,⟨(R u49 Z2526 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z554,Z3845,Z554,Z554⟩,⟨Z1359,Z4829,Z1359,Z1359⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6026 u128 128),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u126 (R u120 Z2774 120) 126),Z7179,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3088 124),(R (R Z7431 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,Z4194,Z936,Z936⟩,⟨(R u93 Z1531 93),Z5209,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2255,Z6526,Z2255,Z2255⟩⟩,⟨⟨(R Z295 u78 78),Z3454,Z7532,(R Z295 u78 78)⟩,⟨Z1125,Z4427,Z1125,Z1125⟩,⟨Z1763,Z5455,Z1763,Z1763⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6811,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3679,Z7818,(R u65 Z441 65)⟩,⟨(R u120 Z1242 120),Z4651,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5654,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2576 49),Z6949,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z575,Z3885,Z575,Z575⟩,⟨Z1389,Z4861,Z1389,Z1389⟩,⟨(R u120 Z2072 120),Z6130,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u103 Z2832 103),Z7203,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u49 Z2907 49),(R (R Z7293 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z615,Z4012,Z615,Z615⟩,⟨(R u20 Z1421 20),Z4953,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2164,Z6270,Z2164,Z2164⟩⟩,⟨⟨(R u20 Z158 20),(R u63 (R Z3237 u61 61) 63),(R (R Z7454 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z1000 20),Z4232,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1604 u127 127),Z5241,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2283,Z6714,Z2283,Z2283⟩⟩,⟨⟨(R u103 Z336 103),Z3531,Z7606,(R u103 Z336 103)⟩,⟨Z1164,Z4478,Z1164,Z1164⟩,⟨Z1823,Z5516,Z1823,Z1823⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6847 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z3739,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,Z4771,Z1316,Z1316⟩,⟨Z1966,Z5732,Z1966,Z1966⟩,⟨(R u20 Z2644 20),Z7010,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z2976 124),(R (R Z7399 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z767,Z4063,Z767,Z767⟩,⟨(R u29 Z1468 29),Z4979,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2193,Z6350,Z2193,Z2193⟩⟩,⟨⟨(R Z193 u84 84),Z3351,(R (R Z7481 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u29 Z1050 29),Z4336,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5278,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2321 109),Z6761,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z365,Z3594,(R Z7672 u128 128),Z365⟩,⟨Z1190,Z4526,Z1190,Z1190⟩,⟨Z1839,Z5552,Z1839,Z1839⟩,⟨(R u113 Z2510 113),(R Z6882 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z536,Z3813,Z536,Z536⟩,⟨Z1345,Z4808,Z1345,Z1345⟩,⟨(R u103 Z2022 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2753,(R (R Z7080 u16 16) u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3023 u60 60),(R (R Z7416 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z896 20),Z4083,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1496 93),Z5007,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2238,Z6442,Z2238,Z2238⟩⟩,⟨⟨Z263,Z3412,(R Z7511 u128 128),Z263⟩,⟨Z1107,Z4384,Z1107,Z1107⟩,⟨Z1737,Z5433,Z1737,Z1737⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6794,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z400 u80 80),Z3642,(R Z7753 u128 128),(R Z400 u80 80)⟩,⟨Z1209,Z4571,Z1209,Z1209⟩,⟨Z1861,Z5603,Z1861,Z1861⟩,⟨(R u49 Z2531 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,⟨Z1364,Z4838,Z1364,Z1364⟩,⟨(R u103 Z2057 103),Z6054,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2778 126),(R (R Z7189 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3098 124),(R (R Z7435 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z980,Z4202,Z980,Z980⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2266 u60 60),Z6546,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3460,(R Z7551 u128 128),(R Z299 u78 78)⟩,⟨Z1134,Z4434,Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5464,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2440,Z6818,Z2440,Z2440⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨(R u109 Z1917 109),Z5663,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),Z6960,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z585,Z3974,Z585,Z585⟩,⟨Z1396,Z4870,Z1396,Z1396⟩,⟨Z2083,Z6170,Z2083,Z2083⟩,⟨(R u120 Z2872 120),Z7213,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2928 113),(R (R Z7298 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4022,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1430 20),Z4957,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2177,(R (R Z6298 u16 16) u80 80),Z2177,Z2177⟩⟩,⟨⟨Z163,Z3320,(R (R (R Z7460 u16 16) u80 80) u128 128),Z163⟩,⟨(R u20 Z1004 20),Z4318,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1628,Z5249,Z1628,Z1628⟩,⟨(R u124 Z2288 124),(R Z6730 u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z343,Z3540,(R Z7617 u128 128),Z343⟩,⟨Z1171,Z4488,Z1171,Z1171⟩,⟨Z1827,Z5525,Z1827,Z1827⟩,⟨(R u49 Z2492 49),(R Z6855 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3759,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,Z4775,Z1327,Z1327⟩,⟨Z1971,Z5756,Z1971,Z1971⟩,⟨(R u124 Z2662 124),(R Z7015 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R u124 Z2984 124) 126),(R (R Z7403 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4067,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1474 29),Z4984,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2209,Z6366,Z2209,Z2209⟩⟩,⟨⟨(R u1 Z213 1),Z3359,(R (R Z7486 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1065,Z4344,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5293,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6781 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z374 u16 16),Z3614,Z7705,(R Z374 u16 16)⟩,⟨Z1195,Z4532,Z1195,Z1195⟩,⟨Z1848,Z5567,Z1848,Z1848⟩,⟨(R u113 Z2514 113),Z6905,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z543,Z3818,Z543,Z543⟩,⟨Z1350,Z4816,Z1350,Z1350⟩,⟨(R u103 Z2027 103),Z5986,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7084,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3034 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z68 65)⟩,⟨Z908,Z4094,Z908,Z908⟩,⟨(R u29 Z1502 29),Z5016,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2242,Z6458,Z2242,Z2242⟩⟩,⟨⟨Z270,Z3424,Z7520,Z270⟩,⟨Z1114,Z4396,Z1114,Z1114⟩,⟨Z1753,Z5438,Z1753,Z1753⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6799,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z404 u80 80),Z3649,(R Z7775 u128 128),(R Z404 u80 80)⟩,⟨(R u20 Z1218 20),Z4596,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1865,Z5612,Z1865,Z1865⟩,⟨(R u113 Z2552 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,⟨Z1376,Z4843,Z1376,Z1376⟩,⟨(R u103 Z2061 103),Z6074,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z2805 63),(R (R Z7193 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3102 124),(R (R Z7440 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z4208,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1564 29),Z5222,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2270,(R Z6566 u128 128),Z2270,Z2270⟩⟩,⟨⟨Z314,Z3465,Z7567,Z314⟩,⟨Z1140,Z4442,Z1140,Z1140⟩,⟨(R u103 Z1797 103),Z5474,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2456,Z6822,Z2456,Z2456⟩⟩,⟨⟨(R u14 Z472 14),Z3716,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1278,Z4736,Z1278,Z1278⟩,⟨Z1936,Z5674,Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z6974,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3991,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,Z4889,Z1407,Z1407⟩,⟨(R u109 Z2116 109),Z6186,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2879 120),Z7219,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2946,(R (R Z7304 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4028,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1445,Z4966,Z1445,Z1445⟩,⟨Z2183,(R (R Z6314 u16 16) u80 80),Z2183,Z2183⟩⟩,⟨⟨Z180,Z3325,(R (R (R Z7467 u16 16) u80 80) u128 128),Z180⟩,⟨(R u20 Z1008 20),Z4326,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1632 u16 16),Z5258,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u45 Z2306 45),Z6750,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z347,Z3564,Z7645,Z347⟩,⟨Z1177,Z4495,Z1177,Z1177⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨(R u49 Z2498 49),Z6863,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z516,Z3764,Z516,Z516⟩,⟨Z1332,Z4799,Z1332,Z1332⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7041,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z2988 124),(R (R Z7407 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4074,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1485 93),Z4993,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,(R Z6398 u128 128),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z239 65),Z3378,Z7490,(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z4352,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6785 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z380,Z3619,Z7734,Z380⟩,⟨Z1199,Z4553,Z1199,Z1199⟩,⟨Z1853,Z5589,Z1853,Z1853⟩,⟨(R u113 Z2521 113),Z6909,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z547,Z3823,Z547,Z547⟩,⟨Z1355,Z4821,Z1355,Z1355⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨(R u126 Z2768 126),Z7095,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3081 124),(R (R Z7426 u16 16) u80 80),Z87⟩,⟨(R Z931 u84 84),Z4100,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5036,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2247,Z6482,Z2247,Z2247⟩⟩,⟨⟨Z286,Z3433,Z7525,Z286⟩,⟨Z1119,Z4404,Z1119,Z1119⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6807,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3666,(R Z7795 u128 128),(R u1 Z420 1)⟩,⟨Z1235,Z4603,Z1235,Z1235⟩,⟨Z1869,Z5632,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,⟨Z1383,Z4852,Z1383,Z1383⟩,⟨(R u103 Z2065 103),Z6102,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7198 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7445 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z992 20),Z4215,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5228,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2275,Z6606,Z2275,Z2275⟩⟩,⟨⟨(R Z325 u39 39),Z3500,(R Z7577 u128 128),(R Z325 u39 39)⟩,⟨Z1145,Z4448,Z1145,Z1145⟩,⟨(R u103 Z1808 103),Z5489,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2460 u16 16),Z6830,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u14 Z478 14),Z3724,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1292 93),Z4740,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6984,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z600,Z3998,Z600,Z600⟩,⟨Z1411,Z4925,Z1411,Z1411⟩,⟨Z2150,Z6222,Z2150,Z2150⟩,⟨(R (R u120 Z2888 120) u128 128),Z7230,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2893,Z7274,(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z4007,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z4931,Z1416,Z1416⟩,⟨Z2158,Z6246,Z2158,Z2158⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z3216 63),(R (R Z7451 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z997 20),Z4228,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1590 93),Z5237,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2280 124),Z6642,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3527,(R Z7596 u128 128),(R u103 Z333 103)⟩,⟨Z1154,Z4471,Z1154,Z1154⟩,⟨Z1820,Z5512,Z1820,Z1820⟩,⟨(R Z2483 u80 80),Z6840,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z499,Z3735,Z499,Z499⟩,⟨Z1310,Z4746,Z1310,Z1310⟩,⟨Z1950,Z5718,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7002,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2972 u60 60) u62 62),(R Z7342 u128 128),(R u65 Z28 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4055,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u124 Z1455 124),Z4972,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2188,(R (R Z6334 u16 16) u80 80),Z2188,Z2188⟩⟩,⟨⟨(R Z190 u84 84),Z3335,(R (R Z7476 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z1015 20),Z4332,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5268,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2317 109),Z6756,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z359,Z3589,(R Z7666 u128 128),Z359⟩,⟨Z1184,Z4518,Z1184,Z1184⟩,⟨Z1836,Z5544,Z1836,Z1836⟩,⟨(R u113 Z2507 113),(R Z6873 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z525,Z3795,Z525,Z525⟩,⟨Z1341,Z4804,Z1341,Z1341⟩,⟨(R u103 Z2013 103),Z5958,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2720 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3011 63),(R (R Z7412 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4079,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5003,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,Z6422,Z2235,Z2235⟩⟩,⟨⟨Z260,Z3393,Z7501,Z260⟩,⟨Z1096,Z4378,Z1096,Z1096⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u109 Z2357 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z392,Z3637,(R Z7747 u128 128),Z392⟩,⟨Z1204,Z4567,Z1204,Z1204⟩,⟨Z1858,Z5599,Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z555,Z3847,Z555,Z555⟩,⟨Z1360,Z4831,Z1360,Z1360⟩,⟨(R Z2052 u39 39),Z6034,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7180,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3092 124),(R (R Z7432 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z941 20),Z4196,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5210,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2257,Z6534,Z2257,Z2257⟩⟩,⟨⟨Z296,Z3455,Z7533,Z296⟩,⟨Z1128,Z4428,Z1128,Z1128⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3689,(R Z7822 u128 128),(R u65 Z446 65)⟩,⟨(R u120 Z1243 120),Z4652,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6953,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,⟨Z1391,Z4862,Z1391,Z1391⟩,⟨(R u120 Z2073 120),Z6142,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2867 120),Z7204,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u49 Z2908 49),(R (R Z7295 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z616 u80 80),Z4014,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u20 Z1424 20),Z4954,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2170,Z6282,Z2170,Z2170⟩⟩,⟨⟨Z159,(R u63 Z3274 63),(R (R Z7455 u16 16) u80 80),Z159⟩,⟨(R u20 Z1001 20),Z4235,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u124 Z2284 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z340,Z3533,Z7607,Z340⟩,⟨Z1167,Z4480,Z1167,Z1167⟩,⟨Z1824,Z5521,Z1824,Z1824⟩,⟨(R (R Z2487 u80 80) u128 128),Z6848,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z3741,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,Z4772,Z1321,Z1321⟩,⟨Z1967,Z5733,Z1967,Z1967⟩,⟨(R (R Z2649 u56 56) u60 60),Z7011,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z2978 126),(R (R Z7400 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4064,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z4980,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2197,Z6354,Z2197,Z2197⟩⟩,⟨⟨Z194,Z3352,(R (R (R Z7482 u16 16) u80 80) u128 128),Z194⟩,⟨(R u29 Z1051 29),Z4341,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1659,Z5279,Z1659,Z1659⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z366,Z3595,(R Z7677 u128 128),Z366⟩,⟨Z1191,Z4527,Z1191,Z1191⟩,⟨Z1840,Z5553,Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z539,Z3814,Z539,Z539⟩,⟨Z1347,Z4813,Z1347,Z1347⟩,⟨(R u103 Z2024 103),Z5974,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3028 124),(R (R Z7417 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z897 20),Z4084,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5012,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2239,(R Z6446 u128 128),Z2239,Z2239⟩⟩,⟨⟨(R u14 Z264 14),Z3415,Z7515,(R u14 Z264 14)⟩,⟨Z1108,Z4386,Z1108,Z1108⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6795,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z401 u80 80),Z3644,Z7769,(R Z401 u80 80)⟩,⟨(R u20 Z1212 20),Z4572,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1862,Z5608,Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z560,Z3855,Z560,Z560⟩,⟨Z1368,Z4839,Z1368,Z1368⟩,⟨(R u103 Z2058 103),Z6062,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z2780 126),(R (R Z7190 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u124 Z3099 124) u128 128),(R (R Z7436 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z4204,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2267 u60 60),Z6554,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z300,Z3462,Z7553,Z300⟩,⟨Z1137,Z4435,Z1137,Z1137⟩,⟨Z1789,Z5466,Z1789,Z1789⟩,⟨Z2446,Z6819,Z2446,Z2446⟩⟩,⟨⟨(R u14 Z465 14),Z3708,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1255 29),Z4675,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6963,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3976,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1400,Z4871,Z1400,Z1400⟩,⟨(R u45 Z2084 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2873 120),(R Z7214 u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2933 113),(R (R Z7300 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4023,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z4959,Z1440,Z1440⟩,⟨Z2179,(R (R Z6302 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨Z172,Z3321,(R (R Z7462 u16 16) u80 80),Z172⟩,⟨(R u20 Z1005 20),Z4320,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1629 u16 16),Z5251,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2290,(R (R Z6733 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u103 Z344 103),Z3542,(R Z7622 u128 128),(R u103 Z344 103)⟩,⟨Z1172,Z4490,Z1172,Z1172⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6856,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3761,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1328,Z4777,Z1328,Z1328⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7016,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R u124 Z2985 124) 126),(R (R Z7404 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z776,Z4070,Z776,Z776⟩,⟨(R u29 Z1477 29),Z4985,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2210,Z6374,Z2210,Z2210⟩⟩,⟨⟨(R u65 Z221 65),Z3372,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4345,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5298,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,(R (R Z6782 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z377 u16 16),Z3615,Z7712,(R Z377 u16 16)⟩,⟨Z1196,Z4534,Z1196,Z1196⟩,⟨Z1850,Z5572,Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z6906,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z544,Z3820,Z544,Z544⟩,⟨Z1352,Z4817,Z1352,Z1352⟩,⟨(R u103 Z2028 103),Z5990,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7085,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3035 124),(R (R Z7423 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z926,Z4095,Z926,Z926⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5022,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2243,Z6466,Z2243,Z2243⟩⟩,⟨⟨Z276,Z3427,(R Z7521 u128 128),Z276⟩,⟨Z1116,Z4400,Z1116,Z1116⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨(R u45 Z2386 45),Z6800,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3651,(R Z7781 u128 128),(R Z405 u80 80)⟩,⟨Z1229,Z4597,Z1229,Z1229⟩,⟨Z1866,Z5618,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,⟨Z1380,Z4844,Z1380,Z1380⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6078,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7194 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u124 Z3103 124) u128 128),(R (R Z7442 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z988,Z4211,Z988,Z988⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2271 124),Z6574,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z317,Z3467,Z7570,Z317⟩,⟨Z1142,Z4443,Z1142,Z1142⟩,⟨(R u103 Z1798 103),Z5475,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2457 u16 16),Z6823,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z475,Z3718,Z475,Z475⟩,⟨(R u93 Z1281 93),Z4737,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z6975,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3992,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,Z4922,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6194,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2882 120),Z7221,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2956,(R (R Z7305 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4029,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u124 Z1446 124),Z4967,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2184,(R (R Z6318 u16 16) u80 80),Z2184,Z2184⟩⟩,⟨⟨Z182,Z3326,(R (R Z7468 u16 16) u80 80),Z182⟩,⟨(R u20 Z1009 20),Z4327,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1637,Z5259,Z1637,Z1637⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6751,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z353,Z3566,(R Z7651 u128 128),Z353⟩,⟨Z1179,Z4496,Z1179,Z1179⟩,⟨Z1832,Z5535,Z1832,Z1832⟩,⟨(R u49 Z2499 49),Z6864,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z518,Z3767,Z518,Z518⟩,⟨Z1333,Z4800,Z1333,Z1333⟩,⟨Z1976,Z5797,Z1976,Z1976⟩,⟨(R u49 Z2687 49),(R Z7052 u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z2989 126),(R (R Z7408 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4075,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1486 93),Z4995,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z6402,Z2223,Z2223⟩⟩,⟨⟨Z244,Z3382,Z7491,Z244⟩,⟨(R u93 Z1083 93),Z4369,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z385,Z3620,(R Z7740 u128 128),Z385⟩,⟨Z1200,Z4556,Z1200,Z1200⟩,⟨Z1854,Z5591,Z1854,Z1854⟩,⟨(R u49 Z2523 49),Z6910,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z548,Z3825,Z548,Z548⟩,⟨Z1356,Z4826,Z1356,Z1356⟩,⟨Z2043,Z6014,Z2043,Z2043⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7099,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3082 124),(R (R Z7427 u16 16) u80 80),Z88⟩,⟨(R Z932 u84 84),Z4102,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1527 93),Z5037,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2249,Z6486,Z2249,Z2249⟩⟩,⟨⟨Z289,Z3434,Z7527,Z289⟩,⟨Z1120,Z4422,Z1120,Z1120⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨(R u109 Z2409 109),Z6808,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z421 1),Z3671,Z7797,(R u1 Z421 1)⟩,⟨(R u120 Z1236 120),Z4604,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1870,Z5633,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6946,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z569,Z3882,Z569,Z569⟩,⟨Z1384,Z4853,Z1384,Z1384⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6110 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2820 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7446 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z993 20),Z4216,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5229,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u124 Z2276 124),Z6614,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z328,Z3501,Z7578,Z328⟩,⟨Z1146,Z4450,Z1146,Z1146⟩,⟨(R u103 Z1809 103),Z5494,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2461 u16 16),Z6832,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z483,Z3726,Z483,Z483⟩,⟨(R u93 Z1293 93),Z4741,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,Z5708,Z1946,Z1946⟩,⟨(R u113 Z2613 113),(R Z6991 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z601,Z3999,Z601,Z601⟩,⟨Z1412,Z4926,Z1412,Z1412⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R u120 Z2889 120),Z7242,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2895 49),Z7276,(R u1 Z8 1)⟩,⟨(R Z613 u80 80),Z4008,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u20 Z1418 20),Z4932,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2159,Z6254,Z2159,Z2159⟩⟩,⟨⟨Z141,(R u63 (R Z3234 u61 61) 63),(R (R (R Z7452 u16 16) u80 80) u128 128),Z141⟩,⟨(R u20 Z998 20),Z4229,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1591 93),Z5238,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2281,(R Z6650 u128 128),Z2281,Z2281⟩⟩,⟨⟨Z334,Z3528,(R Z7604 u128 128),Z334⟩,⟨Z1155,Z4474,Z1155,Z1155⟩,⟨Z1821,Z5514,Z1821,Z1821⟩,⟨(R (R Z2484 u80 80) u128 128),Z6841,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z500,Z3737,Z500,Z500⟩,⟨Z1311,Z4769,Z1311,Z1311⟩,⟨Z1962,Z5719,Z1962,Z1962⟩,⟨Z2626,(R Z7008 u128 128),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u124 Z2973 124) 126),(R Z7382 u128 128),(R u65 Z29 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4056,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u124 Z1458 124),Z4973,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2189,(R (R Z6342 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨(R Z191 u84 84),Z3337,(R (R Z7477 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1042,Z4334,Z1042,Z1042⟩,⟨(R (R Z1656 u80 80) u128 128),Z5270,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2318 109),Z6757,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z360,Z3591,Z7667,Z360⟩,⟨Z1186,Z4519,Z1186,Z1186⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R Z6877 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨Z1342,Z4806,Z1342,Z1342⟩,⟨(R u103 Z2016 103),Z5962,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2731 u125 125),(R (R Z7074 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3017 63),(R (R Z7413 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z883,Z4080,Z883,Z883⟩,⟨(R u93 Z1493 93),Z5005,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2236,Z6426,Z2236,Z2236⟩⟩,⟨⟨(R u14 Z261 14),Z3395,Z7505,(R u14 Z261 14)⟩,⟨Z1098,Z4379,Z1098,Z1098⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z395,Z3639,Z7748,Z395⟩,⟨(R u20 Z1206 20),Z4568,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1859,Z5601,Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z556,Z3848,Z556,Z556⟩,⟨Z1362,Z4832,Z1362,Z1362⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6042 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2776 120),Z7186,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3093 124),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u1 Z99 1)⟩,⟨Z962,Z4198,Z962,Z962⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5211,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2260,Z6538,Z2260,Z2260⟩⟩,⟨⟨(R Z297 u78 78),Z3456,(R Z7538 u128 128),(R Z297 u78 78)⟩,⟨Z1132,Z4430,Z1132,Z1132⟩,⟨(R Z1786 u39 39),Z5458,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6816,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R Z7831 u128 128),(R u65 Z447 65)⟩,⟨(R u120 Z1247 120),Z4654,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5657,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),Z6956,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z580,Z3894,Z580,Z580⟩,⟨Z1394,Z4863,Z1394,Z1394⟩,⟨(R u120 Z2075 120),Z6146,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2869 120),Z7211,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u113 Z2921 113),(R (R Z7296 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z617 u80 80),Z4015,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1425,Z4955,Z1425,Z1425⟩,⟨Z2171,Z6286,Z2171,Z2171⟩⟩,⟨⟨(R u20 Z160 20),Z3317,(R (R Z7458 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u20 Z1002 20),Z4236,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1624,Z5247,Z1624,Z1624⟩,⟨(R u124 Z2285 124),Z6717,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3534,(R Z7611 u128 128),(R u103 Z341 103)⟩,⟨Z1169,Z4486,Z1169,Z1169⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z6849,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3756,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,Z4773,Z1322,Z1322⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7012,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2979 126),(R (R Z7401 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4065,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1470 29),Z4981,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩⟩,⟨⟨(R u1 Z195 1),Z3353,(R (R Z7484 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),Z4342,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z369,Z3596,Z7690,Z369⟩,⟨Z1192,Z4528,Z1192,Z1192⟩,⟨Z1844,Z5554,Z1844,Z1844⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z541,Z3816,Z541,Z541⟩,⟨Z1348,Z4814,Z1348,Z1348⟩,⟨(R u103 Z2025 103),Z5978,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2757 u56 56),Z7082,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3029 124),(R (R Z7419 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z898 20),Z4087,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1500,Z5014,Z1500,Z1500⟩,⟨Z2240,Z6450,Z2240,Z2240⟩⟩,⟨⟨(R u14 Z265 14),Z3417,Z7516,(R u14 Z265 14)⟩,⟨Z1111,Z4388,Z1111,Z1111⟩,⟨Z1750,Z5436,Z1750,Z1750⟩,⟨Z2382,Z6796,Z2382,Z2382⟩⟩,⟨⟨Z402,Z3645,Z7770,Z402⟩,⟨(R u20 Z1213 20),Z4594,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1863,Z5610,Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z561,Z3857,Z561,Z561⟩,⟨Z1370,Z4840,Z1370,Z1370⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6066,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2787,(R (R Z7191 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u124 Z3100 124) u128 128),(R (R Z7437 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z4206,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2268 u60 60),Z6558,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z302,Z3463,Z7555,Z302⟩,⟨Z1138,Z4436,Z1138,Z1138⟩,⟨(R Z1791 u39 39),Z5467,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2449,Z6820,Z2449,Z2449⟩⟩,⟨⟨(R u14 Z466 14),Z3710,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1260 29),Z4676,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1925,Z5667,Z1925,Z1925⟩,⟨(R u49 Z2589 49),(R Z6970 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3984,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,Z4883,Z1403,Z1403⟩,⟨(R u109 Z2110 109),Z6178,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2876 120),Z7215,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2934 113),(R (R Z7301 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4024,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1442,Z4960,Z1442,Z1442⟩,⟨Z2180,(R (R Z6306 u16 16) u80 80),Z2180,Z2180⟩⟩,⟨⟨Z176,Z3323,(R (R Z7463 u16 16) u80 80),Z176⟩,⟨(R u20 Z1006 20),Z4322,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1630 u16 16),Z5252,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2297 45),Z6736,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3559,Z7636,(R u103 Z345 103)⟩,⟨Z1173,Z4492,Z1173,Z1173⟩,⟨Z1829,Z5527,Z1829,Z1829⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨Z1329,Z4778,Z1329,Z1329⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,⟨(R u124 Z2668 124),(R Z7021 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z2986 124),(R (R Z7405 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4071,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4986,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2211,Z6378,Z2211,Z2211⟩⟩,⟨⟨(R u65 Z232 65),Z3373,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4350,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5418,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3617,(R Z7717 u128 128),(R Z378 u16 16)⟩,⟨Z1197,Z4535,Z1197,Z1197⟩,⟨Z1851,Z5587,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z6907,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z545,Z3821,Z545,Z545⟩,⟨Z1353,Z4819,Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z5998,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2763 120),Z7086,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3051 u127 127),(R (R Z7424 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z927,Z4096,Z927,Z927⟩,⟨(R u29 Z1505 29),Z5023,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2244,Z6470,Z2244,Z2244⟩⟩,⟨⟨Z277,Z3430,Z7522,Z277⟩,⟨Z1117,Z4402,Z1117,Z1117⟩,⟨Z1756,Z5444,Z1756,Z1756⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6805 u128 128),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z406,Z3656,(R Z7790 u128 128),Z406⟩,⟨Z1230,Z4600,Z1230,Z1230⟩,⟨Z1867,Z5619,Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1381,Z4849,Z1381,Z1381⟩,⟨(R u103 Z2063 103),Z6090,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7195 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u124 Z3104 124) u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z117 65)⟩,⟨(R u20 Z990 20),Z4212,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5225,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2272,Z6578,Z2272,Z2272⟩⟩,⟨⟨(R Z322 u39 39),Z3495,Z7571,(R Z322 u39 39)⟩,⟨Z1143,Z4444,Z1143,Z1143⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R Z2458 u16 16),(R Z6828 u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u14 Z476 14),Z3719,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1286 93),Z4738,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,Z5687,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z593,Z3994,Z593,Z593⟩,⟨Z1409,Z4923,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2885 120),(R Z7226 u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2966,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4030,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u124 Z1449 124),Z4968,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2185,(R (R Z6322 u16 16) u80 80),Z2185,Z2185⟩⟩,⟨⟨Z185,Z3327,(R (R Z7472 u16 16) u80 80),Z185⟩,⟨(R u20 Z1010 20),Z4328,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1643,Z5261,Z1643,Z1643⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z354,Z3572,(R Z7659 u128 128),Z354⟩,⟨Z1180,Z4514,Z1180,Z1180⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z6865,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z519,Z3773,Z519,Z519⟩,⟨Z1335,Z4801,Z1335,Z1335⟩,⟨(R u103 Z2004 103),Z5802,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2693 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2990 126),(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4076,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z4996,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z6406,Z2224,Z2224⟩⟩,⟨⟨Z247,Z3384,Z7494,Z247⟩,⟨(R u93 Z1088 93),Z4370,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6787 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z386,Z3632,Z7741,Z386⟩,⟨Z1201,Z4562,Z1201,Z1201⟩,⟨Z1855,Z5592,Z1855,Z1855⟩,⟨(R u49 Z2524 49),Z6911,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z550,Z3830,Z550,Z550⟩,⟨Z1357,Z4827,Z1357,Z1357⟩,⟨Z2045,Z6018,Z2045,Z2045⟩,⟨(R u120 Z2772 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3086 124),(R (R Z7428 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z4103,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1528 93),Z5042,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2251,(R Z6490 u128 128),Z2251,Z2251⟩⟩,⟨⟨Z292,Z3451,Z7529,Z292⟩,⟨Z1121,Z4424,Z1121,Z1121⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6809,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R Z7802 u128 128),(R u65 Z434 65)⟩,⟨(R u120 Z1237 120),Z4649,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6947,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z3883,Z573,Z573⟩,⟨Z1385,Z4854,Z1385,Z1385⟩,⟨(R u120 Z2068 120),Z6114,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7447 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z994 20),Z4220,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1580 93),Z5230,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2277,Z6622,Z2277,Z2277⟩⟩,⟨⟨Z329,Z3506,Z7582,Z329⟩,⟨Z1147,Z4451,Z1147,Z1147⟩,⟨Z1815,Z5509,Z1815,Z1815⟩,⟨Z2466,Z6833,Z2466,Z2466⟩⟩,⟨⟨Z488,Z3729,Z488,Z488⟩,⟨Z1304,Z4742,Z1304,Z1304⟩,⟨Z1947,Z5710,Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6992,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,Z4002,Z605,Z605⟩,⟨Z1413,Z4927,Z1413,Z1413⟩,⟨Z2152,(R (R Z6234 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R u120 Z2890 120) u128 128),Z7248,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37854 ok37854)
