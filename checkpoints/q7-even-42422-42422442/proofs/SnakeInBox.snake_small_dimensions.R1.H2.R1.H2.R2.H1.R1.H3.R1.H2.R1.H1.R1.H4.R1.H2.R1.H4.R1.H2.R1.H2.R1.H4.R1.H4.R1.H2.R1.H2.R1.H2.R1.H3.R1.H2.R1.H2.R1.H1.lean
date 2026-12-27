import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s41186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507057856689) (lf 7231952420594004721684) (lf 57349)) (node (lf 1261038683667218440) (lf 6641512492847125954576) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288703129) (lf 131953073193006) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443416725) (lf 17181139072) (lf 16443416725) (lf 16443416725))) (node (node (lf 9740205143287027277828) (lf 2056435) (lf 127554355527716) (lf 9740205143287027277828)) (node (lf 15503581351) (lf 131951059927056) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664705601592) (lf 131954818023496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1810525) (lf 1130517868027969592) (lf 1810525) (lf 1810525))) (node (node (lf 9961376916589078724614) (lf 3178789) (lf 6494001601647080685604) (lf 9961376916589078724614)) (node (lf 8707709976289488437388) (lf 8855220867485170778140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 747682759690207244) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 76974940848136) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3457357) (lf 7674737355146901635140) (lf 46731190542357)) (node (lf 7717969971) (lf 116558836432926) (lf 7717969971) (lf 7717969971)) (node (lf 16040845455) (lf 891797948303196180) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873101) (lf 7674512144379207122956) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 4630585349) (lf 111830139851395719213236274) (lf 91269531746326) (lf 4630585349)) (node (lf 221195) (lf 7084261372214724771856) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 14430036119) (lf 1098968479434702884) (lf 14430036119) (lf 14430036119))) (node (node (lf 1138699) (lf 3318163) (lf 108863462883376) (lf 1138699)) (node (lf 15637733513) (lf 94568200896536) (lf 15637733513) (lf 15637733513)) (node (lf 11953940565910847266820) (lf 1753174) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510338079) (lf 1071964473856475204) (lf 6510338079) (lf 6510338079))) (node (node (lf 10671480967) (lf 3522861) (lf 8707691955289546227748) (lf 10671480967)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1130533258238197772) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8559964864919107715080) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136316053) (lf 3440987) (lf 9076734941847163109446) (lf 117110136316053)) (node (lf 99517816152213) (lf 8855247897879028072492) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 1130494776001740822) (lf 62127843385361) (lf 62127843385361)) (node (lf 1648379043718709350) (lf 7674638245168773726220) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 13221798021) (lf 1103514964915290292) (lf 8560027923010472411158) (lf 13221798021)) (node (lf 1302559) (lf 7379481334988652527632) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8855337975369133785142) (lf 1548349) (lf 1548349)) (node (lf 15101239449) (lf 1071947981182058534) (lf 15101239449) (lf 15101239449))) (node (node (lf 24740957888517) (lf 3195149) (lf 114362363281476) (lf 24740957888517)) (node (lf 1044936280432214152) (lf 105563317338136) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47833655336967) (lf 738675560167014408) (lf 47833655336967) (lf 47833655336967)) (node (lf 17248821471) (lf 1130537660177088582) (lf 17248821471) (lf 17248821471))) (node (node (lf 10035389090457605750796) (lf 3277113) (lf 7674674293757002055728) (lf 10035389090457605750796)) (node (lf 62125695688721) (lf 117658213859356) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724082829) (lf 792718756098211854) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 8707610875103090622472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447000599) (lf 3260777) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 7822338316140471222316) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556881) (lf 1130538756467507222) (lf 123709085556881) (lf 123709085556881)) (node (lf 70926084202605) (lf 135249460641806) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 10134610055) (lf 2023657) (lf 8560181045397803286550) (lf 10134610055)) (node (lf 15369347237) (lf 105562780467216) (lf 15369347237) (lf 15369347237)) (node (lf 4362592303) (lf 109964048269376) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 1044931880975925296) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112710479093893) (lf 3408153) (lf 130855843250256) (lf 112710479093893)) (node (lf 59926403915789) (lf 7084261378811794538524) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 1071941932593037320) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 936845489248256140) (lf 3178821) (lf 7305793459875714990136) (lf 936845489248256140)) (node (lf 132504104607919) (lf 7084369466302363254814) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 1130537656418992142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532423) (lf 3195253) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 7379517380278345973806) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135158341) (lf 16845946950) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 82473304375316) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1161938600137375748) (lf 141303419314385) (lf 7674728321559367811092) (lf 1161938600137375748)) (node (lf 10268893333) (lf 6346382602065745772560) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 7527091336166825705524) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 1130500274499485732) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13490004103) (lf 211114890494016) (lf 135250937036836) (lf 13490004103)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 117661435084876) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 1130534360702631992) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387275) (lf 3309861) (lf 8560036937906308562980) (lf 96216999387275)) (node (lf 61026184060967) (lf 7084360458003596869660) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012101) (lf 828747552983023628) (lf 15638012101) (lf 15638012101)) (node (lf 15906676901) (lf 8707502788712033533960) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 3244369) (lf 9076689904751377694788) (lf 46732801187861)) (node (lf 12282388627) (lf 131951999451166) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 1044920335634071572) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823917) (lf 107761535320076) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 2483200005) (lf 16309182643) (lf 108861718052886) (lf 2483200005)) (node (lf 1269899) (lf 86871082516496) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 8265096207105371308084) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 792724804284579878) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11476770955) (lf 3482023) (lf 130853695766576) (lf 11476770955)) (node (lf 12416491657) (lf 7084360455804573614104) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 96767426125872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 1107993270875504708) (lf 1827031) (lf 1827031))) (node (node (lf 1187857) (lf 3178801) (lf 9076680879959936892964) (lf 1187857)) (node (lf 7010555477762724118670) (lf 8855337961075482624028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283269) (lf 3440993) (lf 8707908152260916215888) (lf 117110136283269)) (node (lf 134702591025317) (lf 100067101294636) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 882790749182656534) (lf 14027432137) (lf 14027432137)) (node (lf 1648379043718676526) (lf 82472901722126) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 2617319431) (lf 16577880279) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 855771350710796430) (lf 95667175669776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 1843401) (lf 1107976778201088038) (lf 1843401) (lf 1843401))) (node (node (lf 86321394720907) (lf 3244303) (lf 134153572876356) (lf 86321394720907)) (node (lf 11611234443) (lf 112160387203096) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 792718755695558664) (lf 14430052551) (lf 14430052551)) (node (lf 1153045214564942032) (lf 1153059506604736582) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 97316511015053) (lf 3473723) (lf 7674737344151785357360) (lf 97316511015053)) (node (lf 62126769446929) (lf 6420241643651337650206) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 882790748645785614) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551800392) (lf 8560081958509419560968) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 84023517546404981246148614) (lf 3195245) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 11141341222) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 6789140487533087719438) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355901063) (lf 2105589) (lf 9002947939163911618582) (lf 13355901063)) (node (lf 99517413499013) (lf 109960827043856) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 112163071557696) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 1071953478740197424) (lf 2056413) (lf 2056413))) (node (node (lf 7526974222789667537028) (lf 3375389) (lf 129757942218856) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 6420241642551826022428) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 1107970729612066824) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3293509) (lf 9076680890955053170744) (lf 1543675923)) (node (lf 16174686381) (lf 100066161770526) (lf 16174686381) (lf 16174686381)) (node (lf 16040730827) (lf 1130485979774369812) (lf 16040730827) (lf 16040730827)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 3228023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937314840) (lf 100067235512366) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12544200348022960848916) (lf 16846028880) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107241) (lf 101165002326036) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1138823) (lf 9445818464107210014928) (lf 7674737328758622568468) (lf 1138823)) (node (lf 10268876937) (lf 7526974222785304559632) (lf 10268876937) (lf 10268876937)) (node (lf 1515673) (lf 100067638165556) (lf 1515673) (lf 1515673)) (node (lf 12617996332616565440534) (lf 891802896575283236) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 10268778629) (lf 141303352131776) (lf 107763280150566) (lf 10268778629)) (node (lf 12416508069) (lf 6641539518842936737816) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151800) (lf 131955086458956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 1153022670079524920) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731956871) (lf 3227943) (lf 8560081973902582349860) (lf 9731956871)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 891797947766325260) (lf 14027399305) (lf 14027399305)) (node (lf 9003074085041038983332) (lf 7674512142180183867400) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190675) (lf 3391829) (lf 9002947964452679057476) (lf 99516071190675)) (node (lf 31339638579237) (lf 7527055302971760164908) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1130534358286712852) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 140746884644876) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 10000343173) (lf 1675403390463279156) (lf 134150485868566) (lf 10000343173)) (node (lf 10478164998020038606860) (lf 7379472327789397770256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 131953475846196) (lf 2056383) (lf 2056383)) (node (lf 1761493) (lf 1130511269750145062) (lf 1761493) (lf 1761493))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 108863999754296) (lf 7453250302387237781643)) (node (lf 15637881009) (lf 8855247886883911794712) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 698136016694919176) (lf 117111747289221) (lf 117111747289221)) (node (lf 70925010313297) (lf 936857584546742342) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 26939175854089) (lf 3424565) (lf 9076689887159191650340) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 7896125283639350624284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 666610818430959630) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 127552476479496) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 3539297) (lf 9003074071839315427408) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 7822284272944942678060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 936833944711200790) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 91268994875406) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4764852231) (lf 16577650871) (lf 7305739397988488773654) (lf 4764852231)) (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 117659958689846) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 828759098861748272) (lf 778333) (lf 778333))) (node (node (lf 112710479093899) (lf 3522833) (lf 127556637229126) (lf 112710479093899)) (node (lf 15771984011) (lf 116558433779736) (lf 15771984011) (lf 15771984011)) (node (lf 14430036103) (lf 1130511267736879112) (lf 14430036103) (lf 14430036103)) (node (lf 876647) (lf 1071971070926241872) (lf 876647) (lf 876647))) (node (node (lf 114910844559503) (lf 3350935) (lf 8781587024572645507120) (lf 114910844559503)) (node (lf 11879702701) (lf 8855211861385427648542) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 936833944174329870) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 8560117987306438590472) (lf 1908967) (lf 1908967))) (node (node (lf 100615985504407) (lf 3244399) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 12348489755) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 8781388847497343172622) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13745036271623) (lf 2007225) (lf 9076843001849941131286) (lf 13745036271623)) (node (lf 1368103) (lf 8855355968876922372112) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 117660629778496) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 1107982275759226928) (lf 2056415) (lf 2056415))) (node (node (lf 7527046286980976582788) (lf 3490077) (lf 140753058660456) (lf 7527046286980976582788)) (node (lf 130304007577741) (lf 7527046286976412385308) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 698136016963354636) (lf 13490512069) (lf 13490512069)) (node (lf 7852630117) (lf 1099009161364930670) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 3227975) (lf 8560226100085774745656) (lf 14161207443)) (node (lf 12953460881) (lf 105563719991326) (lf 12953460881) (lf 12953460881)) (node (lf 14027382927) (lf 1130493676355878932) (lf 14027382927) (lf 14027382927)) (node (lf 59930564993069) (lf 9445669789237164769288) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 7527172397661583638574) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 16846258284) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363561) (lf 127553281785876) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 8707800032884510294036) (lf 1089541)) (node (lf 1269787) (lf 85771570872336) (lf 1269787) (lf 1269787)) (node (lf 1007677) (lf 105565196386356) (lf 1007677) (lf 1007677)) (node (lf 14430134423) (lf 1062939682415673380) (lf 14430134423) (lf 14430134423))) (node (node (lf 110511187435657) (lf 3219847) (lf 130853024677926) (lf 110511187435657)) (node (lf 11879637129) (lf 7527046284777389129752) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1130517868833275972) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938911371) (lf 3375405) (lf 9445525689442251440164) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 1044920335097200652) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 6124994647185017716744) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 3359063) (lf 9003056050843736145988) (lf 86321931657349)) (node (lf 64325255864341) (lf 7084360466799689891884) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 10403102742) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994217999302828) (lf 7231862344203410636812) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 11074117765) (lf 1675403389523623988) (lf 6493992586751244533782) (lf 11074117765)) (node (lf 990878240020267148) (lf 94567664025616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 7527136373262611120182) (lf 1400987) (lf 1400987)) (node (lf 1761481) (lf 1130517866820010022) (lf 1761481) (lf 1761481))) (node (node (lf 42333143932939) (lf 3326217) (lf 130854232637496) (lf 42333143932939)) (node (lf 1044936280432230564) (lf 100065759117336) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026932878649892996) (lf 698140414741495816) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12987084341976450695248) (lf 1130533262130511942) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 44531361882121) (lf 3424567) (lf 7674638259462424887334) (lf 44531361882121)) (node (lf 26941189365777) (lf 8855392004271011168284) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 16845488142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 135249057988616) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140563) (lf 3309923) (lf 9445804950002544263272) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948497) (lf 1130533258909286422) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 114358739402766) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9597689991) (lf 16577896633) (lf 7674728322658879438870) (lf 9597689991)) (node (lf 1315106069726666756) (lf 100065222246416) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12685058205) (lf 1490998) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 891809493645049904) (lf 778315) (lf 778315))) (node (node (lf 95118293082253) (lf 3162391) (lf 135253218738246) (lf 95118293082253)) (node (lf 26941055082509) (lf 131951596797976) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1130517864806744072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 1107999867945271376) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559497) (lf 3473729) (lf 9445777897618454413360) (lf 114910844559497)) (node (lf 12953460911) (lf 95668115193886) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629901) (lf 1130533258372415502) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 8560172030501967134728) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7822230230848925761582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 7674638246268285353998) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 79791760533807327459983364) (lf 1908921) (lf 101166076067876) (lf 79791760533807327459983364)) (node (lf 1324114369164140550) (lf 116557896908816) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1130511270958104632) (lf 1728667) (lf 1728667))) (node (node (lf 25840603766799) (lf 3440927) (lf 135255903092846) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 10403020812) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1153052356893474926) (lf 7852564517) (lf 7852564517))) (node (node (lf 46730922074131) (lf 3457353) (lf 9445669815625443835960) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 7896125284738862252062) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13624729743) (lf 1130500273425743892) (lf 13624729743) (lf 13624729743)) (node (lf 13429734148749317144620) (lf 9445795890026731372552) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 31337759301641) (lf 3383707) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 112161863598126) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 16509747227) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363505) (lf 6125057704176870785044) (lf 141303419363505) (lf 141303419363505)))))) (node (node (node (node (node (lf 90117) (lf 141303419347153) (lf 7305739396888977145876) (lf 90117)) (node (lf 1261038683667202056) (lf 83572547584016) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526453) (lf 131953073193006) (lf 12953526453) (lf 12953526453)) (node (lf 134705007206597) (lf 17181925504) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 9731907719) (lf 2056427) (lf 129753378816036) (lf 9731907719)) (node (lf 12282290311) (lf 131951059927056) (lf 12282290311) (lf 12282290311)) (node (lf 11806492703664705601584) (lf 1638472) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749))) (node (node (lf 9961448974183116652550) (lf 3195173) (lf 6789149506826970382372) (lf 9961448974183116652550)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 1130494775330652172) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 7674476113383164837896) (lf 15638241445) (lf 15638241445))) (node (node (lf 46730922074117) (lf 3490125) (lf 8560181070686570725444) (lf 46730922074117)) (node (lf 12282405043) (lf 8855401012569777553438) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 1130512368053829652) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057873069) (lf 6051207673089068548108) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1409392645) (lf 16577896691) (lf 96767089967126) (lf 1409392645)) (node (lf 1286299) (lf 7379409277394614468624) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7822338320538517733428) (lf 1548467) (lf 1548467)) (node (lf 16577650839) (lf 1130537657895387172) (lf 16577650839) (lf 16577650839))) (node (node (lf 1006739467) (lf 3326211) (lf 114361021104176) (lf 1006739467)) (node (lf 12416589989) (lf 7084333434206809341976) (lf 12416589989) (lf 12416589989)) (node (lf 11953940565911115702276) (lf 1835104) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6376054815) (lf 1130534361507938372) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222791) (lf 3359023) (lf 8781478931584518651940) (lf 11745222791)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 1071941932861472780) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 3318163) (lf 9445669823322025230406) (lf 99516339626117)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 792718756635082774) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 9445561705045130936332) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1105927) (lf 2023543) (lf 8707601875600417259542) (lf 1105927)) (node (lf 10551960965571011592206) (lf 7527055287578597376016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 1745097) (lf 1130534359494672422) (lf 1745097) (lf 1745097))) (node (node (lf 42334217805837) (lf 3244301) (lf 127556503011396) (lf 42334217805837)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 1468229558448218118) (lf 1130493675550572552) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15101305041) (lf 1107994370387132486) (lf 15101305041) (lf 15101305041))) (node (node (lf 10035389090457605750792) (lf 3359035) (lf 7305793455477668479024) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 131951865233436) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 1130500273023090702) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800420) (lf 7231916385199915925512) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 30238650327059) (lf 3309929) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 8855355984270085161004) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579089) (lf 1153059503383511062) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 140747018862606) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11208351879) (lf 16577798329) (lf 8560226081394077073430) (lf 11208351879)) (node (lf 12148056197) (lf 105562780467216) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 109964048269376) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1130531061630828592) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835717) (lf 3424537) (lf 134154378182736) (lf 112711552835717)) (node (lf 90671650296583557193433100) (lf 7526983236581629083676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 1130534357481406472) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891))) (node (node (lf 936845489248256136) (lf 3195205) (lf 7674728341350577111096) (lf 936845489248256136)) (node (lf 132503030849681) (lf 7527091324072197799966) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854107422429315212) (lf 1107970730014720014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782210711) (lf 3277173) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 7527091332868290822190) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327672045637) (lf 13959299099) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926083956785) (lf 7305586274501646270484) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 1106053) (lf 141303419314353) (lf 8560172037099036901396) (lf 1106053)) (node (lf 101715094462601) (lf 6420169578360718196752) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 7896026217641687826484) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 828752501791981604) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432581) (lf 17248952545) (lf 140748495257636) (lf 84122371432581)) (node (lf 127005875364007) (lf 8264843990133075312664) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197695665) (lf 117661435084876) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 1098979474550980664) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731956875) (lf 3326245) (lf 6789194542823244169252) (lf 9731956875)) (node (lf 61026184060943) (lf 7379508363183486566428) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 1130504670935449612) (lf 13490495625) (lf 13490495625)) (node (lf 16443547845) (lf 5534689829625983565832) (lf 16443547845) (lf 16443547845))) (node (node (lf 83417800140907063963435012) (lf 3293521) (lf 9445624786226239815748) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 1294366) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 1130531059751780372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057627309) (lf 114358605185036) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4630683653) (lf 9224480056519836713138) (lf 114359276273686) (lf 4630683653)) (node (lf 1286173) (lf 6420241635954756255760) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130500274633703462) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624254603) (lf 3514795) (lf 135251742343216) (lf 13624254603)) (node (lf 15637880997) (lf 7379508360984463310872) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 107762542403652) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111))) (node (node (lf 9346855575561) (lf 3211569) (lf 8560181053094384680996) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 109961632350236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 1107970729880502284) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 8781695128555888640080) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 1130511268676403222) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493627318318) (lf 6051207674188580175886) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 4764803079) (lf 16577880247) (lf 7305658333195195957270) (lf 4764803079)) (node (lf 999886538786652302) (lf 7379508356586416799760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 1843353) (lf 1130538757541249062) (lf 1843353) (lf 1843353))) (node (node (lf 95117487743115) (lf 3408145) (lf 135253084520516) (lf 95117487743115)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 828747552714588168) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 1044949473161969744) (lf 843877) (lf 843877))) (node (node (lf 114908697059469) (lf 3506491) (lf 8560181059691454447664) (lf 114908697059469)) (node (lf 11216124826914795126800) (lf 7084324430306089467934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 1130511268139532302) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621357445551784008) (lf 7231952413996934955016) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 87421443301523) (lf 3244397) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 16845684774) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 7231862345302922264590) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13356032135) (lf 17248985273) (lf 9076734915458884042774) (lf 13356032135)) (node (lf 125906229502117) (lf 109960827043856) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1130534360165761072) (lf 1810587) (lf 1810587))) (node (node (lf 7527046280383705464964) (lf 3391773) (lf 130857453863016) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101424440460528091144) (lf 1130538755527983112) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 9445615772429915291704) (lf 82814444134824463330082835)) (node (lf 106114751766673) (lf 7822284265248361283614) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027415695) (lf 10403086356) (lf 14027415695) (lf 14027415695)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 3252619) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 12544308438262509879316) (lf 15570526312) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363565) (lf 107762072190996) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 8560181044298291658772) (lf 1204359)) (node (lf 12416393365) (lf 7822122127965194256400) (lf 12416393365) (lf 12416393365)) (node (lf 516157) (lf 7527136372163099492404) (lf 516157) (lf 516157)) (node (lf 12618104422856248672278) (lf 1130512369127571492) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 110511187370117) (lf 3162371) (lf 108862791794726) (lf 110511187370117)) (node (lf 11208532105) (lf 86871619387416) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151792) (lf 1671244) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938927759) (lf 3260711) (lf 8707655926492527198244) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 98966515908636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 1130512367516958732) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3424597) (lf 9076734940747651481668) (lf 99516339626131)) (node (lf 33538930286629) (lf 8855220876281263800364) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418185) (lf 1098963531162615828) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 6125057699778824273932) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11074084997) (lf 1675403390463148084) (lf 135249997512726) (lf 11074084997)) (node (lf 103914386137229) (lf 7527046280379342618640) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 131953475846196) (lf 1466539) (lf 1466539)) (node (lf 15101255881) (lf 891803996086911014) (lf 15101255881) (lf 15101255881))) (node (node (lf 1155085) (lf 3227913) (lf 114361557975096) (lf 1155085)) (node (lf 15637815433) (lf 98966247473176) (lf 15637815433) (lf 15637815433)) (node (lf 125907840311429) (lf 1130481580922486792) (lf 125907840311429) (lf 125907840311429)) (node (lf 12987084341976450695248) (lf 1130517868967493702) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 44531361898505) (lf 3522869) (lf 8707908128071660404772) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 698140415144149006) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 8781713156148537688168) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 8855301941074556616748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027399313) (lf 1130517865746268182) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058031) (lf 96766553096206) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2617434119) (lf 1112522164304265398) (lf 7674674279463350894614) (lf 2617434119)) (node (lf 1351717) (lf 7379517363785671557136) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 1130504673351368752) (lf 761939) (lf 761939))) (node (node (lf 86321394720901) (lf 3358995) (lf 129755660517446) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 117657945423896) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575462789254) (lf 891797947497889800) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 942183) (lf 1130534362313244752) (lf 942183) (lf 942183))) (node (node (lf 97316510998665) (lf 3375425) (lf 9445669811227397324848) (lf 97316510998665)) (node (lf 106114751783085) (lf 94568603549726) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 1130517865209397262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 8707691939896383438856) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 1409068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309199059) (lf 12349300792) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 9002749776382260445198) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 40133315338247) (lf 2105577) (lf 9445777883324803252246) (lf 40133315338247)) (node (lf 1324087980348203014) (lf 112159850332176) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819292319) (lf 131954281152576) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1130538758212337712) (lf 1826971) (lf 1826971))) (node (node (lf 1171471) (lf 3522845) (lf 130857722298476) (lf 1171471)) (node (lf 130304812884133) (lf 7895981168451274506268) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 698139315498287116) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1130537662861443182) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 8707800052675719594040) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 105563719991326) (lf 16174817457) (lf 16174817457)) (node (lf 14966988943) (lf 747682760227078164) (lf 14966988943) (lf 14966988943)) (node (lf 62129722466349) (lf 8707908112678497615880) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 8855337970971087274030) (lf 12953526455) (lf 12953526455)) (node (lf 14295916693) (lf 15973179502) (lf 14295916693) (lf 14295916693)) (node (lf 132507192074449) (lf 129752305074196) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 872488965) (lf 9445818463007429755056) (lf 9002947938064399990804) (lf 872488965)) (node (lf 237595) (lf 6346391609265000529936) (lf 237595) (lf 237595)) (node (lf 516139) (lf 7527172400960118521908) (lf 516139) (lf 516139)) (node (lf 14967038151) (lf 1130533259848810532) (lf 14967038151) (lf 14967038151))) (node (node (lf 13490069641) (lf 3227907) (lf 135251071254566) (lf 13490069641)) (node (lf 15637815463) (lf 7822194189957278826520) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 1736788) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008927826794610844) (lf 1044942876092203076) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 10671480971) (lf 3391789) (lf 7231952429390097743908) (lf 10671480971)) (node (lf 91277957943850287122137102) (lf 7527136358968959959068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167996939) (lf 1044912087619141644) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 7231799291609604079624) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 3424599) (lf 8560226107782356140102) (lf 99516339658901)) (node (lf 64324987297813) (lf 7379508371979579588652) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 16845553686) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221601413) (lf 16443662517) (lf 6789140491931134230550) (lf 13221601413)) (node (lf 990895282651873428) (lf 94567664025616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 7822284278442500816950) (lf 2056363) (lf 2056363)) (node (lf 14430052505) (lf 1044926383417786406) (lf 14430052505) (lf 14430052505))) (node (node (lf 24740957921293) (lf 3358987) (lf 135252279214136) (lf 24740957921293)) (node (lf 1044931881714614408) (lf 7822284261949826400280) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026937276696404100) (lf 1130485978969063432) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1585337444088922192) (lf 1071965573368102982) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 44533509398541) (lf 3506487) (lf 8707800042780114944038) (lf 44533509398541)) (node (lf 62125695688749) (lf 116558702215196) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 738675560569667598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 140746616209416) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238247673875) (lf 3178857) (lf 9445804952201567518828) (lf 30238247673875)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 1071941933532561430) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796782) (lf 127552879132686) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 10134560903) (lf 17249001705) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 1315106070263537668) (lf 7379562399781945344016) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12684992669) (lf 7527172407557188288576) (lf 12684992669) (lf 12684992669)) (node (lf 1007711) (lf 1130512369932877872) (lf 1007711) (lf 1007711))) (node (node (lf 112710479126669) (lf 3277079) (lf 140750776959046) (lf 112710479126669)) (node (lf 59926672416805) (lf 1245208) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349))) (node (node (lf 792713258540826760) (lf 3506497) (lf 8781713125362212110384) (lf 792713258540826760)) (node (lf 11879702673) (lf 95668115193886) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 1071941932995690510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974505) (lf 8707745983091911983112) (lf 1974505) (lf 1974505))) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 8855247898978539700270) (lf 1515577) (lf 1515577)) (node (lf 16309182611) (lf 13154345028) (lf 16309182611) (lf 16309182611)) (node (lf 62129722499121) (lf 8707800029585975410702) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 9740205138888510980100) (lf 1153056760913526968) (lf 107763145932836) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 8855401004873196158992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 70922862534705) (lf 112163608428616) (lf 70922862534705) (lf 70922862534705)) (node (lf 2056395) (lf 891813891691561016) (lf 2056395) (lf 2056395))) (node (node (lf 25840603750411) (lf 3473695) (lf 140753461313646) (lf 25840603750411)) (node (lf 8707655931444491223180) (lf 7084333436405832597532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 16845471756) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1153059509289091182) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 3162443) (lf 8707908139066776682552) (lf 29139004465171)) (node (lf 3691421747) (lf 112160789856286) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 1130504671472320532) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 9445804897225986129928) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 31337759285257) (lf 3277185) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515703) (lf 112161863598126) (lf 1515703) (lf 1515703)) (node (lf 14832803989) (lf 16510050422) (lf 14832803989) (lf 14832803989)) (node (lf 132507191877809) (lf 6493992585651732906004) (lf 132507191877809) (lf 132507191877809)))))) (node (node (node (node (node (lf 155653) (lf 141303419347121) (lf 7674674278363839266836) (lf 155653)) (node (lf 84122774184073) (lf 83572547584016) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1425454) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110510650499207) (lf 2105473) (lf 130852890460196) (lf 110510650499207)) (node (lf 15503646887) (lf 1179664) (lf 15503646887) (lf 15503646887)) (node (lf 11806492703664705568816) (lf 116561923440716) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741))) (node (node (lf 9961448981879765196806) (lf 3227941) (lf 7231871364596804927524) (lf 9961448981879765196806)) (node (lf 26941189349415) (lf 95667980976156) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 792718755963994124) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 3539277) (lf 8707755023276515573828) (lf 46732801155093)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 936833944576983060) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307900154029) (lf 90169349013516) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 2483134469) (lf 16443662547) (lf 101165136543766) (lf 2483134469)) (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 1107975678689460260) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 127555160834096) (lf 80396297311661228071944203)) (node (lf 11879620745) (lf 95667712540696) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 1966192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1098986071620747332) (lf 1843423) (lf 1843423))) (node (node (lf 11745353871) (lf 3457327) (lf 7305793448880598712356) (lf 11745353871)) (node (lf 105015105872015) (lf 7527172387765978988572) (lf 105015105872015) (lf 105015105872015)) (node (lf 1925323) (lf 1130534357749841932) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 3375457) (lf 8707908146763358076998) (lf 117108525670533)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226405969936) (lf 1130500273559961622) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503521126143666995246) (lf 8707800028486463782924) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1006706695) (lf 1684411689229664310) (lf 8781388851895389683734) (lf 1006706695)) (node (lf 10551960982613777399830) (lf 8855220860888101011472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 14295834777) (lf 1098969578946330662) (lf 14295834777) (lf 14295834777))) (node (node (lf 80999653353768227677749252) (lf 3293453) (lf 129755526299716) (lf 80999653353768227677749252)) (node (lf 3154485291) (lf 8855337958876459368472) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858438) (lf 747682759421771784) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17248821469) (lf 1130538759688732742) (lf 17248821469) (lf 17248821469))) (node (node (lf 10035389090457605734408) (lf 3391803) (lf 7674728336952530599984) (lf 10035389090457605734408)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 828747553117241358) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 7305703361494888349704) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 3342697) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 112161729380396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178546321) (lf 11007123492) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 6125057700878335901710) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13355835527) (lf 2023609) (lf 8707800033984021921814) (lf 13355835527)) (node (lf 15369412773) (lf 7527172381168909221904) (lf 15369412773) (lf 15369412773)) (node (lf 4228309039) (lf 7822338327135587500096) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1062946279485440048) (lf 1810643) (lf 1810643))) (node (node (lf 112711552966797) (lf 3473689) (lf 135253889826896) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 86871887822876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 1098963530357309448) (lf 44535120437257) (lf 44535120437257)) (node (lf 133056612319460) (lf 1099005862830047336) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 936845489248239752) (lf 3227973) (lf 8560172056890246201400) (lf 936845489248239752)) (node (lf 12953460909) (lf 8855256897381701435422) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 1130538755930636302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 9076689871766028861448) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 3309941) (lf 118209782145159) (lf 118209782145159)) (node (lf 1405154423445291032) (lf 7896026214343152943150) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 64327135043605) (lf 13959913552) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991998988336) (lf 7674521155976508391444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1138821) (lf 132506789224625) (lf 8707745989688981749780) (lf 1138821)) (node (lf 10268893321) (lf 6641530507245635469328) (lf 10268893321) (lf 10268893321)) (node (lf 1581241) (lf 8855256909476329340980) (lf 1581241) (lf 1581241)) (node (lf 65426780905495) (lf 1130504672546062372) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9731907717) (lf 17248952513) (lf 96768163708966) (lf 9731907717)) (node (lf 1035927981531652230) (lf 85772107743256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 869299194305118384) (lf 123158993305676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241755165) (lf 1130537659237564472) (lf 6241755165) (lf 6241755165))) (node (node (lf 87420906365063) (lf 3162407) (lf 7231916400593078714404) (lf 87420906365063)) (node (lf 25841409253391) (lf 7527082315773431414812) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 882790748511567884) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 81372987424776) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840614172431630340) (lf 3342673) (lf 8560226106682844512324) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 6641611587432091074604) (lf 16308920467) (lf 16308920467)) (node (lf 1071978770662473870) (lf 1130533258775068692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 129751768203276) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4630814725) (lf 2007157) (lf 127553416003606) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 6641602564839673528336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 15101255893) (lf 1130504672680280102) (lf 15101255893) (lf 15101255893))) (node (node (lf 11476787339) (lf 3547567) (lf 140749300564016) (lf 11476787339)) (node (lf 15637717129) (lf 7896017195049270280216) (lf 15637717129) (lf 15637717129)) (node (lf 125907571875973) (lf 698134917183275016) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826975) (lf 1153029267149291588) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854093) (lf 3244337) (lf 8781541981979301953572) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 109961632350236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921869) (lf 1130538755796418572) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 9003056057440805912656) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 7379562415175108132908) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 891797948437413910) (lf 16174948557) (lf 16174948557)) (node (lf 16175194347) (lf 7674521152677973508110) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1543626759) (lf 16577781975) (lf 7674593214670058078230) (lf 1543626759)) (node (lf 999903581552459926) (lf 7527082309176361648144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 1646745) (lf 1153012774474874918) (lf 1646745) (lf 1646745))) (node (node (lf 112709673787531) (lf 3457297) (lf 140750642741316) (lf 112709673787531)) (node (lf 11745452171) (lf 8265096191712208519192) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 1130504670667014152) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 1130531063778312272) (lf 876645) (lf 876645))) (node (node (lf 97316511015049) (lf 3522875) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 11216124835161333678096) (lf 7527046288075924013086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306960662733) (lf 891797947900542990) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145191) (lf 7305739390291907379208) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 11812429872) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202545) (lf 7305649321597894688782) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 7305658333200028598407) (lf 2007273) (lf 9445669796933746163734) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 7822338300747308433424) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 1098975076504469552) (lf 1827027) (lf 1827027))) (node (node (lf 7527046286980976582794) (lf 3440925) (lf 134155988795496) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 7084324429206577840156) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532526851584983048) (lf 1153006725885853704) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3162439) (lf 7674737348549831868472) (lf 10134659219)) (node (lf 132504104607917) (lf 7896071241543333707806) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966988999) (lf 16845537300) (lf 14966988999) (lf 14966988999)) (node (lf 9224444023324234301610) (lf 9002947931467330224136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 3277175) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 8855301942174068244526) (lf 12416639157) (lf 12416639157)) (node (lf 12544308434414017740820) (lf 16846225512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107217) (lf 108861583835156) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1204363) (lf 8892402629997261095088) (lf 8707754996888236507156) (lf 1204363)) (node (lf 12416393353) (lf 8855139796094808195088) (lf 12416393353) (lf 12416393353)) (node (lf 499763) (lf 7822284277342989189172) (lf 499763) (lf 499763)) (node (lf 14430134471) (lf 1044925283906158628) (lf 14430134471) (lf 14430134471))) (node (node (lf 13490004101) (lf 3187075) (lf 114360350015526) (lf 13490004101)) (node (lf 15637733541) (lf 86871619387416) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231119024) (lf 117661971955796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045))) (node (node (lf 10671497359) (lf 3309863) (lf 8781442902787499622436) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 7896026204447548293148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 936833944040112140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 8707529810309797806088) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3473749) (lf 9445669822222513602628) (lf 117108525670547)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 1130537656821645332) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994218401956012) (lf 6493992581253686394892) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 13221568645) (lf 13724904574675183108148) (lf 140747555733526) (lf 13221568645)) (node (lf 121506572181645) (lf 7822194185559232315408) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 1474612) (lf 1466523) (lf 1466523)) (node (lf 1843415) (lf 1130512369261789222) (lf 1843415) (lf 1843415))) (node (node (lf 15944059559947) (lf 3260681) (lf 127555697705016) (lf 15944059559947)) (node (lf 15637880969) (lf 98966247473176) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276964864197) (lf 698139315229851656) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1585320401457348688) (lf 1044943975603830854) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 44533509398543) (lf 3359031) (lf 8781695104366632828964) (lf 44533509398543)) (node (lf 1450033) (lf 112160655638556) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 1130485979371716622) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 130851011411976) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 3195235) (lf 9003074085033454960744) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 105564659515436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16175079633) (lf 1044920335768289302) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 107761669537806) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4764917767) (lf 17249001717) (lf 8560117995003019984918) (lf 4764917767)) (node (lf 1315079681447600132) (lf 7527091316375616405520) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953559197) (lf 131953610063926) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 882802294390292528) (lf 761931) (lf 761931))) (node (node (lf 95117487743109) (lf 3391763) (lf 130855172161606) (lf 95117487743109)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130512367248523272) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 1098992668690514000) (lf 942187) (lf 942187))) (node (node (lf 114908697043081) (lf 3408193) (lf 8707908134668730171440) (lf 114908697043081)) (node (lf 97318524526737) (lf 94568603549726) (lf 97318524526737) (lf 97318524526737)) (node (lf 121509793800333) (lf 1044920335231418382) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834823) (lf 3309935) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 7084360467899201519662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 12349038648) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 9076536752677232869390) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 40133852274697) (lf 17248886969) (lf 91270471270436) (lf 40133852274697)) (node (lf 1324114369164197927) (lf 112159850332176) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12819226783) (lf 1572928) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 1153059505128341552) (lf 1728715) (lf 1728715))) (node (node (lf 25839664226315) (lf 3359007) (lf 135255768875116) (lf 25839664226315)) (node (lf 130303739076749) (lf 8855211860285916020764) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1108016360619688046) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3293511) (lf 8781587028970692018232) (lf 1220629)) (node (lf 16174686353) (lf 109961766567966) (lf 16174686353) (lf 16174686353)) (node (lf 16040730767) (lf 1130494775867523092) (lf 16040730767) (lf 16040730767)) (node (lf 59930162339885) (lf 8781713103371979554824) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 109962840309806) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 16846274670) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 135249863294996) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1409359877) (lf 1990771) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 253979) (lf 6420178585559972954128) (lf 253979) (lf 253979)) (node (lf 1007667) (lf 7822320306140008218676) (lf 1007667) (lf 1007667)) (node (lf 14967038103) (lf 1071946881670430756) (lf 14967038103) (lf 14967038103))) (node (node (lf 13490135177) (lf 3285391) (lf 140748629475366) (lf 13490135177)) (node (lf 12416508041) (lf 8855211858086892765208) (lf 12416508041) (lf 12416508041)) (node (lf 11953868503918762827780) (lf 131955757547606) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911))) (node (node (lf 11745222795) (lf 3457325) (lf 7305739405685070168100) (lf 11745222795)) (node (lf 97318524477583) (lf 7822284264148849655836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1486246156249423882) (lf 1130531059214909452) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7986864231) (lf 7305586267904576503816) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525703317) (lf 3359067) (lf 8707800060372300988486) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 7527082324569524437036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 738675561106538518) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 7674584201973245181964) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 11074183301) (lf 16443547829) (lf 7231862349700968775702) (lf 11074183301)) (node (lf 990895282651873420) (lf 6715398548333900709904) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 105565330604086) (lf 2056347) (lf 2056347)) (node (lf 1761433) (lf 1130531060959739942) (lf 1761433) (lf 1761433))) (node (node (lf 42333143965709) (lf 3490059) (lf 140749837434936) (lf 42333143965709)) (node (lf 1044936279761125512) (lf 8855301930079440338968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026937276964839556) (lf 10402988040) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1585337444088905808) (lf 1130534361642156102) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 44533509398537) (lf 3178809) (lf 8781587019075087368230) (lf 44533509398537)) (node (lf 35737416622097) (lf 116558702215196) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114897932) (lf 747682759824424974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 8707601867903835865096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 3211625) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 8855337969871575646252) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 1130534358420930582) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 129751902421006) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11208302727) (lf 2105591) (lf 8707745990788493377558) (lf 11208302727)) (node (lf 12148121765) (lf 7527136352371890192400) (lf 12148121765) (lf 12148121765)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 778267) (lf 936845489918836784) (lf 778267) (lf 778267))) (node (node (lf 112711552868493) (lf 3326231) (lf 127557308317776) (lf 112711552868493)) (node (lf 59926672416781) (lf 6346391615862070296604) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 1153035864219058256) (lf 1990885) (lf 1990885))) (node (node (lf 936828446616682632) (lf 3522881) (lf 9445795912016963928112) (lf 936828446616682632)) (node (lf 16174686383) (lf 7084360459103108497438) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 1130534357884059662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 9076680864566774104072) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782145171) (lf 3539315) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1089988771796639890) (lf 16845930564) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084153425) (lf 8781587005880947834894) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 9740205143286557491204) (lf 2056315) (lf 108862657576996) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 117657408552976) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568176) (lf 116561655005256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131))) (node (node (lf 25840603750407) (lf 3490079) (lf 135256305746036) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 7527055294175667142684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 738675560435449868) (lf 15638012103) (lf 15638012103)) (node (lf 15906709733) (lf 1130538762775740532) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509587) (lf 3293515) (lf 8781695115361749106744) (lf 46731190509587)) (node (lf 7717953587) (lf 112160789856286) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 882790749048438804) (lf 14966907023) (lf 14966907023)) (node (lf 13429720636300764741676) (lf 78074720927756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261021641035644936) (lf 5756068777307456864272) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639129) (lf 116559910174766) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 16509788278) (lf 16443416773) (lf 16443416773)) (node (lf 141303419347177) (lf 6789140490831622602772) (lf 141303419347177) (lf 141303419347177)))))) (node (node (node (node (node (lf 90119) (lf 132507057660081) (lf 7305793440084505690132) (lf 90119)) (node (lf 101715094462613) (lf 5829873768000938803216) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515701) (lf 7379517383576880857140) (lf 1515701) (lf 1515701)) (node (lf 134704470204565) (lf 792723704772952100) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370119) (lf 70926084087873) (lf 134151425392676) (lf 110511187370119)) (node (lf 15503515783) (lf 7084252369413516525592) (lf 15503515783) (lf 15503515783)) (node (lf 11806492703664571351088) (lf 116561923440716) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6510321693) (lf 1071957876786708536) (lf 6510321693) (lf 6510321693))) (node (node (lf 87420906365067) (lf 3260709) (lf 7305658340891777351716) (lf 87420906365067)) (node (lf 26941189316623) (lf 6715425576528734748700) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 1130500272888872972) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509573) (lf 3178833) (lf 9002902928456405270596) (lf 46731190509573)) (node (lf 16308936883) (lf 131951999451166) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 1130517865612050452) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823949) (lf 96766418878476) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 4630618117) (lf 16577880275) (lf 107762206408726) (lf 4630618117)) (node (lf 1269907) (lf 86871082516496) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 112162266251316) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 1153011674963247140) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9597722763) (lf 3449251) (lf 129754184122416) (lf 9597722763)) (node (lf 15637815461) (lf 6715425574329711493144) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 85221547401228) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 1130537660042870852) (lf 15101321375) (lf 15101321375))) (node (node (lf 6420178585566483398790) (lf 3506479) (lf 9002893903664964468772) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 7822320292945868685340) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 1098963530625744908) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 96766150443016) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136348821) (lf 3408225) (lf 9003056051943247773766) (lf 117110136348821)) (node (lf 101716973625493) (lf 7896026213243641315372) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078722576) (lf 1130504671606538262) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1648379043718709294) (lf 6051198666989325418510) (lf 1648379043718709294) (lf 1648379043718709294)))) (node (node (node (lf 1543577607) (lf 13798700558169410289718) (lf 9002749780780306956310) (lf 1543577607)) (node (lf 10551960982613777399822) (lf 95667175669776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 7896125297933001785398) (lf 4362575901) (lf 4362575901)) (node (lf 1745049) (lf 1130537658029604902) (lf 1745049) (lf 1745049))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 130855037943876) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 109961363914776) (lf 11745468587) (lf 11745468587)) (node (lf 1468229559387742214) (lf 1130494775062216712) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 17248821457) (lf 1153030366660919366) (lf 17248821457) (lf 17248821457))) (node (node (lf 79724190736521) (lf 3440955) (lf 8560172052492199690288) (lf 79724190736521)) (node (lf 62125695672337) (lf 1277980) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301381) (lf 1130504671069667342) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760200) (lf 7674638242969750470664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84022336846697872777953286) (lf 3178861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353681) (lf 16845668388) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202601) (lf 6493992582353198022670) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11208417415) (lf 17248985321) (lf 8781587010278994346006) (lf 11208417415)) (node (lf 15369281669) (lf 8855337954478412857360) (lf 15369281669) (lf 15369281669)) (node (lf 4228309023) (lf 112163071557696) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1130533260654116912) (lf 1810635) (lf 1810635))) (node (node (lf 6346382602072256233604) (lf 3490073) (lf 140751448047696) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 86871887822876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 1130537656016338952) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3260741) (lf 8707746009480191049784) (lf 1204243)) (node (lf 11879686289) (lf 100066161770526) (lf 11879686289) (lf 11879686289)) (node (lf 14027415751) (lf 698140415546802196) (lf 14027415751) (lf 14027415751)) (node (lf 15906726091) (lf 9445624753240890982408) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 3342709) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405158271937331224) (lf 100067235512366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12544308438262509879364) (lf 13959651408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111225898279994892218925104) (lf 90169885884436) (lf 111225898279994892218925104) (lf 111225898279994892218925104))))) (node (node (node (node (lf 1204357) (lf 141303419117745) (lf 9076680871163843870740) (lf 1204357)) (node (lf 12416393367) (lf 7379400270195359711248) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 100067638165556) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672326) (lf 882795697320525860) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 110510650499205) (lf 17248821441) (lf 101166210285606) (lf 110510650499205)) (node (lf 11879637157) (lf 85772107743256) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 131955086458956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305045) (lf 1130538758749208632) (lf 15101305045) (lf 15101305045))) (node (node (lf 96216999387271) (lf 3211559) (lf 7305703376888051138596) (lf 96216999387271)) (node (lf 34637770711055) (lf 8264952078723155656732) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638077641) (lf 1130511268005314572) (lf 15638077641) (lf 15638077641)) (node (lf 15369543845) (lf 7305577260705321746440) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 3375445) (lf 8707800059272789360708) (lf 86321931657363)) (node (lf 1482805) (lf 7084333445201925619756) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1071941933398343700) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 135249326424076) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 9463472261) (lf 64329148440629) (lf 129752439291926) (lf 9463472261)) (node (lf 10478164998020038606868) (lf 7084324422609508073488) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 14430150857) (lf 882796796832153638) (lf 14430150857) (lf 14430150857))) (node (node (lf 13624270987) (lf 3178761) (lf 107764488110136) (lf 13624270987)) (node (lf 12416589961) (lf 8264952076524132401176) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1153059506470518852) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 3309873) (lf 9002902910864219226148) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7822338307344378200092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 698139315632504846) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 8781713142954398154832) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 1130512368188047382) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 90169483231246) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 2617368583) (lf 16577781943) (lf 8560036930209727168534) (lf 2617368583)) (node (lf 999903581552459918) (lf 98965710602256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11658630518499183001628) (lf 8855401025763917086774) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1008923978503880856) (lf 1153059504457252902) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 95118293049483) (lf 3490065) (lf 114362497499206) (lf 95118293049483)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 882790748243132424) (lf 15503909063) (lf 15503909063)) (node (lf 942181) (lf 1130533262801600592) (lf 942181) (lf 942181))) (node (node (lf 114908697059465) (lf 3277117) (lf 8707800048277673082928) (lf 114908697059465)) (node (lf 11216124835161333661712) (lf 7822194193255813709854) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510062301325) (lf 1130512367651176462) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 7674674271766769500168) (lf 15638257865) (lf 15638257865))) (node (node (lf 87421443301511) (lf 3162479) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 131952938975276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718215763) (lf 16845766704) (lf 7718215763) (lf 7718215763)) (node (lf 62129856716849) (lf 8560027918612425900046) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1122313) (lf 16443580601) (lf 8707908120375079010326) (lf 1122313)) (node (lf 1026919682631049348) (lf 7896125277042280857616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575583) (lf 117660629778496) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 1130537658700693552) (lf 1827019) (lf 1827019))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 135255500439656) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 7379472334386467536924) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 1153059502443986952) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 3211591) (lf 8560181064089500958776) (lf 14161191059)) (node (lf 132503030833297) (lf 8855301933377975222302) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730823) (lf 738675560972320788) (lf 16040730823) (lf 16040730823)) (node (lf 1941613) (lf 9076734907762302648328) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 3342711) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 105564793733166) (lf 101717107974297) (lf 101717107974297)) (node (lf 12544308438262509764628) (lf 15838961772) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107185) (lf 114359142055956) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 80273610948740) (lf 9445818464107209818288) (lf 8560226080294565445652) (lf 80273610948740)) (node (lf 828746454143238280) (lf 85771570872336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 16577650899) (lf 1130531060825522212) (lf 16577650899) (lf 16577650899))) (node (node (lf 10268844169) (lf 3195139) (lf 129753513033766) (lf 10268844169)) (node (lf 12416589991) (lf 7084324427007554584600) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620096901296) (lf 117661971955796) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832803997) (lf 936856485035114564) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745239183) (lf 3326247) (lf 9076590807967389319204) (lf 11745239183)) (node (lf 91277957880799342247591950) (lf 100066027552796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 1130517865075179532) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 82472499068936) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 3539285) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 64325255864357) (lf 6715425585324827770924) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1130538756333289492) (lf 62128917192781) (lf 62128917192781)) (node (lf 1067481769849749676) (lf 6789140486433576091660) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 10000375941) (lf 13724904574675183108148) (lf 6125057705276382412822) (lf 10000375941)) (node (lf 846763051944411276) (lf 8855211853688846254096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 7379562420672666271798) (lf 2056371) (lf 2056371)) (node (lf 15101255833) (lf 936839992360697894) (lf 15101255833) (lf 15101255833))) (node (node (lf 24740957888523) (lf 3293449) (lf 129754720993336) (lf 24740957888523)) (node (lf 828759099600830600) (lf 8855256894083166552088) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 954875284611965060) (lf 1130484879457419272) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1585337444088922204) (lf 1130531063107223622) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 26939175837705) (lf 3408183) (lf 9076843009546522525732) (lf 26939175837705)) (node (lf 35737416622125) (lf 8265096193911231774748) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 10403037198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 134149546344456) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 3228003) (lf 9445795942803289505896) (lf 1237015)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206673) (lf 1130531059885998102) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 108861181181966) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4765048839) (lf 2023669) (lf 7305793441184017317910) (lf 4765048839)) (node (lf 1315106070263595045) (lf 100065222246416) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12685058221) (lf 131953610063926) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 1130511270421233712) (lf 778323) (lf 778323))) (node (node (lf 112709673787525) (lf 3277077) (lf 134153707094086) (lf 112709673787525)) (node (lf 59926403964965) (lf 131951596797976) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 936833943771676680) (lf 44535120453701) (lf 44535120453701)) (node (lf 1594336947366314084) (lf 1130537660848177232) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 114910844559501) (lf 3440961) (lf 8781695110963702595632) (lf 114910844559501)) (node (lf 132503030849709) (lf 7084333437505344225310) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 1130531059349127182) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908965) (lf 7674728314962298044424) (lf 1908965) (lf 1908965))) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 16845832248) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186193) (lf 7674593210272011567118) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 9739988966106397196292) (lf 2105529) (lf 96768029491236) (lf 9739988966106397196292)) (node (lf 1324114368627269638) (lf 116557896908816) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 864796144030826654) (lf 8855355999663247949896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056403) (lf 882806692436803640) (lf 2056403) (lf 2056403))) (node (node (lf 25839664226311) (lf 3408159) (lf 140753327095916) (lf 25839664226311)) (node (lf 6936768500368374268044) (lf 94568469331996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 698140415009931276) (lf 14027399367) (lf 14027399367)) (node (lf 7852564549) (lf 1130538762373087342) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496403) (lf 3342663) (lf 9002947957855609290808) (lf 15944596496403)) (node (lf 132504104607889) (lf 7822338308443889827870) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040681671) (lf 792718756500865044) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749317144652) (lf 9003074032256896827400) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 31337759301653) (lf 3416479) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 8855355985369596788782) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 16846323828) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363537) (lf 140747421515796) (lf 141303419363537) (lf 141303419363537))))) (node (node (node (node (lf 2483101701) (lf 7986913395) (lf 90170020102166) (lf 2483101701)) (node (lf 221203) (lf 6715326490739862650896) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 8855337974269622157364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16577650887) (lf 1130534359360454692) (lf 16577650887) (lf 16577650887))) (node (node (lf 7379382255801213173892) (lf 3293443) (lf 107763951239216) (lf 7379382255801213173892)) (node (lf 15637880999) (lf 94568200896536) (lf 15637880999) (lf 15637880999)) (node (lf 11953940561512800755716) (lf 131955757547606) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911367) (lf 3506477) (lf 8560118002699601379364) (lf 96217938911367)) (node (lf 131403519221927) (lf 7896071240443822080028) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 1062934733606715404) (lf 1679563) (lf 1679563)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 3391835) (lf 9002947965552190685254) (lf 99516071190661)) (node (lf 101716973740197) (lf 7822230229749414133804) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 747682760361295894) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856897071) (lf 8560027917512914272268) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 13221666949) (lf 16443416757) (lf 7305649325995941199894) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 7084333429808762830864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 105565330604086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843413) (lf 1130533259983028262) (lf 1843413) (lf 1843413))) (node (node (lf 42334217707533) (lf 3178765) (lf 108864805060676) (lf 42334217707533)) (node (lf 1044936280432230536) (lf 105563317338136) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 16845438984) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 1098987171132375110) (lf 15101321425) (lf 15101321425))) (node (node (lf 10035244958226898321416) (lf 3211577) (lf 8707908129171172032550) (lf 10035244958226898321416)) (node (lf 62126769446959) (lf 117658213859356) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 1130494775464869902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 7305658325498614562824) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3228009) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 1130537656955863062) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 130851414065166) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13355786375) (lf 17249001657) (lf 7674737329858134196246) (lf 13355786375)) (node (lf 11611185285) (lf 8855301925681393827856) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 8855337980866691924032) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 1130517867491098672) (lf 680011) (lf 680011))) (node (node (lf 95118293049477) (lf 3375385) (lf 129756331606096) (lf 95118293049477)) (node (lf 59927477723173) (lf 6715326497336932417564) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 7674638247921714299016) (lf 3547567) (lf 9445804919216218685488) (lf 7674638247921714299016)) (node (lf 106114751783057) (lf 98966650126366) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707800064226900869260) (lf 1098963530759962638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908937) (lf 9445615746041636225032) (lf 1908937) (lf 1908937))) (node (node (lf 100615985488007) (lf 3178869) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1744981) (lf 13288824902) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 8707908115977032499214) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 9740205143287027277830) (lf 1007731) (lf 114360215797796) (lf 9740205143287027277830)) (node (lf 11745419399) (lf 117657408552976) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 117661166649416) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9224371956932425629850) (lf 936849887965347896) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81604190059559036492267526) (lf 3522847) (lf 140753998184566) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 7895990175650529263644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 1130493675819008012) (lf 13490512009) (lf 13490512009)) (node (lf 16443580645) (lf 1153059509825962102) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3391821) (lf 8781713129760258621496) (lf 29139004497941)) (node (lf 3691405331) (lf 116558836432926) (lf 3691405331) (lf 3691405331)) (node (lf 16040648847) (lf 1130511268542185492) (lf 16040648847) (lf 16040648847)) (node (lf 13429734148748914294828) (lf 7231790286609372577804) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1261038683667218452) (lf 6346364587667236257808) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526453) (lf 117659421818926) (lf 12953526453) (lf 12953526453)) (node (lf 14295802005) (lf 16846340214) (lf 14295802005) (lf 14295802005)) (node (lf 132507057856721) (lf 7305649324896429572116) (lf 132507057856721) (lf 132507057856721)))))))
set_option maxRecDepth 524288 in
private def p41186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f6111823ca573103424652b78aae1e3a95ac0a701d14ace114822301d14ac62e9882a93c327d44f052af8592005a93fc04b24fd4ab61df8278a55711b424652a9915e225644a896d09854a9e39384c2a54b015c2624837906e4a8e48389e393a6278a950c383087d4a7e213843905ed4a7601f81aca5371cd4372529984f24a5e8ef88aea52b05c430c85dca5271a942c252918be249d2947c07b1207240c946c9f511614a2e4df892d93d624b2944c745250f09dc942d1df1375262e4d1898aa50727cc4945281a4d6261a93fc4c324fb01ec93dc96d13e622ba93cce8d072a365293bc0590b09264e4f88992a4eb142c939c035097549c63728881104e19fa23fc46108fd49be4d386b69eff00940168f7ea4db2404935c9f312d949a6335867d0ab9499e00380c6a4cb016c04f482591022092931c6ed09c6127a930c8c31209492628f855c904b209433f521f872a1bbc014825a927b0f9448689f3127947fe8ff813b025a3ee28ffcf7d026a3e2a078c16d035903b6076800d01e147962cc8140a12711cc8f2489991321ada848c695094a15727ddc21d08ce06f41224fb78eb216ec40d4fb58d7222662418613935a26bc4ad453d844a093229cc5390caa14f224bc6830d6506d630988a711f106be0d7800f0369125624b84210929225e01f84b68a83002444c8896815702ac2a080ea92830d4c8ff48e393e2238a485c701096922763e587150e911896023804900960114094807300e204e409b86251216433c7db90292142424c18e89410e2622727d4c6ef04b1227614d90d100020a3c14b907d21621bbc44e494180860a6c8688001052e0a34858828f079a41f486c86ef0e2e22763a389bd1382226444e8903128209641f382d505c211e4869880706f1242e09c8047008a242c81585711f51242e09c804b008a242c7da8fb9243e43827dac90b008a15c42b78fbe921704dc09c80730092011402180011f6a428c7dc9095063a0a6c90d90dd07920a3c38a90b320fe1bbc4858747218226f444c890304b60e3c1ca83971fde438c0b6803f0c0e08240d84fb5809201149248fb521220a6c2b88fba9f6b49240398049008a4244021873b0ae23ed492fc62109a53ed62778fb512160a3c7d7525d8c3e134a92dc5f50c0619fa92cc7150f8e1d22190c0ad0642049a92bc38b087d495634a8560a4a70e0c1e8524da49a049a928c03f0361493e919893ea49b00540f4524b93e626ea922c16d03d948ae4e989408c4b04dc0238049008a010c1dd922b0c4a3ea48109023063a486a915c3bb026e04e40398049009601140218001219e3edc8509093063a0a3436c86df0e261cd4397828f21aa434483e86ef12161d1c91589bd1132240c12c82d505c249148694625827201240228625212a42462b88fb08f47151c33f4625877604dc09c80450086486c31290a3063a3ee2312c0430776486c181873b026e04e4039804900960114925909109de134c35486290c4a48742b385710ade3f0414d835d06a234e469b8fbf1f7619fc2a387a31f7a1c1c3cc524b8776010c90d8073008a492418f831d05360a3c7df8fbb12163eba924c1370272012c022921ca48f010400b52458a92201c3c952438db212f42d484ba8aa71c1c2a984b4a4831a5433f523fa4721d1a4f2c9bb139f27cc4e748a19142279291ec5670ada189433f523b9aba356c33f5239a46626f291bc70f008212e23d1c71d0dd21efc3b18747137622544e787a2a46b268c4b4523393ea240a918c35d0b9148be31084f709a548560b6803d075a06c2485c7150dda000490a8747017e271412c88a5914a242a058c229016148b6348851f0b561572912c25f002d23fe2b8856f065d22b647f86b9115a26c247ad22511e942467da909f063a4242915d0bf243642428e3c693238d48a6092832ea44f116c11d522593f22692911c1a5032a005a910ce5d0ae2396211dc6970475487e2ba857f219d48768518fb30ae24282127c6ad044a0494127520d8446483290dc73b0519486622a8492a42f2594461c9eb1185485638a9206a417088c90548d793a6235a4e5c9eb139524ce4568932a42727d44b1521180021bcc3bd849f139627ac4b2499993f22662907c8cf134d246e4fb891a914f229c4cd520d8d32482e22a823ca41325a44d18908a3931a648e4520780021bb424f8747240b258c4fa89bca4071d943c8520186b247f24ecc2c7065522a645489d8a3ff114c24651fd881612328fdc401239d47e6070823ca3ef0b1c17e51f5915223340a048eb92aa233e4fb88ea915722ac46751f384ba115c17b51f182e209328f7c5cd0c2547b61c191eb858e115c21f51e988b2066c24351e7847a08e422c81b0a3cb08940e8824ca3c71c2c25d51e19202477e4f9890c92bb22b44ae49b3912a26cc36b492593b62492491c9f9124547760b68016a3b7089412751d984c60af28ebc95323ab27e447a48fd935e23f28e9c42307a147461ff91cf88a212328e6c45705f1472e36b89bb13e626ca8e4c22301ca471e22d823ca38b1184223821b066e120c05d895b046223c645588f0a387086c05d82311197050447589f7119508ee111819d0475121e111823a890b121c20984848d7b086c3438447045d1aee10e86a108c60912328c6bd0ca21aea8e0c3e108be12128dfc76d087219fa8dec5250b05) (ReplayFast.packedGroup 6 0x251a45ec9f7117922ee4fb88ba92ff27dc4bf494993f225220b5c9f902d502964fc80a4926b27e449a444f93a6113a4bec9d313f525ee4e989ec929f27ac4c448c193ea230228ec9f30a39224e4f988929043277441046d793721b5a4a5c9b70dad19864d08660929326743304947933e198228ec97b0a3925164be851c889f253c227441f9296107a46ac947083d234e4a4841e917b251420f416b91a605aa45dc8d502d5029645d80a4913722f4052400991360022449c8930011227e44f80089147228c004535d84464d729b0c05126c14c2e034930aa69b015c9a652b191024ac2965c6f525954a9e02b92a69eff00a47bf494188da2502917c069245d0c860318320a38f088c8e34173844e05ca415c881105508de11182368473088c11c423f844608fa3b6c8830ed9092e112824a84a308941284249844a09229c2c7372709486e035921aa7cb014402b8fc4a7c7152c25c53e1886610b41e853df8396005a9eec6cd0f494f6e1fd81ea86031c6c9df827885f70bec21283008c07199c2c445f5806a1c2c93984b90c0617d42c553d98f4a4f5e3668742a7ab1f2c3a153d38146040a9e8c01501cd4f3e08b8160a79b1c5c9df931ea79713fc30f9314a497198c3338584921b1c64486924b25d94d963839364a3db11c48f653c9871e06c248bc951122d25b620381b0921b24344b68279098a0eec30581eca78f148c2b05287913a0c2494353c58a3e1582423c81f0c1a0f0c42353c386121f2c94453258e324c924dac47907d1237638c92cc908f072442389b511b94f069ac93bfa50a1d1a9dec6ed0e324b3a9ddc54112dd4ee633a862aa76f1ab49dac51f0b051e6634c8798a767179c9d8c9a7132327dc4c853af91d611f29d6c8250cfe4b560b885dc8c0b0bc496a45f78c0a17da9d5c31104ed4ea638d936ea74f4d841889342a74b1c6495453a3825601ea9d0c067079a4b029cfc71909854e763ef87489337183c330899b13e226829cdc71b26894e6637687150f961d129cbc13700f54e563b2878ea5a722e49698744a7274b4c45c53918faa1d129c7d29700ed497e034925e8be717cc33f538d8afa19fa9c2c0690c52134a980c05326011eae39083110ec609e49c287aa87cf11ec1f3538b83f60e6449e49c993ea27222c5c51f0cfd161e2c3866f0b1520d637b85e5106924f61df893d26b1231e4f988c693a327ac4e8536b85ba1bcc29a936aa7134a0c1a552ff8786183497f934ca70f1e949c2c91712a2275a9a4c70126914e0e48b883512a2279a9c0c2dd0a6a031a9a4c5ff2691250e4fc8943083d4dfe37e87650fd21e4a9bec3bd26994dee1088031013d4cfe02b933f26994de642883d4a6ef0e64500537580ae4d6499fd33f122d4dce08188c912e14d7634b823892c7258c4fa805726b94dc613b834d25074a0c48648d993e623629b7c3bd04f14d9601d9364a683012c9a0807ca6db147c2c4536b8ec61dea126c24d258d4da60b481c8a4bf1cb427e925ea6630f0c98e934d266225d29b3c6fd007613cc9b2c557097149762aa85430cfd1cae39584fd24b94d8e38f87a4a6c31c7c261535f8096130a4f7c6cb24fd26d64a889ee92d327d44da86d6914322844b4535d92de4a9a9adc04926b31c9495640818eca1e4a03fc07f000202029abc0210941081e1039244a6ab1c9c93f5353919e23da9a8c2cf087d4a369468962a69f1c941e18278a69300fc9a4534d8e4e09e29a5c7d908f60d329a4c50909754a660fc83bd253201fa9a3c5ff01e14d161838276a68725d49988276a68322e499fc95112ee4a9a99ec03701e14cee4e18746938b271448b5339877a0e6449e9302a66f002c38585fd09754cd62ff81aca667484c4b75325a64a245a998c9a312294ca64ba93290e81225644a8960a65f1b8c3dd532d85e2155c075532b8dd21d1a30ec61d0c3219fa994c9a313850bbe93589ba84670bbc11992e2a64f0c2413b532592a225dc261527389ea49ca991c8230e161b92990c70b0bfa49d2002c0470392001403e531f87864c0a4e2c951138a1d0a7cec01f00363e7298ec7230c1a131298dd2ed00964c664e1931780fa22de4d188b6a62b1cdc1ebc05f09a50f561ea842b07ad4c4e017814725854c460f681eb001e045404f530f877e09e49428748a61b2444464c9eb11914c2e370925ea613003c00581e6a60f002c0f4530584ee4a5c03e53038e36014c13c530182d207dc1de827925ff072448988db93a6236a1dcc26303520ed61dc842307694bf62da92fb8d4a1b2297ccc1703df110c2228ba283d707bc00981eaa5ef3c3479b839b1e454bd623186a111314bce28f85848f33005406891e68f2b1e6436d8794923b276c48e52f1847205b48f352ef8b16160c05781269243257c49052ed8e321d1a975c2c506314ba6387826e8bef17dc33f52e78e6a4b963b287baa5c7029c07352e18236005a96fc79b0b054b76239847505194b6e23883cea5b305b40f452d78db21b6c3dd52d58e0e155c3cc5175a2e245d43df9172a5a725444e252d18e36015c967c747259b22544dd52cb804a0b8412c52c982da06c2963c0a7024d4b16354867ea587029c075514da29e45443df914ca3e308948f8867ea5831ce414652bf8cc6199c2c152bd86ca4aee2068494849b1ab4126494d883e257c4a6493993e224e2127c475049d)) (q (ReplayFast.packedGroup 6 0x3e5ea099041206e4114990804f0f920c4482386eb138a09da13dc05f23860ae402f91c3282a017c98a91c3281e134c389827b0db24c8493a85ff27fe3e5c0fb8fe684f740eca099041206e41149429321009e1f24188827b208e477c37594069497292c7d74fff90c23f52525d0491ffe292c082907b042a08440f982a120fa014480f8fe720f241d40b483bd254e25cc46d81c90c1a2184844507b805e41f4a10805120fe0a6484090770e3204d43f084c312e249ac4a789bb0b4a440c3a28529283641eaa10c215283f41f480f907927d641d2a0ec455090d506e37384b8a07340dc027903f271640e2a0bc47304914fae1de933ea5ff4bfc83c530d870a05ca824cfff00be503c8f391c3262a41fc20893ea93bb4124026908120ea42144ee9076a093410481b9045261a40e27ffd07f1ffe505ca0c907e9f2f41e484090751fce4ce48434a4b9f0a41fc5258f97020a0854a0d904920f614c483f8f972496492404b8a64a81b1b2c24f504980be4c548e191e707aa41247d58fc9281a3f12824c3d5209241e4a069074a837505ca0cd07d09ae41eaa0bc05f2386505683d84e3210100264648008a8274104271903c9f073e0c820903f207a225638c8051004e22549f75411929e2592a06c3bd012e294a824d041207640f482490370dda013c4e953eba7d641e2525cfff04220854990907f1f2e025c1da8a4b20f23f9c1cc90868e9726ec3a4c74b0d961d22a05c6a70495501638393c4a807181c8f1531b80be470a7ffcfff006a1c0498d4fffa0fe3ffc02f93c2a7db148c05853e59c22384c33f4fffa0fe3ffc25f93c2a7371ab41254fffa0fe3ffc9e191e7225f085415c4fff806a041483f82af05324e6c0f9903f2256502c883821126423ffc99c912ea737134c36c931b8c8e12ea942c3bd077e4122940c531093d448e007910b80b64bc27fccfcd09ae3f2a7cbcfaf025e3e12082c05b020a003c04892f09f2b48148814bdba50a440a4c3d1030dda00ac4de9213094104160828bdb056a41e2103d101130e4cfc7fc83bb040d261e9f28fc722023e54953933f0146008c4bb83bb1146059c0f6410597b6016c83f820d013e4bc4094801502ce05b40b894031f2e05849f68105053a3f2488f910b27e64472082d07f057250143579123020a3f3c7e68fc50fc24a049534105820a169c4c391df24d64c6c89592a722114c6e988910727ca4e7a988c04f27354c1638d8276820b4c443f091090e4e0414982933ea247440488792a726364a02881c6ed0e893e5e157829902a60dd41ad8fc9223e3ff48818f97009e028c011940d2246503c88e93bb254d503e39984d2a81b1f241888bf2a807016c10692f102e205b400a809f17b641fc9ff816127da500c14e940ba23e137488e5403a4960ae4a0286a5280550267e784dd1f99501e4dd8742a80b492c32783fb10e207ac30486ad23b64d949798421085a0be424380eea7db4bc40b8816d09a6479c36c873305724fb435285890cce500e43b86c8a8033f3c2718fcaa7db193c1fd887103d61ab42c486670a3e4fb2940d2810b4d4ffe1579078a61b013c4ee4105809e0c1c13b930d02094ff615982a127f54fbe298926297b7016c5ed93ef05660a848e193fb9f5e41f483a907727e301449c55343a6864a9a9f7cbdb00b641fc106809f27de4fc49fa53f98dd61d2a9fbc70709714fd67d7908120fa41dc9f9c05126d71c643f0936aa7e3016c14c81531f5e4bc483e90751f0a01440b3816d254e028c7f3896f0046150260fcc41158a0f7c60f53ef80b6134c9c291e70e664fae7d792ffa10241d484492ff2109422e0b692f097b7016c9f582a120fe083404f8bdb21151d5e3ab886110da20ac37253ed897218229a5c66d0cea1612845d1c3025241fc7d7907520ee058483e80510e4e0c1c26b827720f624444399365125a422c9a59082a7d741fc02d820d013e2f6c1ed82b927d3479c9e153e78a4e005a9e1d08109ba41f25edc20d07b6016c159829906ea0d6c7d7908120ea4bc426e84e302da41f483d8fe709a64c8439983b5210e42141cc87c906222f6a9e0c0c9002d3fee44784949ff34f947fd8fa727163fe29d3c6a723b54e763498238a723040c9868276a7174a9c393830726854df602887e10e3213749b5c4c324d626ec3a45331911a125298dcfc7222201443e987190986444c93593651376443437692eca623443c3f0912a95631f6c1cc8ab0a61f1a94979530584820eec0f552ff809e1f244fd52f183d207b423991f98d5a476a8f3c73b09a5470e39684d281f703ec2a045f589ea17d23d5c04f0f5546fe030931093f71c6c98749f980924c124fbc4e1263527d611192f093e7088c8f349f1889a470a4f6c71b278527ae374939093bb1c6c94349db8e364e724e9c71b278126e638f93a6927b012449e49b780ae4bfa4d7c883237d26b6022939a934701249c549a18f8a4daa4cfc049268908ce0a48232933b015c998498980ae4df2117c21b045d091e10e824692bf1a648fc4231843608c2116c21b0459091610e82448487087412148f392be23ca468c95f11a1226e4d7889a930726bc4d64951935e260a473c9af11cd228e4a888a29173254445c49459346251244fc9a3113d25d64d18974918b268c462498193b626024bcc9db12f123364ed88cc926327c4498494793ee) (q (ReplayFast.packedGroup 6 0x1c547c153ef8df6127c12c852905aa4b0a9f4c7010a0a4f329f1c03f28054f3601d93e2a7931be495b53c38e024cca9c6c57927194c9e3909326a75316944a788b2a6ef1c844cf47a9872e4dda3d3c7a70da21ea29c8c52927171bec24f536b8e42006c095936aa6ef1be412d52818df64a029b9c71f003604e493f45218a421db2927c38307a5444692783e4831b44440c653718e4209da9b7c721009204cc9b5c31100f64a5c13b533389e612e2994c04526c249ec03c53158fc213743a25303929e1692932c20d24c94bfe29484c32666127a967cfc9093d44de0279136a58b01640a3820d013d4ade01282d904b14a2e0159285872a096a90bc05326dd44de051812d0f5544d602b871b0dda1364967466193261982893c02d09b2449c12d5131a22a26f2896c38308e20f4a895c34b25161d22894d2330e81449e91989bd25d944964e18748a2431744962511f8d2a4f1288ec96b114a096a88dc6051201446602783070e364dc20dcc1b91125445e90f86ef247d4456919825aa2271ab429e511191ae241a13dc3bd04f5443e0cd910d88b21a642435109805a1bbc3a289bd242648cc24f82590a520b54989510792ea270c882c71b1f35410e01684a104b6177c9e442078e36081a49bc3c92086486a2b2c937078d157e2af86670ac94406393805706124d0a843c78b10294216924851f0cc6160a840c32720eb1cd41465045802e0764093504384fa04940f54f959f2a3fe22fdc47307a517ce2fd85f2838f05a40fb81c69f5f0fd4246408981123eba820c5290f1d251e35b8947134d40fe028936106164dca81ec16d24a140e61c183ae8ec31d843d242cf859e1b9281bc66d0cea16227ffd2050e911d064de87409ffb4ca42614fd38ce619f42c24fcf8dfa4e52082c607097902260448105054242027e6c6df0f1d041683f8fcd00a2041426a8719098649ac4dd808905321d243f090769f9b3ffc83e4fcb85e220143ca4f9f9ff214c47cf4fc9a40a1d027e3c6f30146009c16e80c7242e127a7e2c46f23f13e9e29792629f3f50442d24f99919e1af27c9c42504792f6e02993a890bf0bc43ca41678dda4f32044c1050ebe04140b3808909aa3f3c884911127e213fc895408982ce0ae4082907f0112135427f8f93009a217c880936b220d217e3a5910f133a4a9c5ed926b1376217c7d387488113059c082808920fd2f6e02791312716445a103d3110fc22f6a044c2b90112027426a84ff040e3e4e7e28fc71f9a1f843b48748840f40e4103910127e6441a103c04f0e361d2c88792a71372081c935911513761d243a3932b0f7a1b9c3769113221a1d9495b474ba6221f848ef874a82cf059c8404e178eca1fbc3dd416782ce0abc08284d51c2e3f147e48053077a0c0437586ed1fa64c847e54e1782ce041470b90749f07130c3e493289c2f142c70b82af22361bb438d84d50e8e26ec93592a709fe447270bc04d09aa4ea41de891512ea4a9c27f827b2249059e0b38fae8ed326ec302d26b254d059e08284d520fe059c82090370e3613fc81f92a724d626ec3b486051f3640f2302c4d50e924cac3de860520851da626a850b1f05059e15781050112027404d809509aa059c7ff8f990ed2385c70a912b2212447c02892a71372411499f8977226a0eec1df891703da07ac89b8277002a05c43988f928ed31da4883910500a24ef23b4d07f208a1da488e911b254e1bb499f896f24d60eec90989bb03da440c00a816d0fa63ff4890802b05e242123b4c04f0ed207b41dd8f9f04f11da60278015044e05c47cf827904ee4d641dd876903d5421624f852901d51da61888769254e49ac4dd87470dd61bb4893885722511da61818e13226244b439887689f3f24548ef897513764a9c8928f9b8dda1d1a7ccc50b02093e4e1818769a4961ab4979867f01d61da41b487ba91931ba43e98744912b1a442ad4167820a022404e84d520fe3ffc7cf850b1192059c8838895220923267cd8f931f324a9c376926b13764bb20b3c0a3009e41144649125004e059a7cfd12b221223247cf507b8eca4c8a464c04f014604bc953933f12e20eec46481eb048204027ffc4ff020909ee376830082cf3fe44b091df112609e40b383bb03d9041608282a104f6041402e91e705323ffa824c19702e540ee37587469fff4fd483f4ff9804e4fba7f3c7e10e913f5637b84a0820b041413d931b27f904160828fae9fa307042624faba3be09e24dbc5ff097504164db827b27f626dc13d8105055e507a7d3c7dd2231277637689ec936f041413d805f281e4c544db82af13b926de97f907e84f741fc13d89b71f8a01748f382a1281126de082827b1f5641fc7e8931b1ff24d247d381691f9a0ad47e481f7136e3ffa7e8d4091f9e500402f9315281e1c6c9908fd51fa23f4c1e187c90dd62714981427b84f60a8413d805d27d241fa7cbc00902052ac601a8a4b8e0212e213dcf97056a41e483f810504f63e5c15982b51496412481d8161203e506483b932126924d943ad9087076a3f9c84181f71561412609a9076a077407c15a941926424d241da90791fce40ec84350478cde1b22822c71b0e4e44aa81dc1f726ed3e5e83f827b27851eae183939084f741fc082827b00be4c548e1940f09a61c4c7cb907520fe50541578a4b006a027c0b09365210a422484183c30f55) (ReplayFast.packedGroup 6 0x54ee335867d2a8200d42b1842708720bf44e68df30f8a1d8c68f8229044a54ec37a92cb120a272c49689a10ef6552ca9f95491a9154fe185812d069554ee01a8229044a383c29a8b91061602340938d3aa50702446c78e1983022a624e6cdf30cd619f41148227248e158caa0842708720bf43e2803d006608a411392470032098c70c82dd139a333c6be81372a7638bc184872100920d2c9418276aa7708a4113924705220a5473b8e9b03f61c549c389eb272618929c3c42f086a135427084e91d263a5c90d91e70e7648bc30f83d2939b0b7411185350de626845c88af1173a27341849235093e128c0c48d73196a0a542738d889c331f143b180330452089c92380191a1a32b43798e191a020a5468c84e70e2a54ec4f58d15137a484c7d34e1986121c84024938704ed347e70c953f1a3d386616c82dd1c315556aaa830b060e3902aaac67d0ce619ac33c8d3d061248eaaa9c229044a16bc09355519c5e0c1c6a4554fa52e01eaaa6c4630901552eaa585330a5e3432aa5cd150a6a3a5aaa4c14f024d551e38c927eaa8b44a47d45543a46626f43a15541844e08a400b553f85b633f2a9ec229044e1c5400b953b8452089c9238d0d003200cc01e8cad19e6139c3a289c3116e54e40fd82911a1154e603e9467009633c4a9bc5711a2154d60df8242aa67030c11855318f021e1c372552f8d0e521a0f0c1db03c2005aa96c285057554ae1d694f2aa070b3419747758eea1dc4a81552988e61aac0f1853caa4f1a7c63855258d0e5422a91c47303a20922a90c6ab03a6092aa8fc6ab03a614f2a8ec47303be0922a89c51f2a26156aa8dc6872a12483c35b55198d0e542490786b8aa2f19440a0951591a226c2a89c70b27c612eca88c0e1047d543e123950d91ea1adaa82c35d2a094ee635493b90b19542e2d6936caa13113405d8230a3371a845b9518da31a3da426d919a81031fb4040550789ae13947a6550584fa0cb2a81d1cb0e8954062e685eaa973025c1ba94b8a9ff066c1da54fd8cc6199ca5d54fb884a53c2087c425084209fc08754f9812e53de1ba8164a9eb16bc92454f38e1a09ba32fc65f0a5617a2198c6a909a21632196c331085a0cb20cec19d26b9536e22c94daa9e3045c3da8363065d53be03284d2a9db09f41ea54eb8d2647a2a74c0db0471102e2059330a9cf17640b9533186e64cc2900c46d2401539626892f2a997103ca6554e388a2100424854e1a70a479c1e854df8a4e02c2a6ec46d06be1232a6dc19b046d47ee23691faa65f1b8499754d9904e1772a6bc451092153563499490a9a711b4a68c4030921533e20a83c4924f1034a3c48fd91fa249aa66c88d29111ace29d86590d65532e22a8490a9930dcc24a54c781b64832a62c3590925530e2368361092547ee1af91faa9830b1419d82e6a97f147c2ad54bd8b72058aa5dc5b90f6a045c2c454b988221d6c16054b18a4e52c2a5bc28925b51e0e3c487830dc93ebe2358faea96b0fcc24640cb81aa032aa59c25d075d032e0658016a963042c05854af86ce097415b54ad87060ecaa55c66f0ac152a62ae94a78e0e12eaa52c283079d528e3498486a94317540b9410f821e0ca2a4fc8f3132d52760cd83b2a93709741d8547f88a60d4ca3f5499899e1b92a4bc0d9046d52564469493881e1252a48c5b725f551be36e946ea91f2234249548d8f16037417e548b88061252a44c46b07ee1242a43c17f045d521621982f8a907069c243548186be51fe2368492a8fb1a4ca0e547b881651e61b88494a8ef044c197547581b208f2470c8cf11c151ce17b82cb0f1d51c601f93f6a8df1b8c3c751cf88d60fac8e7546d84fa0ca2905c69324154796349823ca09702fc07c8339048e479479fc8cd11f53c668258f3f00ae015478c4f3fa0963cfc0298f1ca097011c024804b209551ae37d92b6a8d3081496c531b8a024c6a888c7a9072e4442a33c045026201daa32c1fb2516240c03f51dd80c24772a31c13d00fd51860b69246a8bf1c9c13b545da56e04dc947545b84de03940d7545980c64202a2bc6ef003e22c4457923323be3ea412d930508920b144695455803e04dc947942ca8a71aac29e462580fa189403f48d38e360124982827906f6119418c892511a5514638d86ef0fc21d12a27c9c30e893f562f28fd4a89b04a493f544b804227daa24c70f0a064f32a23c8b71386511638d8746a887028c139891981fe0c360e18540838f1bbc00f871b008a22c4457923323be3ea412d89ad260a09e41bd8449061a0c3c4a1891905cd03ee45788d923be22c41de816904e603ec0e3544189d21d22a1fc39504a950263879408a87b1be41cd80771206096a821c6fb208550ee35591daa873058c07643e988f60fa24cdc69f0b9a266aa1bc03b096d26de27889b6a86b04c493f54338dd650c600e81fb13ed50be00d9428a85b1bbc95b542b8e1e010425e542980f6449645b9124a84f1c64270801f284b1bbca005423803649faa10c2d3087d1dae3b582d2a83f008403e541b8f7a1d22a0cc67f282b05bc2ee54138dde1c543e59129256d4e8e00d80452745504631084f123cd502602084baa807006c38a81390f925006969807a8c37186c30a867e831b063412d533b916e4cea9ffc31126094ff627793cca7f707d403e53f58bfe225a9f9c5f90be215ac2b9867e9f07)))) (q (q (ReplayFast.packedGroup 6 0x4dc16e801901463a444978e9b008200fc70a8d892596240448289091126230c45b80c502ee01da497c13709b624ba748c7d50dd2138438c92d327452f0e00c856f026e0b7475a87d51d2222c4487892b06960c0c5e1803f1b0215d46a6931128ce38cc0fa81fb0e6a0a346d69283879239ea5e1c67d0cd6158c749853509ce28cc5e185c517713a46374867d044e19cc33586790452484c91992cb27ca491c749877f8a6a139c24f43e7817204dc16e806f0946550400c842708720bf433e866b0ac20f9c3bf85332a963b2c758804120fe50b44808909116e15fc0af8d51008a3a44a33477f8cfa19ac2b0813705ba01bc213843905fa1dfa745c4e90afe3ad26c9c909116e18921f3c67d0cd6158405c813705ba01bcaa0842708720bf41f3877f82ca28ca1f3c04b026e14ccaa58ecb00821f54a13907e817304dc16e84a32a820064213843905fa19f4111866b086a0f9c12986f5256e240448488b710da364c2b0877f0096517403b84db09be3a5c76a803f076e36141cd8aeb173a02e40bb88928eff19f433585610dea4adc48488b7120a230c4e58901026e0b740378019084e10e417e8e8b00ee3a440af857f1d621f6c299877e9d2300641118a33141214ccaa580b9007e224c0bb8d849d17001c02280c70a6654da6c9c3e70dea4adc48488b70946550400c856f1b2651749d1804b0aea35326c9c7f3084e21b437a92b7121222dc09b82dd003210e417e92830096136c03b8e911d4a00fc6c9887903f63a2a748c7f326c621e42138253086a0ec47489557872e2e8a748c8731d214a0e21382dd08720bf4217887310f23b1c24792831cf554de6a8857f1d614d8e3ec8bcea5071f64908c47b17650f9e16e9541084e10e417e822704520f9c77c9247007a098c155886d1f8f19ac33e8563178a14d473b8ea51afa0e645d14ef980de389e43c82b69533127c4d0d28d00f50f9e4d084a30e525504213843905fa10d433c829515320f9c3ab4a99826e516454c88b30aea15fc4a7907f1c221f6c29984df0b490f9e4d084a30e525504213843905fa34ec05183e70f6e0a321f3c13705ba00641dd8a99116222d4460922b018e14d4707803f1ade27341f283e70732389c4338e2093430a5414f8e0a925f14d47e3472f8bca0e6c5cf44a388721cbc18195410032109c17e892f1df2128c89582db0dea09644808905139e272c4d08ce1006a3a824d0d12b0dea0b6c1818439085e1d8c3e287a50ef61c7c4d080352a9623fc74949a1887210bc6568cd3027623fc66b44a3884e10e417e83031df210bc197867d0cd612642b184a324221d8c3e29283195a04ec4d08cd7138e23fc4e7936319a54a0e0198dc4a42333840198e1c89471bcc00c822305b6096448089051212273c4e592352422348c670853500622bc494184a2a4231bcc24c87630f8a1e944d0877b0e3e54dcaa54ef980323be43e29211195a00d40198d0d1a3e33f4379834b04b24e06919892aa4231f1416e834b1256272491989a1259644ae8958041006a3302895cccf0066383a77cc67d0cd6348c67082dd006a158c750853513ab0234519492f887210bc397832b065e0c0caa08019125e347caab86f504b2240448289cf125a27541a587d50f8a1f6477088731df1275621c842f060604f409b8d151a4623fc3b187c50f4a1c7c688492f887210bc397832b065e0c0caa082270452491c497813d026e3454691953d11fe1d8c3e28d110e3e012c3d284c312ea2752497c03d0452089c923830300320894908912b0f8a4e04a9e82dd069624ac49789c9116e268403b8d7d03e607d40fd8da91cee55661e49308aa7b343426d955aa7031f141148227248e01ec45888b3242624b41a582dd1a1a33cc3798fd5093e349caa5953d10da3462895c3031a463a8416e82951dc21f54273912aa42308a41139247000e5564aaf807f116222cc90988c1125a484469193811d414846023804b0f8a48441a582dd1a1a3444379873b093e48bcaa5555f808e012c1148227248e08940f9955f242207a40f39561079236040fd8e7aaac3011c31092118f8a1d8c67b8da905ba14d4908555f9b1e07ec1488e86aab3012c003955b2ab23a8475d84e52abb15c4768555b9a1a344427285711a2955663e282dd069624ac4e488c11342031c74985712a95555e00c867d0ce619ac33c8d1f19fa387409b87c5069624ac49789c9118222dc4d08e0f007e35bc4e68077000e012c06393e50a6615c483f49cd844e08940f981fb03ea382c6ce83c903cd1cbe4e6872f1b8954ee350950e953304dc00c867d0ce619ac33c8a9900f6012c02393e524be367254cc1371a3e006433e86730cd619e426a953b28ce01dc69d804b008e4f946ce857123ce075c2b0907f0a662a62a9dc1fb03f235bc6ce803f24be383c26d8e10935f4e4c03d472f8e5e27346f987631a3e1f1437a92cb120a272c3bc472faa76109c21c82fd2a8227346f98d1f0cd619cc33e8679135e006467e8cad0dea096448091df0e5e34043aac049264d1cbe3b187c519fa1bd400c8259246626f448088d9084e10d4aab8d190e5e0a7c68495591366207437286ff0eaa349c1d883971741556638e871f1a561cac68855578e2a1d1426a84e709c23434688803f2822479c90d8cf319ee182c1dd804703ea4da2a9dd53b19f1552611482252a91) (q (ReplayFast.packedGroup 6 0x343401086ed1b9a1f2c38a93990b4e26ec688926b26bd0f9e01083e6933714ac6e68cbd13361f2c5948cfd1a46007c1f3c56f1a220f9caa34ec38e0e55921f3c3e72add2ca66e6899b0f9614ac65e801b026e56442b78df2933714acab98dcd197a02e44cd801b026e3b0c840842708720bdc111856f09ee55c45948bbd018616bc63b4ec38e32012ca13807b116e270c3a291030dce1bac7078e21194f140c2a48a7b8bfa12d24cdccfd0dde007c2d38d110e32012c7fe45a79b9a15bc69195710e2a04a43a293932a7114aeab98dcd197a02e410c95771f3e329c68a87e12af255fc25f8cfd0dde007ca9c88b1116622dc909894f13861d1438a87171a463b0c30f940f09e215fc68685a70b4a057c25086830a56266c53d4f9f9b9a32f4ac18f9f2b161f846f24f9f8cfa19ac11482272b06491c2ae80b90e1255cc9ca8dcd197a55dcac18f9f0fc25622ac2d54b1b513e7e1148227248e3b4474b87cb1f3d560e6e68cbd2aee55ec84095871b8955ce6e68cbd01721ef4ab995772b06006cac2958b2b23551c840c73f0cfa19cc335867927ca5154a098049008a011c75d8e331a9a36b4840958f87920b02ac6ce93284e383aac5c01b2aee1cfc33e82270cd608a4923855d0a2a562caa38e92ab17006cac58eb10e32012c4d7558b8036089c11182291ff214c47ca896b164a1c6445c801704c6189401e8c1b02fe3602ac2c0b91b9a32f4ab995832b0e3714ab980b91b9a32f4ac195850f7a55dcac4d587044e08a49238017007a3e7c7508d7d113a006c4de89c3242622dc3128af103e6552cac44f9f80363e7c4de89c3242622dcac58ff90c4a2bc40f9954b1b613e7e9cc8f9f1da156163de9577224a5612ac5c2270452491c00b803d1b0a3fe46be5589844e08a46ce8db1248e3fe46d45585803618949d1807b03e6011caa59584ab0f006ca169455282624240228047116e18940f9954b1b7656162bf8d32ab0755dc3de95792afe33f400f9539116e270ca0d5539aa7201ec0f980472b0155feabc822704521c2492380171a1a006401e8cf32afe54e457881f32b03552c67b557f916222dc90989c31faa4e648818d271a461c5c38d87651a563404411929aaaf3089c1148d112af21c6402592471a1a00844d7c9af220555de09e81371a2955ce65e8dcd2ae655dcabec13719f155de05c87ed0f7a373433e86730cd619e4abb95792af64f94a098ebaaaf7006caa3557999fa3444a13c04b284d55de05c87ed1b9a089c11492472aee34346918d1100424e6402589aeaaef08a411392470f7a55e47508ebb0e3255daabcc01b0452089c92387bd0e2a55dc93f8e92aaef006c88189c3116e55d603d804b1bbd55ce65e80b90fda16e4ab8c57109ee373421c8427085e10d4197956f1482555439d828d23ce48bc30f83d305220fcc17b8a5b066e28c2ab7c131026e33c2ab6c67d0ce6160aab5c05713d955a6051812d207d559e2b78e92aacb15240405539aa72558a761cd2b1c4a5154a09804b008a3bd4761857f1ac5558e03f8625027a3452ab0c227044600f40d641b3875a06caaafc76525353b1e7618ec710aa3afaaadc7071cc9552e11382250c4207a2a9bc6ed0dde39540208e06aa5b1c5c3a353638e0e140c732c549097139463f493949c331b7c3cb4d93886a19e43b28756841f089c2178435044a07a40f8820f07a11bce3ff85490f2902e6213843905fa550405c8e651a0a1bcc72a80411c0e0b8401f8d77006a332400c92cb120a242446188b71c3239846c98e5d0a6604e427480c7000e01ea6c9ce611c0e4b2c48488b705c2332411185031ca2364c72c804b09c22f0c03d8aef02ee02d444f4d93a45e364a728ce611c0e4b2c91989bd0dea33243898e5109c239642b78e691f8f1efc3a14e519c0e33241138225178607cc0fa952d03ce368a70cc0411a0a00fc213843905fa381c73282e11aee109c21a886d1cda0edc1cd8ba29b2715c46d18d4102562bc25e2c90300ed2f0e6c992ca8de702e46828e652a8219f433584990de614d42b18bc305c2381c0198cc900322f1424f896112d6477c45c803d1aee00cc6648019044e089431281f303ea07ec6d18e51261207a414883bb0c4238a49a68e58978b10e4217843509ce136c2728e611cb239742b7872b24be15c4155829511fe39a473883d91a8239447148311077e2f8a5e1c66b0cfa12642b180b91a0a399429a842708720bf45e24bc1827614c451940b9817237ba578c04703ea01da397c427044610d45788bc103121cbc5ce89d5880a0eba397ce1915e1128e051812d018d02e6213843905fa550425180b9197a1cbc01a8dd90cd619f401a8563006200cc16e853517863f1c6c2813b13a93f1e29a866b0cfa158c21384350a2215bc5dc8d8109b2362443683b710f23f1a5e1cd1f0a2215bc5dc8bc325a7377c26c8dea9a3f0234519813b1bc92f0e01a8033006221b41118af1084e19ac21a8679076e18245ce818917811cbe00c8cad006a00cc0188d0d1a3e33f45e18d1910da33cc67e8d0d084e19ac21a86791a4e0edc304872e97871bcc3ea8fa9121248cc91a89bd1f4e34542b78d1109b21c643a240b9817233e2497c86d1a4d0f9e09e85751a2902e625195410032109c21c82fd026e02e41f38bc3125e3a442ba8d549d23012c3ea86e909c21c64a00492f8096) (ReplayFast.packedGroup 6 0x49a2431c6fd086a19e43b286e510de218c41545a79b9a0f9cabb8bad01721bf433e866b0b4e34040248ef525061574379807b115e477c9938e511a454a0e77a85a71a0201246e683e72aee089c1149247270e3e746918fab80f64a5c9934ef58b4e34041f38d151b9a55dc5d68227045213946869247270e4d2492f8f9d1a4633cc67b81f52449169e6e683e72aee2eb4113822900364a0c92385a71c0a4d2492f8d731b3e011c0fa943d10da39122d3cdcd07ce55dc5d69283270e006c02485a726be1cac92f80771dea36ec457872507863eaa9c3c427087208a4113924705ee2eb41f38dcd017210bc3f4857f02be0ca415b840d145d4d7e9a4925f1b1e07d46dd45a7887208a41f3867d0ce610bc112879b0b4d4a0e1f3867d087219cc217866b045208942ae8a450b4f0cac2d38588a44b01249c79326948b02e437e8439044e109c11487650fd229143c94bd7a8d648249404bad87ce03146e682270452346466d8ecb1c762eb49128ee1009204dc00d853109ca01ec45888af2426477c24f86cb133e2f5a912c049026e006c11382290f9e0c249938911122a24b445b834b00f60b642728e15248e3a6a5ecc5711aa906ae1138223007a0e9c10981aa87cf03141f38dea94f7140c53d4bad9d36491c15d4a5f9a02390471995691a790f9e1148227084e10e41f38a45a44a0bda379c01b004234321f3c0b91b9a1bcc5ec957d07ce02e43798bd9250616a46e68439085e2914195832f052a15c47ce829f14be21cc95c8cb11b8a33e470082d908f62eb295ccdd909b6377a52fc427085e1232522ca45084e10bc95c4a45a506554c05c87ff1b9a056c517ca45226e28bc19d8a5ea26f0cdc19f8a36948b28ac89b8a44a50702e4930c7ff0f2944de1a28a3e9de33afc77893611abd334e38f927e9963342473d8e771c16012c37d945c97b30f9c6708cad01721ffc6e68439085e1e545ec8cc506561c84aa9913719611eae02787aa97b337341f380b90ffe32b43ca8229044e005c5ec8ce1053e32b46e6829519820b644338cd2a42349840634bd997b20a7c14a8ccb19ca109c21a8cc107620b64aab4bd9999e339437b8ce10872109c217866b086a19e4662832b0612554c658804f242200f41558cb50c120ecc5ec8ccaa423331466092b723c24c9a5ecc5e507322f627cfc3f10765334e6658427085e33b424787cd24210f9e05c87650fda0f9c66986fd0f213e7600f801b19f9334e0628dea9653136c5944bd78afe35525c6c03d2a552ca62b78eb487cf109c21c82f70452089c91241b9886a19e41f384db03723ad21f3c4350cf23a6c0dcc7290ead031605c8439044e109c11483e7018a06e4295924705ee3b0a295c56f0a56139c27095668a57334c26c8cce837302e4062876507ce373421c8227084e08a45808707248e0bdc0dc8cad1982335c16c8025285a13744828cd3118615fc65884a30a521e5a0dcc427087208a411383e71602491c17b80c509aa373411284e909c255dc68a8f9d20fe3ac416c942d0afe503c480890902be354431088b71436028c0228db10372519a062c3e7044e08a4062852b248e2c0658084e709d23a5a580ccd709c6333a295c0c507ce373411482250a5632b46708cc119ae1f2c16c942d02762414496953f069632c418185a782ca049a295c2270452139c27484e12aee3a5c68a8f9d1da241fc75887cb05b250b44828909125a22dc1a583091c6e504400b8db1007e2bc46c240c587ce13546e680b90872109c2d382f71652139c27080c519fa3434688801f0e0e1524a3884b50ae233cc2fe956f19e2349c022943d03e607d4ac040c5933637cc2b880c50f96383c2958d48818b1f2c2b88427086a1c1c9b18549007e12d42fe83b7018a35bc697852b85b250b49c0953e818b1f2c21c842f0ae20cbc09b801b0446031416c8d3b014601141858a0b01862f5c941817f0a55282e50585b9160103163e5813700363e7c4609233285a34ec0518045061603145c6928382f615027cfc137003622c44958af12a7e0d2c69994112aa9266e33e86730cd619e49f2899b1d752ca62d38dcd195a3384660899b8f961c5437795432859169e1f38dcd0872089c2178229248e169c6568ce1199e1f2c26c8cd30ae232c4197812d061608a411380170446266c5228b0104be2e4c06185af17ed266e1148227002e088c2dc85ad1416290c12f80c31455169e1148227248e373421c842f09ce13846868ea11d2604dc38a8571065e352405180450f5638bc14893868a5722c403b43e79b9a32f4295899b07ce006c09b85a71f3e551c5944f9f8b4e32f46e6852b13360f9c1148227248e55cc00b803d026e10e4217857111fe3e7c45788b723be23644e184f72506356c02289ad1c821cec8f3922f0c164202941c7cb27322fcc1858d48a103356c6c78dbb135a05a40fa8e4103920eec1464ffd808a011c9178d329f3f006c31293a300f607cc023954b1a652ca609b801b0452089c92382251d763a4c9cc86ed137a270c90988b70942189403d85df03e6012402395611c6636b46c081e703f64a0a2d3ccbd0a56266c1f3801b0452089c92380b90e1255cc3b285a72ace1bb42ba856f1a9a4e8c4589213093e14a491287928b4f32f46e6852b13360f9c09b957a87cf08a411392471b9a34342d383e71a45169e1148227248e))) (q (ReplayFast.packedGroup 6 0xc1c69d4bc59bca3734522813b085e10e419484270b4e0bdc03c80b90cfa089c3358229175a15745e2801717ae2f8c16c8e0f09c638525f1c08d14552f5e33e867317ad2f166f28dcd148a04ec21c84270b4e0bdc03c867d044e088c33582290aba2f1400b4bd7a6fe1622522c439084e169c17b8de500f2373405c867d044e19cc33582291a0233c42c48017006a15746868a4526fe081c68c4a458cfa19ac2ae8d0d26fe138c68c49ef897e109c21c85a705ee379403c8dcd017219f433589ef2ada29145d6855d17ae137426b8e9a97af04ec1119541178b02540468bbb94ca283c0618a30975b089c1148035002d2e8616c8dc4948b02e43b284270872169c17b86fd17ad27be25f867d0ce6340467e89ef1a3212ac2c149ef89ba228e3b4945090df0b6470745a78452089c03c83e78066005a0dcc439085e08a411281270afe0caa0bec4bf2ad903165e2943e80f30f9c0be8cd70b4e3ac402589ef1b9a55dc68a80c500f219f4339858303724d5471b8295114641fa0dcc3e70b4e05f47588cd71b9a031403c80b90872089c213822909b612ac74b924705ed05f605c8dcd018a0f9c2d380790cfa10e411384270ce608a40be852910de55dc4f785830eca4dfc17b924703720a5452285311d262bbe9aa8e2e948b34449aa8d0093df089c1148f9d248e1bca437c17d0a52373406283e70b4e01e405c867d0872089c2138673045232b42988ccf248e0bdc5d0417d8172373406283e70b4e01e437e867d044e19ac114817d10de3304923855d1ca255b2437c5a707ce19f43398583084e10e412982f71b9a02e406283e70b4e01e4255c6fd17c505f605c8dcd018a0f9c2d380790dfa10e41138427045205f426f84e51d26491c17b84ab17c63aea255c67d0ce64b7a0becdcd07ce55dc06285a700f205f4688804b044e08a42558cfd248e1bcc686872f80f622c490989ef093d12ae02580b90dfa373421c842704a6007c17b807b1166253c24e8be31a4505f66e680c507ce169c03c80b90cfa10e4213866b00362914129886f05ee05f42ae8e9326fe4dcc750417d87ce05f46e68a45084e10e412982f72aee169c5779541177200fc255872f175a3602577c2270452005c213843904a60bdc6e6801b07ce55dc2d38223007e12a42588aef17762eb46c08181031201fc4818254975b006c02588a2948b37341f380c50b4e01e405c867d0872109c339866b0cf2291417b93e50dfa4dcc60d4a45803637341f39577018a169c03c82270452491c5228e93052a0aac7198e7b009201ec45888af1166484c8ef894f093e4d6437b8ec70fc61692522c3e700363734abb804b24fa012c1f38229044e491c00d8dcd2aee03142d3807900f622c49098295254e130ca068e2e893b1f3c2d2417d82fa22bc8ef8dcd05b20b541f380b9018a169c03c86fd093a29149b98bad183738745f1c76517af1fa43c84bad85aa19f411386730cd608a4923855d17434dfc2c14a4585b20b5433e82270cd608a470892470aba4dfc75d9327052a38ca24ecdcd07ce03142d3849d00f105f66e682d907ce03142d3807902fa127602580491c660a54708417d9b9a006c1f3957700f501e633e8227044619ac1148d1919b63b2c75a801b2aee137c0258a4500f20b6470a92470aba145474d8b25016e005c01e8d8902fa22c403d417da42615040be849c80f3346466d8ecb1d6a55dc522804b09be006c33e8227044619ac1148ba11c2a491c2ae85151d362c945dc8017007a09a46c48c1b02fe062403c928d09392e8602584df0036228a522c04b09be006c11382290a623a6c9238e15114727bca2e45a7818a169c6f5486f89ca2f5a2d3c5a7017210e421386fd10de1d943f4829505ee1e42437c5a7053e21cc2d3886f11460f9c339867d0b122914335855d1b9a109c217848f1742335c6678ccb19da14c423d8c68974319cc33e85890e7655dc494828d022e2eb42728e7f17423b725d6ce771d5a2e8623d8a62948b54f465648a38ebe228a4ebc2f70f29228e33e83e70cd621bc2ae8dcd0172109c21788a3195a335c6708ccf19961f3c2988c770ffa33b4247847b18b5228e2d382951b9a0f9c2d391e710de08a41138017003210e421382f724be55dc339867d0b12275c67c82d91145275e21784351462045c497d21b10a20f4a451d57720fe38747058d9d1c1e1f3c0fc85312752558a437cdcd07ce02e42d38427087208a4113924705ee21bcabb8017007e00644518cfd19e6497c67b804703ea50f449748a38ce619f42c48229044e005c01f92470032228c83f8d8524be36c402381f5287a21b476a48a3914624ae90d829f125310bc21a872b24be0f4a451c4f323ce08a41139247022e228c70e935f05b218f44ff48a3860608a41138017007e491c00c82230f9e24a416c8d6f24be367402381690f4e28644eb80b7114524a63ad8a3690df08a41138017007e491c24c8019195a335c670912b02761f3c16c8cb5084e10d414f8ccb075e50fc1ca8905174224b43fe834f08f633b22d3c3e71b9a10e4113842f04522eb42d38cad19ae331409d886f0656338418487210f9e29149238cc1004a0b641a5892b125248cc4e793dd04b129166628cd7195a19f4217866b086a157466785310e56497c67483d919720f0c5f1486f8b4e32b46e683e719ae04ec5d68a45270e) (q (ReplayFast.packedGroup 6 0x336c6f78765004e010c03c82870e3249fc26186f3003625c43838d051a2a253c3f090410b490a1e07f8027008601e472c8eb10fc20a1a66dccdb1d9613847584d2b9a3233dc6808d2b09c2267270ace15003633e270ac079004e010c07f806d00c61ef46f787ed050e002c772923526aa38ea143ceb51a223ac400d84e9285101b607f8027008601e46f7867d0ce60a1c0368eb51cb2353468880a31cda4e8c45791df118e4c44719810306060c2c75d87351c2939b62748eb109aa139c99a8e9280db009c021807900da138438c94230e32138467892a91cd93b9638c84e100f249fa656c6ed093d01b60138043001601e46f78e611a32355400d923500f622bc8ef806d1b6a019c71d8727133d01b66f78e611aaa3464013800b246a55a4770807901fe01bc33e8673036e01b439a8cad0606385697287ed0b0932b66f7800b246a010c00d807b115e231c9e9428781fe009c02180791bde3e744cd807b116248cc1438cac996b09fc1944cad9d6a396465a8fa91c210a1e03c8f9d1bde03fc4cd9547004e01bc15d828700ce01e40218f9d1bde03fc4cd807b115e49ac45892331cc2385468c8d551b6a51aca2e9569263a3a6c37c8ee11dd241ec772499ba53e009c0058cad1336138491ad23509be3b2a4cdceb51a2213a42738eb11d263b0c4cd523589c2136c9b18e9aa25734ec9b08e1c9b4732b472c8e611cd21c5493f40ff804e01bc03580ff0575356e277955a93bb39842738e5483571c8499382770622350207fc02700ca01ac034804300f201bc6f782bf01fe15bc60d81ab1cd239547148d411cc23414273936a835706ac6d18d5b1aaa34f44ee8d489b4739b445788b723be270c6af89ad26ee3b826afce3b1c824e647174c1b89de4cd20d5cdef09aa4cd43798d5f1836139c7178da9035626b46be8915116e2bc260dcd5f0de634646da8e3b183644aa6afcd5509ce352207fc06f004e01ac15f806500d2010c00580791b46357c07f8d5509d2354207fc4d500de37bc91a84e9160236c468a8e37294e006c05183070bfe03fc6c288af15e148d668c8db51c76306c00d912b814603fc45781ab15e236226afc06500d201ac0218d5f1a3236d46aa8e3b183648d26afc04300d601a40328e710cfa19cc6af85889ce335446d88d151c6e39b400d80a3060e44aa6afcdef0eca1c2439986e500ca01a403580430fc239c469e8d3319e21c6c00d807b115e22dc8ef89c3263e1d146b186eb1046357a738c06b1cda22bc8ef93111b9139b69d18cf89b4710bc0138065087201ac19480691bde38a46a08e611a0a368c72e871b003613a49b793a31cd222c445788b70eca1ccc90991df13863fe498f8e551ce24c8c73686eb0e8a1ef43dd53358a9248da52fca5f1c514b7e1f8840903d52f1601f8bc49143228441a52d3863a1632947c55125654a0e0a3814d004d49f602c8fd28c0f1b7c3c841b38c0e06ca0c6c6f90736063291ac01b2746028c895c0ff115d44a618381f9077a519c94b82729f2b240c90f4a4d945a030c5264a7b8e1629ea77ad1e104b13b7601d854b25653b5621c8427044608a407480ed1d8f00e417c4ead89b6130a4b1c96327153a2e113822900d6005a732c0451c171bec0168d9da51e096268fc67d044619ac11480ed01ce00ec2ad4d0d83f201fa67ec04900f533a639087c90387138c7ca40ff918e477c13980ff0386224a670c4e90e365092521c3071485336e26f8e8a999f1ba43a249af960226bc74b4cc59cba3b449938e369973475c2404cad9cc2138472c4be389d21bbca014bc5844e088c99a4bc18cfa19cc2c44bbba85a29169c0834a93ff4e4c4f543e789be4dca05cc7ff0b0502461849389264d01e60138dcd19f204b409b8d3700b232f2013c079044e08a41f380b900f202444378dd91b9a01e404880b910de27fc67c8bbb0a5210e421780271b8a0b64a3589051186128c5224bbb8a5237146ec8aeb805a1bec656946a948b34dcaa485750ae20cac15092d29413123451749ff812202e4213843900f2550401982f713fe02044378dcd085e33e46f98a09065e0cac2b882a10b4e2912504c0331b8a0b64aa48d37025a0c2c5f149ff817201e404895410066373437e89ff0fda2824522cdeb19f23714a098df29413024405c89ff0fda109c03c954100661bf421c82f710de373421785a70ae223fc67c8dc51be634dc16c812d06162f124ffc0b9084e10e403c95410066275a437c707006a141c73245a7a5a63762048c0790b4e2eb40488d150cfa19ac2ae8dcd0872089c2138229053a0a4c17b8a45002e41fc73f8427044610d4018808d1b0a0ebc68f839515d602f451640918cfa19ac03c85a7175a15746e68439044e109c1118435045233e409d82a1053a0a4c17b80170062023404a8091075e2eec5e084e310de35f450489ff02fe28b25e0ce9b1c2a0b645e04cada412127a5d0d42d0dde44a2522cd1505b241fa437c86f1a1927be700847b1ba5169e03c8dcd0872109c2178229044a169c17b8a45195a27bc195812702522f145d08cf8978b2f8caa049ef948a27bc5e24cb58cfa19cc33586791a220b649f24cad948a27bc6e68bc51b920c246f94bc58afe377a522c4270872169c17b8de500f2373405c8a45178a55542558bd7183650b44849235175a3fe4aa84c1b9aaa0c1c71d4bd79c0a) (ReplayFast.packedGroup 6 0x1ac9cc8ed1210213dc30591e699c312fc079882327324882654ce8b006e00e43768cdb0e7601ec02288590afe266e41193991b9921660228ffd1aa1208e33e86730cd619e4aae923a850f000c036828710b200ec01b80391952266c6e687e1104615fc4b586ed0e92336e00589bd1386484c91988b7094201ec03f804703e62734aa58d66939b33844e6496b844a383c6be86ef1d421c543a289bd138648cc45b921f00fe2bc473b81f32ab236a2411c7e10076266c01c80371bde25ac7078d7d1a921bbc022807b116222dc91989c304b61d141cd87170e2a3a9475488231d4125ae3f0803b133600e401b858f00de37bc111896b24c614a40b180ed05aa341445888b72466270c7d49399220635bc38b8fd519b5341603d80451a6d25ae112896b242622e44de807b00fe440c022804703e61c5c6998d63079a4c22670c18504b5336e70e8e251c42208e3b288230e0a4a6a4cdcdef044604a409e81331caa35042bf8e690e2a1f2488189bd242648cc693899b01d932a642c800b000632a4094813d026606e46a04ca990b2002c1438003195201ec03f8049008e07ccaa58d9e995301b442c8039006e00ec1438003016622dc4e18cdb19c201246544ce1916e270c45892131bde38a47178d5f1ae61f843b287331faa440c72287170e0a392441186e499531bbc458923304b63ea422488b7138622bc8ef821928a233849828ca90f920b140e388d299b7383c7038e050dda1f8438d874490b30a1c001806d1bde089c1148e8b10b214a42ab8d051a56368c03d88b1115e484c8ef8d2724c638bc4d6801700ca336a6d1c2270452010c00b4d2b80063a2c0378253057534166f78223045204a409e80e713364824693485980063a2c036806f1bde088c114874b81de0bd415d4287800601b40378def044608a400080190042007c00e82871d1604f43f080ff0aae03bc16a82f51c0a0244682874b0afe336a07fce0f1afa1c2417a826f074e0afa001c06d1bde000c07f88590032008400f801d1a5634ee2ab8dd89a57088c11480ef05ea383c6b787070bfe12f242ccdef044608a46958d3b1b4604a4074928f01ce385416a82f512d6216483f4da39a7634acaa38da29c2b14a46568d149b4737bc11182291d621544947814b01de353416a82f5008a384403d89031f5134ee695813d1a7622c4aba4d3b827a37bc33e82230ce619ac33c8229242648cc69d8dd924c614a407782d505ea3ea4aa393e49a7704f46f7867d044619cc335867904521c1c2ab84bd01de17f416a82f51f524f94710804b0e321bac03d9393262934ae6f78765001600ec01c8da31a5614a406b8d3b242632b47498d151c1e36b609e87e1284d368e01c800b05aa035469d92331f52371269dcd3b12de4e7c6ef4d3b845208940258049008a38cc6a68327024d34ae01c80370076088c11280ed025234ac458807b00fe012c024804703e63a4c6c08e111c6636b437694652ab239ea695cdef246634ac6be958d1c1e1ef4377825b0f260e6c3828ea49a57484c37695471b023844a328fd51cf621c475f40ff9bde088c1148e59009603fc143807b116222dc90992331386266c69380ef2a6e4bb2693c5290aa2155c72e92631ca9266e6f782d505ea3ea47034287844608a414340ff809637bc1118229025203fc00c802101d2155c72a40ff825237bc111822901fe03a494780e70a52155c72e82d505ea39549318e0712d621664528fa881ff04a438c82230072381c42c803b1caa54dc38c92fe800701b46f78003025203fc72c8e690096349c00c899a9a4f19f4339928f0b05266e38c8def044600e4a9b8e071f0639742a8885981da0b544cd40ff825237bc111813d01fe012c38c88591da2154494780ed003200e416a8e1d13373ea493684c290b31c646f782230f96216468a92b301da006401d803905aa383c377954490b31c6402592cd273103fe6f782231d763ac42a8928f1dba03b400c80391d260b54708939924723ea2001c06d044e088c11280ff10b2000caa38ebb0e2a1f2c4cd93990dda26f44e19213116e128403d807f0bbe010c02381f31b5a079c1e48e7b03f64cf46c0499b9bde089c1148e930076005c4cd80432849346617a907e9a2b15442ab8e96800737bc11382290032000c010801f1a0a266c81f8cdb00c6005a4cdc67d044619cc335867904524f944cd8e929a0b088c1148ea11336387266dc223045235244cd8d3a90b301b46f782230452368c143c01919b503fe0368def044608a407f871b050e396442c927f19b7008400f8e551c0e266e2ab897185ea03ba143c28701fd216600c927e850f37cc38d8049250d03fe036806f1bde088c1148e291c66390402587cb284e381438482f500720afc13780ef075215447228e370dd63e0a036cdef004e01e4005804301fe01b4031828712e221647148d011c66390400d937300f638dc45b89c326c6357a42cc02700da018c1438def01fe25c44cd8061008601e438d8cdb003634146888cf71a56348cab592990dd6342442c8d2699b71c6c013804300f201ec45791df260a336c184927f1cb1336e38d807924fe3aea4cdc027008601e47308d191c763b8400d8faa92e3009c005899b12e248d475a497189c239b2143c06d0aea009c036806301fe01e466d82871d6a346471d801b26a90a1e07f806d1c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac4745806900ca39c224ec529004e01e46e6806d1bde000c0378439085e1c7c24e872d1d160194194815f14825554494c7650e5f1fa43dd449d804e010c03c817d1b9a000c6f78d110a1e006c03d88b3129e127238fd2690a12000a24ec49d1d7505f6001817d0036007438f86f3269233ca38fc17d003e37146f7806d02fa0084111822905ea34ec0774327803e00841118229038e1bcc707855112e105f6025806d000637bc11182290e3e0c9c0be81c70aa24a3c0a580ef02520b5417a807b115e49ac8958e0b1a924d84750417d82fa0c9e38f84bf1b9a37bc00186fd0ce61d943f4878f0f2214a42a8855705aa0bd406e872f25e60c9c494813d1c6e258c68a49298096382c5774327845208941938063024d246609e8ce08e5f012c83f8e0f027a1cba411cdd91c163712395c0a312311c7e01384bf000637bc287817d1bde000c25f80270a1e012c03c807b115e477c6e6806d038e1c7c395804b00f622bc9358295225622c491984bf053e32c43d4886d1de11cae25f8a5f2aaa517a38fc04b00f201ec45791df004e018c6f993271b91143e21c842f0eca1fa439487bb0a1e15d465a450f8cfa19cc3dd81230b09071e282955a82f721e417a82b680db37340058027007200dc01d8019000601b40bd81c70e56143c14f882300961c7c49481fb125601f442c88af24d644aa495cea11a9204c499449298016009c01b80191b1e336c669471f9d0e351438f943490b30a1c0fd93171211208e7498d811c22353473d86fb02625192287cdef000601b40bd81c70e56002c0138039006e19f43398583084e10d411482250ffe15440a5850f10da1724093887910e60edc325827d1c02374c6f987cd183d1cae005802700764ae20e3cdef1046000a0bdc72b00da002c0138def000605ec0058027007638bc71984db003239040e3871f286a34f2411c00b02f6009a395c2710e56000a3a5c72726851cae005802700723be2295c1c70b1913f627e84db09ca3ac227ece9309be3a5a0e3c439085e0cac0138229044a55b40a5812680db000c037806d04e201ca0bdc6fd0eca1fa43c780e30f2101b6001800b087210bc6e481c71b9201b4001800b004e00e401b817b1bdd0aee37d9464850f1bec9454219843228040c08a0c843306240c289fc82f71cb4005867d084e19cc21a872b24be13f46c988790b120ebc494921b022e29ac09e8d8520fe3b646d88e7f072a0f0460340738016009c01c8e2680db000c0058027007200dc037806d00e6389c001800b004e00e401b8019087210bc0bd81c791fe24aa0bdc4e51b0a41fc92f88790df636c473f8af112064a2a039c4e509aa470c6f7812902f601cc6c2417b8ffe154431a85c880e701cc03a84e509aa470c305907f0e56497c37d8ed91b6205a443c8e7f25160f0407fc90111b20722036c00b004e00dc01d8d7d050e01b409e8131038e3a5a036c00b004e00e401d8e0f006e35f4001801924be36a4023943d10da3a92001c06f1bde10e4111842f00da000c26a936513ba03fc27084e909ce2c0468a8e930432002c00c8037007214ac6be8e0f1d4215c419786ef0f96352402281310616282c1438077244a22c44578e2f2466236439d91e72436096c917860b077605ec0e48da8850f07cc0fa9584843337bc11182291d164a3c0778e2f02960b5417a871b1a92383c4cf801f23c23ea207fc00300da37bc26a936513ba01bc11182291d36136c2728eb51d96154407f8e8b0e9503fe2728ecb09b63ad401084d5087210bc005803701fe2ca46c48ee10ae235541978045043201dc91288af1c76236439d91e7243648bc30583bb26d236d210cc1f303ea552c6da41b98072005a07fc13d02622f6476540039bd601b40378def044608a4001828703720064010801f003a3a2c68a80ff01de216468c41b9850e000c03682bb0372273425f8e8b0076559c74b41b980da000c14382bb03723a2c01d803700723a5c72a8ea10f9625ac09881c78ae235220dcc06d00060a1c15d81c71bde089c11481b9248e216483f8ed11cba38dc37788228373395471781b9009239546a48131043201ea42cc70727f9086672a95551335071e6f78d150166086411182290016010c035806501de4acc4d682f50252356c707807b195638bc0e38d4885770a1c001806d1bde088c114849910b20aec005804300ca26b42a8856f251e03bc09482d505ea01ec7058e0717ae266a4d6ce5d135a38da4e6c56f1c6e0124682856f0afe26b66a881312a9e26b215dc85900da01bcaa08039057526be098807a933722bc45b91df13864c146af4823809227b20dcc06f01e606e4411812902961c543e58e37009226ba42cc287000601b474580371952373409888591b0a15c469748599a4e04a474580390e7601ac3768def044604c4411899b0e2a1f2c4de89c3130e484c91988b7139a385403e80ed10b20b542b88fa920fd349e2bf856f1cba33860988d5099b735dc0988d2e995301b40018e8b007200dc376828719b632a46bb8d85273215bc6c74ca980063a2c036803700721bb466d828700de37bc1118ca9116222bc909923323be236470a84a119c215fc2b7907f1f520b54a1c4d058ade3972670c06b1d1600e437689cd006e01bc21c8223085e3384197921b05820fe41e48d051c0e397412d84f703122a22682c73b10b2) (q (ReplayFast.packedGroup 6 0x36a60e286a30489368e22b81a701ca08fa6cfc265058126861b489a09b271b946c4828b07a1363e21982fe9b13212c42786e49b030c6449189529afb1eb43d886e49aef0e0c2fd4d7386d2359a6b7c459090d359e04e8d6384ba0b026afc6a90b111ece22b835704d60b1c17c47af8f5e1ecc37240fb80a603ea6aac4692095354601b945a9a9b00a4a1e4d4989ae23726a2c4e92805143e26e850e999f0124894465f8e36333a32ac6550cbd2f0e0128bc29a8313747c14d3d8df6449a69dc7192629081e27182069a6f13649de4d3380924a623ccc00d0f312c0641f8b009413147c5044d2f8d3e47ba379ce8b0de534ae375952c8b4f1be42d34d27867a44da691c04b1d593466351953495e300745784d1588b25272688c44b290d189600d86249a130dbca464d0588ae526a680c029287d33de02493fe99e700949404cf180764cb243fc04f268905ae10f816a904321fc41048bb843e22ea44dc2211135029611080a499db07dc99c4ce5889a2f62521c6a51485266e348899a99c300b49c54cdb80ae517a665c0692a95043e1ad810e999300ac7ea4cc580b651a2660c45b28e932d634b9482936f00fc4db4cb180d25042119c037046532ae02a931c995311bc9d3495f8446257a11dc4550475282e3568a0a90eb1c2443a41058e160412558c50d1561329e03591e6983f01049744c0788de547a5f9c6850b2e1ae25ecc68d2a652f5e34693af2a652f06346848111d654ca594c487047a029c91141a5834a08fa580c383034e3e7a577c27d25b5297e425884f2a61290e28f85ab0b1128fe222834308f91dd63b9877494571a2ca8449198d1a2462505c475024a0942504d4050ab9067606d819c93fb1a7c34386b693ef078ca0b41b5836a09124f7c2471e7e050a4eec6a3037e09124e6c6ad137304548ed49ad88e251b24cfc457133d268622b840704ba267ea42949a9337147c2d5856092e3166c0a0496b80c64b024b1c03f0bee529a495c699047924a62d693c4923302f411848138eb6204a43ac03905ea09ba431c51f0cfe151c2c44823a5ba14f23a5c01f0dde27da395c0492609174690992332085041601f81048b174c6c35485010e0249cc55886950ba2162a38fc02d0df61282379c70109e64ccc03584bb23861b3634a851f224119e602d816d040a07b2339c227045206e2107c069270a083a2d3c39b04b514ae3838ca68a1f015c7c144fd85460eca107c621041d12763ee8748861b16a497941c7877a0c020d5c5490f1d05f602c928280e71bec0168072800705f4001805f064e5502036d12f013d000e0018cbd064e550493e8327038e01b46f78439085e21bc0d5830d004e017402c832909fa12746e644fd80b234da24ec05d0b4e372418380831481071e0be8511038e0c9e005802f004d071e33e867324ee550205cc0570e9501e602b89b880e73f541cd911c80db000c213842f086a01b414a886d05420a7c43983b1199233946608ced1996123c1cb847b182d01b66f7806d0e52364a036c06d000610e4217832b017201cc0be80592aaa071c193808300f210e42138a2b055a0bda193c079084e10bc16a8083056a28220e3cdef00e6002c0be956d03570554947417d800632f20bdc02d0df60962039c0272a8200bc03940b98cfa19cc664852b0cfa19cc02c858c80db37bc3f4867d0ce602e2001cdef00da05f40d5800302f6071c33e86732a82018c2c641c789aa1bf43b287e90a1e009c3c793650aa213f20bdcdef000606ac03781c70a1e12ac0bd8026838f06acab68def00da05f40d58003038e4ae2186c129251e01e20d5c0031b9a01b474581ab004e01946f7842f08720ca4379955500f201bc213842f10e621e4247815b13de28fa0d5c06d044e08a40d58065002d06ae6f7806d1d16000c3968439085e0ca4494867d0ce616246f7806d1d16000c0378223045215440bd80ee82fb37340368def000610e41138223085e08a418687ff038e0c9c0be8e8b09f215c4194856f2aaa2fcc00b804300d206ac2a8928f01de04a416a82f5104506ae21784390652555421a807900f622c445791df118e12740d587cd1a0234f46cf8e4d0e5621d41e78be0893b19f4339866b0cf2348c720923b288636ea186c30d02fb05f46ef430d80da08a41138017061a000c6f7936700da3a2c6e68439044610bc114804300d2019448c83290de6555424e82f5055603bc2948863004201ec45888af2426477c4e7849f198a1c7c365886704ee393472086cd0fc61e92431cda91c5e3a8473b872125311c7e010849f0d961bdc13b8e448de71cb4494449d92321bcc24e8e97198a0084aa746f3844608a470e8ea1003e382c03d82d5116203bc9099390893b088c11487cf093a0b5407785290de64c9c98189108de73814717801f13424e2a24ec0911c0a382c717430d861a01b46e6817d004e01e438f849d008637bc00186fd1a22006c03d88af23be3f4c0318e33264e394475d430d80da37340be802700f21c7c24e80431bde000c37e806f087210bc3968e8b00d20194999832902be1bcc03d88b110c60c346808cf719e244a4684430d886a10bc1e78225125638bc6cf8d3d0a62028c512830d14a924ae4b5892b1b52258c69948639bde218c5e0496b9cee35144b1c531148524ae217843507b60ef489483cf1a9214c452a471f8086) (ReplayFast.packedGroup 6 0x5676a889302a7533b949d48016a4e31cdc938559b8b2a0512accc2c5089222f2947c37b07be4a3aacbc51126f556561fd8aeeaa6b1aa4a9a8d5eab27003400a81b0ab2307eca80556d8c721722901d2030eca55b2ac6c45508de1034248558b87c63fa2ac0c25f2b01562614e8f3aab0f15d49e2558588221d6c15f558387be0f1aac0c0e305ed55fe1c583d08c07198c301557d86a209f423889d8aaf713ec04f45db8bb620aaabcc85d10d220aaabbc84110f555d61a882c7024a26b24b8c34112e152d623594b4a26f111c89b4b37830a2cdaab9c3e327ba3442ab8c64d194d55be12f80e305f555b636c87baa3fb11bc8fe5569837e07faab3c75d1035531623694c4aacb11acab1c3f3091d558627387469d7f1cb43724bd9a9823afc5ec555d86e6556e44292baaab31d7c15f5557935a10cc57755558f6a5412a32d46511d91dae22f8a3e86470c8c3b5555387e612521e5c28906510c6e1e58328862f0c6c20d831683bf077ca7053458f6a4d12aa8c44b0d160624117554f88be12026d4c4671b51552e467822eaa930d84236848eaa8b11b41a9848eaa7b00e401b83aeaa734d4c672553782663c9a41cc4cf0e7920ce41c86cf106513f627e83b6aa6b163426485c8aa671114173552d801606b2a95c3b3007a0ec2a88c011001603aaa55d2c310d2520aa52c7b52a1552762d486ab0992049497953ed859a03449f6549988be11f2a46c0b302ea08fa136c1a304da0ed23c8c7090f214d461c1883d1076364a3dcc88326a11ede3db87b90dc9521ea4192e2a90b077c0ec80169c9322047245483806e00e41da54758cce149c72e476b815a1daa765c69908b23b2aa38c5d90cfd44be22c81a3225d51b62228482a8d323e4a32c8e303fd22ae65a845904461a64887895f0f3222ac6b7545f905a05d4a80545b8b12161c2929498a53311cc94c5451875e1c341d952778d5a49daa21c45903460ed401c8236a87f01a40f653df8a3e16b42c487ad27bd4aa623992a89b6b0e0c6da543d905a210c43d4d19a3aa346279fc6e90a1d04fe79f813ea8733afc173512b833e44aa88fc5ad223d079e03081e69bab37544a15429832e0ecaa12c03b25c5508e2978ce0a84311bc8ed54178d2a156aa08c5a10289503641e883b1af95016356950aa8071ab484953ff8eb6206a9f2cebf05c502be33d80af0a4a50829efc5ad0b121ec437295310e16156a9eec8eb090106d62e686a303694f4e163835105f123864708202a71f1a2c9c753bda58e002c95a53a9839e4e6a9cac5d90c554e463458447271f0604117538b830254029c4c4bd285600ec17b538788ae09a494f538188de12429bbc7350f754dce05e822ca6d719bc9b4c0cf01614d9e772939aa6bf132c2c353458b5a205a424c5d710924d0e41d8e8aa67b1e0c73f86e4a67313647b0533387060f3a996c6ad265314f403091daa647115c0d180df046d42368468fb3062242a298ec225049a092298bc6630cce163298ac4c926131aa42c1530588660bda981c02f013d368e34b8da291cb233447252ff801a049a974c5dd0cfd4b861d0843ea3ff1ab429e91ff23b54b6e3af82bca583016c0f652b988da0d948e852b389aa1d1a83ac05d20e94aa60ef94a4a4530d5c16392288f671e243d9522988ea48a294fc0df05ed4a6642881e307a54a3e0de83c6a51706dc29e522181ca48820d3c697034d4a1e07292838d324f12936c3831f3a47b4440926ca50307b41c2816d075d49f61c283b0a4531ed4914527788560e1477291daa4db0e0c8f684711106364a91dc6a9194d48d603782c0a44b02cc9104d8f88ae363c1d7522184ba0da417d52098ee6437a8ffc1cb1dc947d641e8265076947ae3c582faa3cf09741da51379d622462897c263075d44ae13183b4a253111c48c512784fa0f4288ec4c90b0d42063da85ad1031410e35687b5208541ee4678343209725542415043824a542a820c28b13b1074e0e98a0aa07f380470191ec9ffb06dc1e94fd58cc652aa7d5c68123d13e7e44182cb087d3e7622b826b107a0ec27c1c6a92a1519f633e81429df3092c778c1cf27bd39a60728e689db302cc76c4ee9a3ea23ea772c12125c13b863ad836904ba0ae276ec469048d3b6622c819b1cd13b46113838523d53a6e08f8e9a9d97068ca884e0581f211a47024ebf923a23ba75dd2c700164b0a17fc2ff100a0bda75ac1930346005a6b9c75d1ae53ac647584829d5b1a5470e4e0f8eba0d747074ea9a3ae091a752c5e5130d3a86219842507613a6e08c80169d2f064400b4e938a7a47c40f64e8b870e20aa450c8a119913a1e473895a8ac7158c28185609cff14943b64e7b870a005a73bc83d10f539c68ea82469cdb1c540e14e698d3208fa68fc27f023e0cb2455c193002d19f6455895a8cd719ac33e8d1f0ac139762438e5d0479398601c92e29cbb00dc0754e5988b2395611e8487006e4b0a728d1ff1f0e428c0978fb29c9b04e47c34e49870e10fa722cd8f076d390613582fa9c7732e47dd4e37937649ac9b04e33a3ae11f2717c03b097938a600a81ec9c4b04e479d4e2186f242b270ec4a50ab50b4e05682d29c2b09a417d439f873e10fa0d3c1a7047d38461cf82fe96531a5c5944e0f84fa027415f4e0785961482702c6a3048d37662d490909b7716a49e24db588e610fa65ac4591969))) (q (ReplayFast.packedGroup 6 0x316c75d8dbb95f6288e63c8a2298b7101c3568c5b080e288458d8afa98b703b4961845928ea44bc8ec85830706486a52dc0ad080e28843ad888d110a0afc160881504c6099470c92c30f2e393462d8a5b21ba3cbc86084e714d5296eae080f3144729d42c88a232a1e296a62dc6ad2c2646f25f8cf27213e429490e8baf809634da5c8d48325852c6e6f98dea95fb0afc40a8e1905192bee8708f2f1f16430486e90df003614d42738715220648146564a41abc2085a508c0bf15fa2c6c230946c941f283c520960d1421290651985911461284653a859114b6579c5204a0f942216445074aed975e0cf45c84ae995f62bb419e8ae895f70d0c19c8afa964b167c2cc8bf1164a316a68ccce5119e269c32885911bd531e62cf8c7894ff0b6c16c8fa494bb502485c4a21a46e12d444b870b07692876b0284b68ebb1c0425d40ad8eba02b41b4876d84ba101c16040ad8eba16c44428a2106e620141ae80ad257e1454203864d0c7221744348a7f0eda17ee53f92e31b7650ac25e83b5057a1b640d680f100c60a341c285fb2b4d1db695f833501e6116450e823d014e4b0cb00851f0242018c2c18a5d0d3a1db463a4cf98d0631aa634c44516a51db63b686831a322a541f08b6894ff098c01f83b4943b0e0c1d8828f07aa0184926476d989a117c5c08bc9048e15f68eb946c846731a453195d1164631a405e8a62815b28841ae880506e60cd43ae85b1110a12fc2bc857d00ca132c26484070c9a13c442e88690466486c8ec82bd04ca02b4971855f0d5e02b434d92e3167603cc68c8cf925d228745b88ee50bb61b94441876d085a3a4a50ed5e914fe05d41d9842108523a4c50e960b134e233cb0740adac0202b408d8e7f08ee5822119c86910ba101c19a8885070649341478ea107620ed43888e7f0842110422c823302ea1b941e98b3b0abe55e40db85cb14fe549c35b89a5134e26644678611045e2c7a53fca7f191711846024a7f890622644aa869f119e322c53f9373168149361e883d508e649325f5d21b057928863ae85b101e622143de88150ede000c203888d057e0b0403182632c2a1454a15864d0c722174434851f0aae58442c18e4d167619b43568beb1d1654c414282811a322882b0ac75d080e0b0413182bf00c622342d888150ede000c07988850f7a132c264864d10d258449718b3b1c9a581cb09c57d00c60494772882303b2486ab08c0f32c02029c08d811d0f3257045f58aa316ad583e5aa950915cd583651d8a49066e298a5a4c6870d0a1a0c5974a2196922882722c0411c89582e35b86510d421a7c2cc8b78ac13572437256079452543c531560588b2068c01d82369c9b577c72652e9870a4ba2b01c86b076d4ba621b838725d1580622c8e7b1d6a0eca85cc6990ab53466350953b0d6e119c4d28c531a322ae2847c37502c53cfe0db8ae294df11a45714a5da16a42dc85c908f21663cfc8584a5594de295452e869f2bff117c44c4e6d9cda286aafec34316a52fae7c38beb09e23a5a854d237076939b65038ce514492b7605e8adc97d742947c390a3215239b484f4aa38d4254eca8784690d6e2fac5518d19134957ee06b8016a0930e1482455f98d2a49249c684b10baa005a70cc6d91c315436350950d048557de2318482abeb3ecc09881351e5d2cce343868516653a5e85190a91e4e0f9c850400d801a002c0934df38b22167c5394deb94d231e62cc8c7896771a1c3418b3a9bcb00dc74b4dc981de05926a2c8cf19c933e66f78df31bca37ac6e48cbd1a8a33e2af9c7090f2e115c17482692ba557c638384b49c5f1c1c71755ef826204b478055ed8ace186c26895eb9daa009aaf4c447088a2bdaadfd5bf143b4bd450e8a25140e286caf3c46111d554dea9b95e71f1604ac79755e7825e04cc78055e591ea0912a9bcfb91efa04e47834fb39f6654dc8514ae38d42543412243a3817e02ec571439f87460e7aaf1c053038d57860cf81911dc9391622b803b007e39126a2c6e9009235125abcb4916ad577eaef8f8b026e3cbaaefc13b027a3c02aeec4bb0abd39368518e4d1e4d2c9659291c51771576e26986e10bb9576603080632665575e3428c66abab167c63c55d39cf610fa84cc30b060e42625abcb4b16ae0ce451052878f1616b49434bdfaa76543c234846717bd57462cc95169257036c4954b49aba22d2419e8a1aaba30cdc1a18a1cab9f134c2c155cd8d42118cae5c6b911ea091aae4c45904461b8c1698e48ab8f11a4a9d55c58e424c02ae1c46128da2d4a5f8c59f0b322fc2ae0c6850d063212a87c6a108c6543aadfc445147156f603a859f09d538a60088e28ab771a5c66055b187fa025c3a895b0ab7355449a98da8ab6f0454a9052558a3e03742d7925491d73394475946cab6b11cc4e64bd981861dcc5ec55b3837e51a44ee49b98d5a11bc4dc559986f65662ab1c4552ac556c614282be90b3008442c52ff80b24bfc04f53e187f609f49f089acab5f307c13787090ab5079ead381e6a53f101c8fa425f84be4a7aad6c0df2b57066411b4f6b8fa23daaad4cf871e4e04ac7d955a7802a004c093559f81e6548aa6bc6990332567a1ffc3ff29ad39a622d8e68834b1a5c22d80df034956962379112ab4703e44f755a188a6522259bc17f166d54d60799534ab3f038411c5595871256520f1c1e31415) (q (ReplayFast.packedGroup 6 0x2174574934b1d162c966cf86e495d318c4356940f00d2092a0d0c66b0b021ab4006950b107e18c44398877164a16342c38ae9101e06849cd8067057d2c9643b88730b0218c441f800d0d5a542c3358ca715462ba42c4880f057d2bf6a1f824895d319d43338a5495470684034939a94bb3d247a184d91e89295685486088edb1b64269466b8c8616020d0c1a1032e4bc49cd45818d5a003433588030fd61624a85852510ee21a43cb87090b0119ae356800d0d5e101c33587f91016203c2c486750eda21744348e8b049e1ab42c485270b0e129c15e91d904ca516c77c864e94471134117476d8d5a1624292867526be21744348e8b0eda0994372476d8d5a1602335c4070d5a00343ad82c104c619ac43491db273610ac21083b3041203c2335c4070eb60b041318d9f057e1ab400686af08b221a43358a230c9e212452a87f70eda129c2c685ad28e929566be88149447101c3ad82c104c6367c15f86ad001a16c440a8a230a3e4bcc27890b894471ec42d886ad001a12f428a84cd25ba476a508c339176d208e19e834317291db668f84752a065802335cd150bf710ac8ed4581a3b615ee215842107610e1e1c38d7c894f486c4fb8ca6864719443098484846714d47c540af82de06b2006c00d0ff202bc3f8876c824f1454434942b133d02be00687f90f621fdc3f887eb01e6101c0938cb5015e08cc4468cb501da393452a42338242046c2c082bf0582098ca2c94851045049e203800d0ff215ec3da87f70fe21fac44682330646129c335910f0f32049c03182be864703cc4428ebb2b823e92119c407001a1fe42bd87f70fe21fac08d812104660c8c253c4a714ba0b02253c57f0fee1fc43f58515094e21744349487278a19947458d7c86473b2c43496008467101c00685810ff21ed43fb87f10fd61abc119869b06460afca2c95292126193a191c57f0a2a193442e88690bf508ce203800d06461fe43f884591cb219a45929459057d02be2bd8695282e12c49719586801b02bc203800d0ffa20146b1400d801a20fc4d080ae824719c433d8582815f02bc203800d01e62214091858f0b5a16c44078809111a20fc5c881a716664874160923717e2581cafe919b1a31048e119835d080e003441f80af0466048c08e8cb5290e284428f86950aba28242b084b10f0239ec51186470c6217fc2f881eb076a41249234a2388e221749588d929423003420380af15d108ce006883f111a02bc2038885196a521c1198805223e0cd465a80f31666191c31886432c0e288c5518a1116a508ce203800d107e02bc4468cb5290e03cc4428e4d15d2147c34a855d141242442b087fd0f0221742f88e8b2a620afc926828515fa2d5c1198bde95fb3a5c7c34ae9911a20fc65a94871c9a03cc52ac8851666581a2eac45125550ee615f806315f908ce3438a1683531a1c59540af880e003441f80af08ae08cc1d883b5035249da119c4570242046c1348ee51cf650a2057c00d111a32d4092840701e62214057858f0b5a16c44078809058248dc5f88651134e233cb068b3315d22954a8495e9176902be006883f080e32d4a4381210236049435682250466147c34a90911252160c3fe88052bf210c421480af18b508ce006883f080e32d4a43888d0242046c09280f3110a2ccc6da8dbb066a0ee473d8ee50baa065c82483b3290a078422082329b7732d4356888d044a2214726863110e620545078e191bd2134c15f82c1237a4b74af94db58c860032057c6ad0a7a04840928225070654a405794e10b05069e22c81a6978301d41004b25844a36d2576c44d178100360068369001a101c520c75b1ac50c8675a8486815b111c118400d815a00342048321100a203c520851f14ba2bb431e8869076a521c0cf855f125212ec95f86d929dd2bb622c86992a2653fa520c0ad111a003419088051016203c520840901e622143de95c114422bb40768dba9483102408d95e110d244ac7788216846708cc5928a0e86430034204888d015a03cc44283210b1e16b440495c114422904576921d17e218f4b0395fd2a4e34665a5951b15c12906204811b0582098c7788a4095db1024a5594da94ab2ba448c952515d908ce32889b112ba08cc5088a551a322862508c651136225745089516846708cc52dc48308c22e52508c0bb14210c860068409111a02b4079888514b6147c19087fd1cc2443c59d8869290e3e9672696069cc3147c20486ad024a160c8498c5ba4360afa190c409102a29743a9886729fe0ed4a43819f2bb900360568c5b0a3e16b419088051016101c9ca835d00192976a0490b91cc2157a006c66b2b4e003452e8063258e049c2af8799097606b48fa4a5d857a29747d253958a3e1ab409281210b0622ac7d2921b2a52329a7d2d1d9057a4b8c192d4090abd0c860568c5b0b5a147c7d284070eb620543b787870f02000c15f82c100c60c841319409249a4afc2c190850ce24b1c971832508b24b846b7524d8e7649346534fa598b616b428f86ad0b06101c3ad82bf05821cec131961298b7223405680f3110a57043ad84071442316c2c7880f10060afc160826304ca3e941908bf11cfe48745ab82810d5e193c926c8490dc94876ae68c749f4b018c2b885730d5e046c327885d1bd7005c0f0939498b702b42038a210eb6570444680f3110a1ef452d880506ba) (ReplayFast.packedGroup 6 0x1f2707c7272549372616d82569ac741fc8bb8d198736401268aceb10d792fc65f88a670b2229c25f8c59f0b3231da532c59d0b4629925efc0132a5920ce951883297af483c35a4b258d061a7ca8093b10d692c060de846715c52bee22b84331c21296e688935313b929561a2946c9483184c3284a0f889608ba1c3c3870b0d216e42d84e709c2450a486c68d26e5211e2038ee090170fe4707479984461e62169c44705a52026202912a900b11549c047fd88b22c022d3c0290b4d176e225952e871b0e342ed44398872000c3b7842705f91fc602b890c8f0300b49f7475780c24112336c71527b118263a88756899b015c42344a7889a2f5a23bc06929c10036203800c870b119c5f44127822a058a006c00d024e0dbc5204127824e1fe43f882bf1b3e0b04131838528b20e0c006810b022221a442e8d7d0bb6005a1c2c385024d07c63108b94824f00341ba8126832f118422f8be8824f00342dc81f10222042c23b87fd057e0b0413181270e7639ec00b886910ba176cb0095311b91049e357800d024e07c423b87fd0582098c6cf810b022216e44348165032e077c28a864f0d5246f42c1851f0f2d065e95f8643196a4d94077851f0b0619b43048197002d11de00685b910e620521dcc44d0461049e09387f90f5a1fc43f5800d0b720ee40858405057e358c6cf82c128b2098c1c1886910ba191c3268d150976059407794bf0cca20ac94d444188420f4a1dcc127070b1fe40f84127801a0dd409342d3889a2ed2093c00d0b72049c28f83850eb6561440a8781077203cc08a81170222042c16985b90eb620543b780032972098c28f888d110a191c326863d194e502495f81230b0642148f4866d01662cec22095b117e1110605484772ba6110435b8bdf134e233c1188ae48773161c6af9570870b16e406e90870f16157c17d875924aa50220f8d4bd0019049e2048a41081200342dc875b2b0a52e440a82631c32049c03581918c9a18f426941278b7220546cf87970b0e46f408b8111021619b41dc80171cf606440e6817281531a8434f8b84801b2214357800d03e20cd43fc8805101e161c301888d099a21a443b80a90a3e542c49494bf1abe1a7405984f10c9e32d41c283b504a60bac1ae81270ca21adc34381a90b3e285a093c4a7024e2a12253c9b112ba269c48d95e914b60b8c20d8482824f2c8ca8d8bb4815300340f887f9101e40dc35788050b0e133442e88691d1621dc301880b024e116465a823d1ade510c0c98d190c9e132c25384f101d602a473f86e504ca1c42093c00d03e21fe440790370d5e20142c3888d099a21744348e8b10ee049c301880b066a22141ae8a0f14aa129c4044a55966603b4a9b95bf14c1283e3218a550bfe283a266c00d03e21fe440786030b0e202c40288770c8e193431e8ca7099a0e84a5f44cd8c9a07c43fc800d101e191c43b8869099a2234301880b100a221451091e9141f1ef44d080ed2a6e283c57d44cd86ba07c21c2c5ff282d0cc65028fbb14b107c60f887f71cb10b462fe83b284d703e4ae341f1801a1abc434887703e20e141118cb5288609ac28f85ad0f32357c2c3864f099a5802135c86910ee0e1422c9443196a049c44681f110ba21cc00688850d5e570413585870c0640dc40a81a11ade3a2c0c98d190c9e132c3c194750b121a7435b89a523aa29847308a2684d721a443b838508b2510c65a81f110e6003435785b10c9e2124135823d0cce4c5c19884cf2c02537c1688b2484d7003435781f1070a32d42d8864f1092200c4348877288621744398ebb0c9e21244cf80cf04d62024b0085812772019c39e4ebb8d521164a3a80eb0b1a02a42678e7f16493a5e26595309cc3280c7178a7c870b0e1472cc00d03422a12722cd9f0f2d38be23189dc9b77019c96c43858b5a21dc439800d070a2a120f8c00d0c9a18f40f88587194e56120f8c63d10ee21a44468873024e0034442858f0b5a07c41c18d150ca226944d391d5119e38bc6b18dba9c5f0e0c68a83858cea358c07641f19c5e47a40cd8d15262e085c1c2806903e138be32889a7119e26948ea8d6301da19d46ddce6d142e298435d86bd036e05d410b4db5994e161a68fc0f91db934666af84d127cd316e338867b0b112fc6a988a5f26852e5603484d29723004400580e696af579435c4afd8e761b92551c6a111d2233c8ea89a7048e04d435c4675ab5257bc78381371ef90e86a0482bc870f357c26941df8aae38ba0d0cfb32bea3c1c09e8fb8824f00340d084570cea1fac3fb87b50f621eb43fc8127070e21dc434885d0c8e18c44cf81df04d64d2c74586e4870f049c33a81a1001a1abc43b87f90fd650344cf838704d62a8c6be88490c9d049e32186750ff21fdc3f887eb03421ab4006887710d2217432683a125e6049a1d0c99f04d209ac22b84cd070e35f41d085db035a005c95780cf05f90e1e22b899f076609ac1c34aa384124e6a404cae90c9e19ac40444a78b0e4d7c278866b0b01077e2538aa303be0ecc215838515f927964f2874290b7451c26d914a8ceb06841b484070342003435686751ac5202642484cf0b0119ae41e866a8ceb20243a6875310b6219c2c486751d161602574ce45096d19ae13587108b031b94165933c83bf0e0c23981df2665068600685810cd606843f887f70f621eb43fc883f10ee)))) (q (q (ReplayFast.packedGroup 6 0xf0c7478e4b1b8213366cb8ced1df90f0e21484370766493421883cf109e38b46d38e7d1af63a341e1860d02d21334605817f1629213e4278da11c6a35d472383c10c1a0e64605484f877e213c6df8d691b5e1bac1cc881f27064d32427c84f0c1a31467608ced1b05213e1df8c5090730cac51e80b905520a941498839109d316e38789b6909f37a46e78dd71bfe366c6e584e30fc21c5c5ed8ddd23be4c844dd8df70dd61d0a41cc05f065628f405c84d5054a0a4c019843b0cf610dc33b856f10724dec0b980170ae202c4a248dcf1bfe46f46fa8ddd0e2e477c3e586ed280d20e602f856f086e10c4154832b0172135415282ad006610ec33d84290cee025c0a78155091a02c400b81731072213a5eace6b0f8e39d241cc429054a10c4154848d05260ab44418881107216dc2dc86e511221c3443d484f8b6e16e432788910c0221ea195c0b909aa0aa41498033086210dc02d832b270a0f44106862124ca46fca0781eb109e316a1a7c56f1d310cae1528293055202e451e84d500660cac5ea940924ca188c2ff834e97ab377426c8de0865713540198431086e0cac1e88679041a49940f5834f109e26fe4df84dd09c63a524dfceb309b23a62427c6710862053c8ed434fa49a1354019843b085210dc387940909724c842ef83b304de342406e82fd0ede21bc1a784dd1db63bec8ec92071c72361c76b83bf103e09e41cc9382869f10a421b83b308620f4473e8e5b1c6a3b146c18ec11d660efc1cc87e118190cae26a8033087610c4932834f1cfa396c71a89bf0e620cac75e83091cb639f42148431086e217442b884f091e3b24760867908f6360c1d98bd4937f04a49338e9510ba138c7648eb30fbe11ec0a791191a9d0d3e92684d51102136426e834f24ce214c72b8e310776217442b934d1d5e3bec8ef87df280d0d3e42787310db200cc9328129087610a421b867910ba215c1d9826f05aa3bec1a78e571cbe21bc9e682fc869f493469a8743137e24b41a7921d08f6380a90ece2d1d124a940484efb8dd21bac8a58ed710de3bba69ac7df0f963bea5eac39917a928f61568dec81730aa41528293055a10c421b927723be02e47418e3d1cc628f46db8d351d6e4f2c27f8eeb07a248740f84d3581720ab493b82930c0a38f251ec05313120ef49938eb704e6490477140b9a4ee49ac8ef82a9054a0a4c95180b925624c4438d8a3d1b4e34d49558dc1077e4d3413a8daf061215fc6de52aba7964a9c6d74a3d8e36485c98f8e8f27964a9c73e40b985260a941549277254602e44de9213147a1c4c38d92ab249928f614982a5055249dc95191df110228f4958931104f20eec95f933d26871cdc3148852a67b49ac8ef932704f20eec440933d10a61cc49538ebca67b182c2628de0a57f49dc8ef932705524afc6a38e890afe181473e52bfa4ee477c993926b26b2359477b857f254e3b12958c2931b954aae21b843105260aa49e583d11106220493386e51c621c347238cc91aea188433c4a3d947a4f2c14992aa947b0a4c51e92ab9bc2015c6e552a59cfa015c71652079c72015c7594a3d85260aa451e8dcb1bae0efc6ff4a3d886e10c414982a907a20a9493b92a323be220c21d8881254a0ca451e92ab26220c246ae873324ce1b946a587090ade481c6ac852f1aa54aae44188811a7e0c2c721873324ce1b9471887090ade481c71f852f1c7128f613a8be11a7e13ec04d8e39026a28f2952c293055210dc21883d1237d4a8e8ef8431086e38ac7298bdb1b4a4a8c1e88e73077e4d649a6804f1cb6350c8dfc4ff0c4208348df52a3a4d64f2c9538e5aa4ef0a9414982ad137649dc7318e2b0e3640ec73787470dda4c8472b52898f92396c3998e6aa4ef26ec15482a505260ab405c8deca4cf220c440870f0dc94906183857f1aad487671e83bf087610c4399832b1dc60c2427f8be0817300cc44188810172487438786e50e261ccc4f58749113a1f847768d5b1da548764418881243a1b9438987331f362274751521d8e121c348fa871b1c7e391c3ea93f8a3eb27ac81d8eee817310ec21891f5243a49349208303065202e471a8e310dda34ec2ba8e38817340ec05c8e951d82440c3ef88691d91490692692411cfa38b473c86ed1a763a042ba93f11a8d493638c871b1c69490644192410e62506c3dd5241a07649049268eab1dfa440c3ef88691dfd49361df94450dda4cfc74a52419c6a4124718521d8066220c440870f0dca1c4c398921d13d638fc3a4886f0fc238e290ed21d00ae490474793211a563a32920c9eb2076142c99084b91dde3bf42a489fb0fc23b5a90ed03b26423b028fad1f5113a3af28fac719113a27ac77690491d4621bc7f38ed2a3b33a144378e80a37b372c6e793111a7145de75b8e9d09b633728a5c6ed0dd63a9a8a3c72710fe47840bd512b85b6096285cc04f060e3e92854c6c30c35423e44684032a91421e540877314e5412637684d925d9411622a82369f73015430684c69f670e644504fa58e364a2218dc43306353e2e0c09465271d3df604b908e9e93118419f8483082e0c6277cc4630d423ed2770c6a708de14f276ec1bd1f760f7ca344ebb8a3e49020c5c1f702d200ac0c5442f886a10bc1e74eb190fe128c46189109d17499c03b4e7f8b72058273dc059013d398600d93969cb3007c03d4e11808e) (q (ReplayFast.packedGroup 6 0xcac13d8e7c86571c6c02489bb1386477c93588b7269a13140e083c285a302e466682a71d0609bc02488830cf610f433886690e1e49c473e88dd24ce1cc474486710cd2220c33d843d0e1e49c473e8041017233341538e8304de0b4442b8e8c85a31c6c375850f0e8a3a043df93631d0909be27384e11cf239f439b926682cf02e40028ccd1c5a01246d389bf054e3a0c2148437263e24548ef88b71376059c13784d509ce138473c8e7d18b6307c168940884df34ac7468b8d1af600749fd4167937e0a9c0028e831c5a369c98f91df13761c6c05c8ccd05da059c74284e91191059e4df82a7000a3a0c7168da7263e477c4dd890f24261c6c05c8ccd05da0bac7428d0b0032059c2708e7d069e28f474441678dd238b46d3931f23be26ec421871b06561d141a787bf1d11006600d86e90efd00164df82a70172220c44080051086059c00c8e3d1b6e01249ad81f9121e245445b884f1d3a008403e807722ee1394766893d071e215413782610f221b92137c72529e609bc77386e70e12207c76f89690ec615bc77148558072347409585711aad213e1538e3d26b6245445b81f91086499c3c88c1f071e24f23c8c2a71c7a01241758d1d003601dc09581391aae3b342b885750e7900664df800502ce10dc21883cf00321e440e3884f1b4238fc1e081f90dd21efc42a8ab709aa139c71886472811213e3c8871702ce4d6c8ef89bb147a071c6f847918e2e059c3de83690f221d243a184e909ce138436786e90ff60efc9ad891312f621123fdce391c6238d460d8e3e8f2326ec4e089c323be48ac45b935b1b42011c1e081f907ca0f0c1c78c1f1c6100660028717137e059c42182a7086e10c41e7884f00320da43c88da11c86011c0fc87fb0ff21fbc71c8e3f09d21ba43a2887b13862e3445b8d75003a01f23c8c019109e1c5c024935b13f6477c26a84e909ce13844dd87430dce1e441c7893d03f236f43fd8db28f23220c4408791183e1b943998ea28033213c0e3899d0dd236e400c8e3e933b1c5c3a189bb23be2154274935b133a390a42ac8550092274a42acda1078207e4620864d156d213e38b87bd038e213c71f8da11c861ba43e9804703f226743a389bb138649ac45b8cab078621524cec4e709c221561a78e34909f1ef40e3871700924d648ef89bb003236f46dc932b0fa6139c270834f1b5d071e44181c6803301249ac91df1376245445b871703f224f41c7884f13a601f4312932b0dce006413782ed05d63482427c1f9127a0e3c0249359122a22dc1e184d509d213843c8834f1d46502462d85fd1b2233b4779434f8e66499c1a74791908619c433b862b1d2a50242ef85ff0bfa213a0b3c2a7017233746638cbb0e36059c3c8848f19c61ccc66a899d0c1a2f523c8d31f23be26ec029871b017227ec3a184d50dda1bac6688ce7099b17f4a04448f91061ef43df8cdf038f0bb43c84167a63e477c4dd871b0172220c440926719a21bb40b390490e86138c66a8cd90dca1c2466f87bf0ade338a002c9bf054e10dc21883cf0172220400281c704f633aa0e3c881038e392c13dc73704f5071e02481c70e261cdc7758dc117b607e448a91df116e26ec1e18eab18a21354a0485ff0bfa13321e1c4e7283d071e02488831102499c37286e70786123c13d81c71b81123e440848e878722041e1848f84f63baa1e1c88109ce3aac13dc61f10a500164df82a7086e10c41e780b9110221549338005091e0f0c8bb8853249a182c13d84e109ce3a5213dc0b917aa3352002cf191ad2001466e8cc704f63342002cd69000a34d26b4c8811b6e37046d78dab249a214c30584c505de4122002c3bd03f200144c48bdb1d6d00164408913122a236c45b800500fa182c01088531d5534d671e8da11c6a38c40fc86ed2895215605c8f19137e0a9c38988551c7a331c6d08e351c9613843988e431a6a22dc4e1903b10ae391a69ac1f909c2189403e8d03004200741758e311aea2e3472386eb1a82512471c48558e2602e478c89bf054e21543988eeb19d6370476284e117b607e448a91df116e26ec628c62500fa40ec696801d1dfa0bac5c68d9690ab1c4c05c8f19137e0a9c21b8431079e1cf462c83bd197636dc6d784e111ba21525eac4d50172337465d84d92602334465b8b158bfe502251ec6e91f8d215665d8db71b7a138492c903b1b8621546df49bf81720afc3a880b9057e1c0c41cc88311021b92247cceb1d8a136c75543c3998e38d426d8e30865738b46d38e7d133a3a3a05cc293054a0aa405c8a3d06560f0c26a93cb137e499ca0493210bfe123c73e8e3518a236ba247d3cb137e17fc99084dd1df610a421b83b30e62493421883cf10ba2134323848f107226ec8ef8b151ca638b474492a5264d2c5658a8e2b1b4235d47238e4f03ee0e6423d8aa8962b015c4c48da5264e36f241cc83917aa1d0a4dfd24d137e13646d58e311cf2395c5ed91df1376217442b8eaf22961f7c3a149bfa49a39f472d8e351b5e3a545ed86ed23be26ec3a187df10ba3b2241cc88110a621743988d350e850f0e1958a3d0172135415482a5052610a42188839249a0f0c4df8b151cfa396c71a8daf1d2a2f6c37691df13761d0c3de87df1d9234263638c0b891a224258ac4d91bb90f0e33886770c5600cc21484370e1e502425c93210bbe17fc1d9826f1cd2) (ReplayFast.packedGroup 6 0x26ec9358e0f038236f4030848e898b012499393111aba499c421931f0e7a36f4032848f1a4a4494730448f809221d40538eed248e197c0b689c31b2222dc00e807a869f0cac03c931124ce1c6c0248279000a1cc424793a51cc2131427e834f1a561c0c3a888751fce345a3a8cfe71d9d1c0e3878883075209747778d290aae1e5a27ec07900920cac46e848e898b012473083bb1aca3b6c69687e1027a01ec03f801d03e6365c1d3887521ea197c4dd926b1c1e182c0e08dc100c24912247d2670e621ccc9888d4f1d8a3acc98f87e1027a36bc89280610092398403d8d13003a029ca308d828657012499380792622499c19589bb138622dc730848f0e6613142ba8d4e898b01e402488dd0655123e3878d2527fa181475e432b80924c9c933804100f20014155834f06561cc49b18eec86570d3c02493272622499c3878883091e1ccc19590f50fda06aa247d2670e7a306c776434f8faa197a195cd2b24ce010439e92430aea17f46b04301a8924d8c17e4079800a0aac6f6400580f200146f6427b83f6362a110c1f3259101e638187511071006644188811d7d00166eb800501721cfc15f80790032331c668871b0dda44d466a82210002013c659827b0e86123c2bf8ce284f71c6c4de9213017209ec3998ce3091e0c042b88cd8860302e40e19263195e14a401cc03905d60bb60a492c284f7220c44086e50e1215c466f8fa719b1088605c913519aa1c6c44082211376477c9ac827919d60eec9a14221817244d466a80690dda1c6c310822119d6274c3a184d5091e503c6714221a5664e1200cc07901721cfc15f8019009634dc13d421f843e088444f427b89c21c640e382ed0e91071e270804b11b9006603c80b90e7e0afc6eb8005003238c474a80490e3609ec9ad91df13760c042748e990ade3a8c51e8e9f100e071a180c71b13f60bb699587bd038e3a7a13dce9511023aac13d86290e6e4e14373885309aa0eec180401981721cfc15f86ed09ce006490989bd0e921d1ca2287bd0e2a49340e38e431c7e15bc3e98e38803300146eb80190656139c37693570bbe0bb445b89c30e8e51143698e47069e3ecc6ba42ed800a375c00c832b09ce131417684fd1c8e33246ba44fd89ce1bb4440804906020f0c1dd81fb2686360a262c6ed09ce4d5c2ef80051bae0064195816d069e012418083c3077607cc6f08621287d0d3e0b6803d110619ec21e86710cd238d4725938524e2193413281b08657139c3768431086e210c38b83d10e8e26f44dd921323be4d6c71a8e4700d233246ba862102da08240f6401989ce1bb4010888311021c3419587170e8e26f44dd89c32426477c45b9357093e4d6c2ef85291082098c12e83ad0f2e35d471f81fb003201f403f8d03008a04a49618d3e86571c3427386ed110619ec440843d0ce219a419586e524e21c4c3a389bd1386484c45b935705da177c1d688408657215c76242ed9c96365c02481fb078509ee441867b087a19c43348eab24e23a52137c9b506f101e6137827b09c2012c3878dd7110201e41768e470bfa5024420850310d20eb471c8e4f065635d2176d2670e260b46966903a80f309ec137926701721cfc15f8dd7000a0b44398885724ce1c4c214843700f213f460f836905da0bac26287770efe07cc0fd834f07ce33d23bfc4e126811dde00d801d19e9131677994331b210d3e27084c51dae3654777850303f61efc562407989c2499c389870f008205b410485ff097a5024281834f1da63b5c03c86eb1aa601843f8434f89c218144dd903b1de61f241f3865f1a52155c77742d184de09ec270804b24ce1c4c6eb82d1069e3bf4262c76920750d3e38788810bfa5024420850310d20eb476d8eff1b2e0cae3ee801d03f64c643a442d189c24dd213dc26f01721cfc15f8dd7198e015c13d85fd28121354281885710d233646758cef0fba27ea13dc05724ce02e4214843719ce1bac13d94090bbe17fc65b84fd0732307c1b482d119d64d6440f938285a31cc4671848f186109ee02b84d50a06274c66c8ceb0a1e1cc467141b3808206ca137d2670e1e02e439f82bf1bae220c33d843d0ce210c4334843704de331c66a92710e660f446758ce3077e123c05c8429086e316c2788cb7281217f467384fd0732307c1b48c0c84df499c05c873f057e375c13d82d104de38d475c804905da071c70c88070aae3acc68984e9027250ba137c2d11bae02e439f82bf0ce21c3c33488830cf610f49388429086e316c27894090bfa13f460f82ed1c7e09bc87a42d181721cfc15f870f0082220c33d843d085219c433484370ede0b449388c5b09e2502425c85fd09fa307c1b4836505d6266c448887a85a31ba46eb80b90e7e0afc13d92670e2638d41688ec5065626f44e492670e623af43b187770a5248dc321942a8657499c38986e905a23b143988a3d1d790b464e2935a84f7499c3de81c704f638d475c80490dd21efc75e87311d8a274c26a94090bfe17f46c189a31d8109ee933870f110619ec21e86710cd249c4399827b1dee1efc87a427ba4ce1ccc13d8eed1c861ba402489d309aa502462d85fd1b22268c779427b89321efc3e487fb1d9e13bca048c5b0bfa09be6c689a31ddd059e00d813900f5001605c8881086210dc1e789bf054e00146668e2d1d06369c38d81671d1e09bc1688e791f36))) (q (ReplayFast.packedGroup 6 0x3b3c2b88d58870304a433d8669070204dc098922f0ab6345c9618d52870348bc72f41bb800a0d3c384873b02d601e4148828f052a06ec7318e531cce397c13d922f078d09ee3df856f1cd506ee002834f04ce0984386870900d61cec10f816b00f20a4414a8381075206ec13d83c70657369c023832b273215bc74443c78e92270c45b8d0d1b350ea67668e811d9e36cc3ea91251a190e069178ecd1dae3b3c1c087d51b0e1d249028cc884f71f543e5856f1dd90886892807e843f37740d5c1ab044200120b5c07903560014148828f052a05ac386834f1cfa3adc72d813d0fc209ec74a821f0e9109ee002816b0e1a0d3c0d5827b1d720a5475b828f1cb61f8403c8883075214a4298879705ea344a1d4c6ed00423ffc24f427b800a0a540d5816b0e1a0d3c75b828f1cb61f842c780b9110619ec44086690ede09ec2ad85151d2a14bc63b929b102909ee03c8005051e06ac0b5870d069e396c09e82951d6e0a4473e92670e2627ac10fc9c3116e343403f8daf03e607ec6c185fd242905ae03c800505220a3c14a821f02d60c1439d834f24ce1b9c133827b07521f4c3a289bd1386484c45b83011cf2395c6d5813d1a190ea67318e9d1b6e04f4010852f008e2a6213dc34f0dce01ac1c081c704f63a0c73c8e8d1af61f4c752427b875204f43ed827b0b4a0f1c29788b7289e3a7213dc98d131622e44e1807f13d609ea1d4ce571ce639bc1d48d78878f169403f852f03f635fa1d4c81f1f650e060b680170ce210c4310820925b2046c8ed430583563782180c0211f4d05ae0d5800502d60886387834f1bc105ae180821f00f20014148828f060a1c2413382651d0a3a7c7338eef23ea04f44de89c3242622dc0b58cc91a1a01fc2ef8d8d044236e2182c301043e01e40d58005051e220c1a78e5b1d823a543f0903b0042070c4de8d132426498c29483051d710d3e441888115f90c060d58005052a220c4408eb71dbe1cec1d4421f80f206ac0028291051e0a5444188810e26499c10f830107523b7a180c005052a0a3c14881ab00f21c4c933821f0602220c4408717069e04f41c083a98e121b921c0ce8521ea1d244e188b71a1a071c6dc434f8356001414788830cf610f43388669069d0c060d58005051e220c33d843d0ce219a418087e10e2e0d3e72d8e731cce1c249384301800a0a3c14a88811cc63b7c3e787092abe3b8a10fc21f0fb61f4c731421f860239e474e8e571d2a1c5c09e8eab0e92270c45b8d0d1b5618a410f43018d960084297849f12ca484c4a789bd0e92398c168c13d0b49098e2978c8e835702e40d58cbe838f188c10f41ab835606ee00282951bd906ae002828f1106220438c84e103761c3c94d81c711064cac3a487bd04c60b4444e8ed303563bb2168c8831cce06ac72f42638fc21f2473541bb89c2012c0028291051e06ec1688e531cf23a34180826304ba4124195c021137a270c90988b7195a01ec2948129026e04c468592c31a8d0b460258d3705a10c0638688811082177c824920502d50b460dd8ea705a207cc0fd81f91afe36ac300921485a306ec7538005051e395c27087190096130c4bb89751172270c03e862513d600746878e9f1afe0eb443a421f91021ce41e688528377138438c804b05a102964de8748800b372c0028079817232fa002c079014a00142708049264905ae37684e726ad001605291df1376245445b80790e3600141518871043e499c0b58301080e06ea0b5c0490dd21bac0b58e6f1d823bbc2748e6109e24d946944301860213a43a287e125110c0672f8eb30e664f54769421f800a21c405291df1376245445b890f242601e4151914b0602087c27484e71d31087e38d8745043e395c3f08e98843f1c6c3a28049004232b403d859b1cbe3acc4f68131043e3b4a180c00510e202948ef89bb00f21c6c1518300860b0bd43cb4301a29655848a58e571d2a15bc9ea8ea2814b012403c80050546029427484e709c2101c1808e570376397a180d311264e0c040dd8e950ade3a8a0ddc1bb183d0c067698eb3043f15fc6a941bb808210ec214830082d71ba43758eef1dae306c76040a580f20014151832b1b9e029443581bb02d6276c75741bb80420d3a052c07906560ea40b580a51bed05ae0248005054601e41958dcf13764c9c9888ea31a9615fc3028e94814b012400282a300f20cac6e783a9138622dc73089bd242627244e0914b0e560c14988871b04f211941ed887d004232b49ab8cc90bc617841e18cfd043e04f41a0833d067202944b48381103e20bc3bc816b0a3615040dd88bb0ac905ae247853b083e261422788f30459029600282a300f20cac6e783a9138622dc01089bd242601241e1914b26ae17846648cad1cc22784395830526221c6c13c83db0daa1464247893b10620dec1e3931f03fe237c052816b0a810f1e03c872b000a0a8c6e783db0e36012413c8465138622dc1e1802119fa0dec19e8431251e0f1c0db81c1081a2dc4a298c6e891f239c44d81ff037615021d4d14b28890d3e376888107521c3442085df09424814a22432b800a0a8c6e7804900f21c6c00282ab264e0cac1a78ed30fc204f424783a9074e3bcc6c886eb003a13163a2939319f9123e024932726223574387871b04f2220c33d843d0ce219a42628ef724e23af48928e6100fe349443a8eed0cbe) (q (ReplayFast.packedGroup 6 0x34aa10fcd5d000a4bb44de89bb246649ac10f8cc3199a487c65b427f9c06354c0028429086e0a6413f8869076109fe7018d531aea048c13f8869032200146f08dc71bba35c469e427f832210c421b803f0bfe12ec36c827f24a2004c0b6828d10ba0f4a13fc00503e637846e3874b197d05ae7018d531aea064413f829902d509fe7018d531aea064414086c704fd0a062148d53086212340028d531c0621a46c68e031aa635d4140819104fd0a0670188910f7a35d44348d5d10ba1fdc40187170e8626f491980051b9e371c6e48df084ff378426e8de88247380c6a98d75032219ec3388123063e4b4a091ce031aa635d413f888111060a04372885d069e1c5c21d8431065e1c447018d531aea064409147118e7e001416088691aba10a421886690d8e053c9bd8aad091a121c44887bd10061d0c38893d3137a00d491992e3154e095c6e3434f9aea354c13e8e03032251646a98e030cf610a433884310f6a34242c24191885210c421b873b194e07c430f83d3243606443da831f0c6a302a133c035096d064639f8869086e329c30f84310e7607c41e9921b00d60d3c6cb87070e7e001421d8431032218d46ca82c111fe0cbc08b937b013e2ab401789d70f7a35b46f48df71bba138c1334d97800a10ec2188711032218d46ca82c1065e00d408b809e9b2b0d641ae88908e2f1c5c38a8ef69b1b35c46e34d8b803e38422e8c16d040a00c42e84d87887a10c4053814723ba0932081c13502051c1638587051d3d35fe91c921e9af70f74aa74d719ae2375a6bccc2517461dcc6184d759bda21cc7014d71872e37da67fc0051ca638241cb8e6e955b00145568e0d1c460e646b84aada4f20e5c1cd8d7a954f001467f8e091a0e0b847334a9183ee2a9c54881c5155933ce679928d02cd35a60248e589acb027c018823e9ac30c440278fa49abb001437786eb1c4535660028dc71bea37b4a098cfa9a431c6427e451989be146267fc0051a4233fc70d4d2185b60b6469049d7800a10ec33d84290cd215744eb4d57800a371a6a9c8771c0533fe16e8cfe9a9f05549814d4b825a2eea6a3c03100b6081404f4d3fa3ba121a69ac16f23e234ce21084869a5b118c22386870462233c551904a92770f8c49d422d830208b24b1c56112c64922694c3490b463ed21e5c471058e0e0c8f68ed1045210e4a9e80172bb20f2a68ec4cf2771345e2198425075d2eee16c8bba9a270334afd4d0381a64f02677d0251e5207d47f446738e12557a013c673004d33ae007930699cf26940798e7099c70fbc8964cdd868651b266ac0f32a1d32be1638cae8647168c1a4832299a3168c3284cc99f32269a663c2c706aa0cba659c44307c61202657c47528ed32ae428892e98ef1aac3144c5b8cd219c43644bd981e62f62628c60d21413106229836523f92bae2358aea98370fac9294c0da13643e41888fc097e3114c9004bd9a13242325eac0d905ed29762e28a5c96af545435a4afd889a4e3a575c3eb249d2b161ac8964956f0d64a494a65822e0cb252ec759103128f63e690e693f71d6c40c49e388aa3eba4f0c2e105b2453a4edc4dd09d23d524e9c88b0d912526239853c8cab17340c086551291128644684a087eb0fd44a049c9910a249a4dfce331c5d26d63c885da8c53044c31449a3816605824cec5310a5e3e324c6c46314a9262e23084828467430411990de930305d4059822c92d311345ec496588aa123249ec687114124ee71791d72a9924be1fd94ec9227111c7c548f58d0e111c77c48e797e2165c53248e189c23d5a46fd38f0302238246ec9811355232644f8e2e8c27184c24048bb9a8a269a450c6b5241e176a44fc8f50d6922760e08f8a913705fc0ff487d88d2568a435c0d902c1216eaa8949f0bd5215634c80db047d20c62288830909f1a64a74483989b63cc2418c38307d60eca3fdc38307d611ac1e747f188de53423f6c40723cd1e469078650848703cc121477f88de50ea3bcc4010ba91dde1bb94948ea342bc23d909e8e830b6c0bd473d8cc6121a39cc71514791cc600f87a90df20e5c48389e310611c363918fb88e070a6c153857b24a51b9e350846716ad1b4e9f590ba8c5311d48ed46258d4a19fa311c4e726711806228908e8bc723b44c985e88927114424945e18a6643122d2cff909c63f222c6c6d90dbe1e4a2b2c12b00ed156e022813309d201ea262c0470989146e8ef926b1fa209e228cc04b003e367227ec6ef0e89131600f81f900f9128622a94c2891f216c52e444f8a622baa1e6c6f522550ea63778d3a87031c9c26f813d1a650cae38d813d0fc21312182c0491f4909ee184872a84cf1bb466488a124261b4c3a0405180a24e7a130c3bb0c1619e210fc04b273d06ee4dd926b0e32348a0d5c04b003a07ec03e416b9bc2138465f40b98ce219ec2c64079938a4c42002c43b086210dc05c8005052a0a3c148807909aa0c1439d8ca724ce06ac0dd8cdd09ca05ac76641bb89aa329c39d843b086210dc27384e302d633620d5c4d5194e1cec21d8431086e334474e84e91d3205ae47f81f1125d01e6182821f035605ac03c800505220a3c14a873b069e1c24130826703760e046f6827b07520f341958e80879b1d244e188b71b360f1e02381f907850ea67298da5008e07e43a49393078509ee1d48e6704f6397a1d4c1310faa) (ReplayFast.packedGroup 6 0x442487782b52176497c8199217121e484c91987808417017c19a825304e237ec6ff858b09ea43bc04f86ef13da0ae4105805320653a2609e8e889d1b007c11a8fc1014e37ec6ff8063002e488c0b781df21961394669938d21b13a266b492970ea93a163e58715027a13a466994010e8a436402389c3206622dc03f81f30c4224da741c7150f92138c88189bd24261bb46e48ce1000200848448f39054a0a4c85589ed21353a067fa85d1137939f66668ff498bf42ec85590ff092a11ec62f45d38ba63aea73cc35723ed32de12582490cc632da73ac4b90976151c29f8e738be219fa738c67f0c361afc3274e6f8bfe077a735c00f001607b2733c169078207dc0e44e638bb6398690789fc9cbf111c44c49e193c23e82727c3f11c9d16ee34a85ba85d3001417444a98d3212a2562c46d158924ee221893a845b1a2c11647f188a21fc2311c4e30c450c6e215831a9cb701247304d558d423552718c36f1c61396622995449a57003c6954c1b88d6306a028c4dd00a1381e3c28e069caf4ca47494e538092515a727c47126a12ba6af88ae88643116419045819afa1602725c43525d1391e1f8926c9c870094a2e4a1d996a28721cfc005073d38fe23595629c7b0dcca474e398b5e1b347e98229044e13446898017096249a271bc51f0b5e357a415c38b105538d635494a499bb118c66e462f8c5e02e43664e1186723842309c6130d6d38c606e91ea97ab116c5ea4e2d804a484412c4e2ba1c2431c29790f297b32f648468fbf06123ec2711d40f25e5387e029932721f24c7c875412f888e118c35088f5090604bc7544e1d817a384268ac4471a29386e22589189c2717c494a4e119a1e03e47744e0d888e1a341174e09876e21c41d74df790ca215c1da4df5a51607fa6d3c3ed1b4d37c6353853c9bdb04549784833873620cc2d34dbf9b7e3e346decdbd1f0a0b6c7c34de98d423eea6f0c33708f9377622393dd2721375e188830b2271372e44689268b7716ec70e4dc989c64b3a6a1c6911a85371e35181bf19f5370e03a82029b83112cab9409d813a4b6a6dfcdbd21060b648534dbd85c20b7483b4daf88420f3a6d5c37b2b05369e13e92529b4b02fc05e8af89b430184034924a9b3b421c51c4d979b2e3c7c82981fb1fc9365e6cb8f1103f240126cbc1f703ea3d3a6cace9b065d364e008800b01d1364642893e0861b1aa4264830c997332e41224d8d87060fbc1d94d8b88c20cdc4754d8788ea4e9a6c1c59f0ca135d634285991df135c60df8ae29abb04549cd4d5988ea044c1244d57912242b223fc33708fd354e236835923a1350e35285ab0d9132a622a869323ca32a42434d3d8d5a476c9948b289a731a7c4eb4ac5881a2b12695c01500265802692d2c1001e4992654cee1199a32a2687c6a11a3d342e05d94392a49342622380bb20f60ee2339c2c7065247dc33982f6823b0b1c067811d29bd341e1018e87090133fe35393a723ba14f267dc463152351a4122485b8d16062442d41b5837e06d2179c01f00923bd413c42e985d20bcc21f4093872a2a42043c093010e005a67ac6ed0092511c1e14a99804213940248a98818f0b740634ccd814e00dc8ee4cc3a3b632de210823c981701640a3937a977f1b7c1f883830dc21b646c94bb98eca1e5a4c3c0290e8a261c4de8185222926be02289ae973707d46c54aada6224a5ca334aa78eca1ccc37249eba1ca3f040998f3893af1a0c35b48ff911627ea254c4a901c21572417c5cd0d3e18423f5c6910b821b223a5c6a12bca1ad238bc6f702f6096c41787748297052c961471189be518a382c4e528450d3e38d80490dde007c1a782790e0a01f41ef913128891c16377933a869f1c6c37793be85db0bc4176427f8092515c6b44221806a017c27a84d324e61b3425c421f826649fa0b5c16d04121884a1f806925b211cc658816b038f0fc492941918fc204f4110416b8bfe082481e41238bfe494205ccd530172380c4348005086e10a41d8843110ba0f446e58dc71bae37fc6b883bf181d02e60e38d750e7e354c00282c1038e05ac0918e031aa635d40c8873f087a10c402e821f041a025c13f8705049a02e210fc05d038e05ac0918e031aa635d40c8873f043e09fc1a787059ab2373a1a7c0051a9e37846e38df51bd2366c37780551a8109fe218867100ba048c7018d531aea0644441867b087a4ddc3fb858504fe051c126427f800a10ec0e384291c06220c09193770fd60be43fb8881253605ac6a98d75032219a44948aa7177209fc1a78cfa843f06440028883087619ec2148671043e4ddc3f587f705f216141408aa7177d0d3e002834f20fe3acc767942d0e3248e44f5434f800a10a421b85310a661c147428e1b07623bbc1cb8b9a84ff399c72f85331a0d087e02e8191000a087c140827f1a0e382472d80250dde4bb44de923304b621a467f427f843e09fc3e58749137a355c9198281085219a4a098d0b243e33d401885d11a1e08f49a34281805e4b1213fc0051d7a387c74486ef25da26f4919942d243e34946c8802f1b0d087e10f8df50f961d246f089bb24d64d8469c421f800a38247358e5b1a861bbc71b92ec838f0a646a9827f02d6380c6ba819110d22ab414081c7043d0a06002843708520ebc10b8d9b155632fc0fa8d6c843f001410f8e7d1c263b047628d831afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188430590f91fea5714819420b80f243bc03690ab05663ce415890bb0122007c024807d116222bc91987a921fa082c7fa93e309e6040a105c07921de01b485582b121760acc79c801f0092024403e88b5245622c491983951a02096c16a86cb0dea27e487a8303100209ba081c60521b102460fd93491fe901e603690ab02063e3c01d80a7029233c487a87d304163ce403c84d5055e4c849328c0b012242ea03cc05900da42ac0a4803b0e361bbc3a289bd137648cc8ef860521b213d404f82af2176487c90b80788417040c7c7806d215605240538cf121ea1f4c01d871b0dde03cc6fc8dfb1bfe37f4024801f09d20d3c32f8305217626f44dd89c3060648cc8ef88b71f52096c13c807d05aa0b7c16b837b08ca4b0c46a88bd11a6150c2aa893912aa143c6d5847d21b206dc0e08065049a1224278861b18b9040e079806d1bf237f40818f39009213a409c8be304fd040e03690ab00b20534285803500da42ac15790bb264249949bd8091a1fa40cc6768ff480f33fd4102903280e74a449c6406d9bf637fc03990d90a1a3ce404890cb0b1643bc03c90e50fc2040c7e0857f21f20c240368129028e2eec7c7406d8122432c2868f3900e643646ff8dfb0b1600d427a805f066a094c138806c8207143479c8dff00e643646fd80912196162c877807921ca1f8427a83072622352c09a89111f1e24b49b2834b05b643d203cc50d1e7237fc03990d91bf60244865858b21de1c6c377856f21f21f2c25580791f810246048876121c902460818fc100e643643f981031f82143479c807321b21c843e78091089e3e3c0178147221243bc280820a81231f3c2a281031f8201cc86c850d1e7237ec6ff84d509c643bc396931b03e21854819938d00a6024416a82db05b243d47c78559262515160818fc10df600b42868f3900e643646fd8dff02521d84872813b1f1e00bc3d583cd02f643d416a8347258614a42ac854512c243e43908dc921de186c98d496182063f0403988c78afe43623d5c1031f8201cc86c890123be1eac3f9c57f21f11eae0818fc10a1a3ce403990d90e420c24993827500a60eec8df90328ec3040c7e084ab80e60e362b890d8820700b403990d90a1a3ce402f833504a609c4183804f0fe63e3c0178103025204d487284fb0ade43e43909327121e244491989d1079a05ec87a82d5068e154403686fd0ffe1d843c941038a1a3ce43f98f8f005e013c183802d00e6436402f87ab21ca081c8778961095605ec4808905118e24b4081834b01421f6c3f190f521fe1bf44338aa7071a005a255c2d505b612ac87a496180e643642868f390a02017c98d86a90e5a439402780f321f20e1c9b687cf0a4a024416a82db21ea1bf43cb47ab8a1a3ce43f98f8f005e013c03990d90ade055487c8721264e243c91983cd02f643d416a855101d602843d547f3809e1bec03990d905b251ac09680a3120238b48ef8531264e20ca286c07321b21fcc865896109ca43942b8850d1f8125864b090ef0fe6432c37d804900e643642868fc10ae2439409e8e891532382c87c85290a5e0b549bf90f492c31fcc86586fb003e012403990d909ce27b41958833856e43e23f9c04900e643643f990ef0e3620cc993931121f221fe2bf8fc09067007c48791df24662ac4a1683cd09aa3e3c9b290f48fe701cc86c84f30e021cb402487f31f8215c42bf90e521f204f49938915136e07c445b8ff515e240ca3f9c07321b213cc396801f03e240cc667851390f242ea286c3070a261434877451380921c6c273872b23be2ac2286c06f066a094c1388e26856f15bc87242b58ade43e2039c25314a601cc43c833504e20ada039c07314a61c9c02b850d219600b426b90e5056a42ec289890f0da748cc2e8c7a90ba1144e993887f21f215d47e0450d80e6135452980350e0212ec2ef9321269243f44198ff484c315d487c407394a61c9c02b833504a6258479c850d21ca09842898073219621bc9f490f505f63e3c6de92cb146224048ef932704ee43e41a087f3177901ce52989611e7212fc03986d292c3007c5f090e512c23e3c09b935497c3007c5d0c13d26a9258600f8a5327d2432c37d8605120225841e6825919c243d416a852924c1294e8778a5321de1c9c19a825304e2135427084dd09b23ce487290cb04c22e8401a806d285a01644808fc123be21fa5d0d0ef066a094c1388f8f14a6135427084d91e72432c130802f0a9601b46c99511286e1a5c22d85ff090d2ac600f86ef115e24044dd807b04b20d1c3a24a538dde4b42451d3111f81143628688a321dd25be3b48d3a8a1b4fc47e0896f1f1e00bc3028147120225843c090cb0a1a4d9487a82b50dea0f3416d90bb0052095c7fa839727c643f24b7d10121f2113c865850d12de446c0128335079a4f2487a90fd0fd2219c15a8c5e92df1c9c4b790ef0fc643fc433860521fa24049e4496f8fc22e82130c72702aa053c7c78fc105b2009443f8eb1228e243c29490cb24662ac47d490ee80e709847fa80730ba321b487e42618e4e015c2e8890f12de09e41308e0e8417082c93286d3a1b20ad43699032841709c415a90bb24be40cc1ea83bd14a6082c87c856f0afe439409a8fc084170cd4138879b0612082c5f090e50ae20cb2105d10121b23a2479c87cf0e4204a409a813b1f823e3c017820b2196) (q (ReplayFast.packedGroup 6 0x4364748813d026e439409ad4491f1d024602190ef026a43e438a80c521ea1f543748077211201ac7e08ff501f615c43a290e5138622dc0484135818a43d402190ef00ee42240358fc11fea0a4485d88c709c21c644ff81aa818b01dc844806b1f82010c8778ff5018a43e414890bb03f615d487284e90321031602190ef00ee42243e580c5116e270c09a944121c904d699a84d50e91031602190ef00ee42240208ff501224d8c872409189d204f403f81fb052242ea03bc06b1f82010c8778ff5005201b4377909b00ee3ce409a90f50e0e02444de9233285a3ea490f8f8f05aa42ec01d855702962ee48728e8521f1024679c90ef012243641d480c521ca1f2c13040919e7243bc07d857f012104d679c806d213643bc0148253066a1f541e68909246622dc4de80c521b203ec27e8b9b0e2a40cc87c958f28b103ee274857121c903162708d2080ef43bc03b9233137a03ec87a87d5018a04d486c40c5a1ea43bc2bf80c481f701b484d86ef1bf637fc383886f21ca34ec86c873b044101dea168fa9079a3e3c16a90f50aae4c4a035c04321de01ac84486ef00ee03ec79c84f50a0e4364872805105de34ea07dc07709aa01ac844804321de3fd40148045026226bca2a80fb116222dc7c790f52466270c38385571f520b545dc8091a1f21c543e584fc80ef01ac844806d2136010c8778ff5005201dc181830b21f2024487a87d5079a48cc4de818d1e7204c407d418d9fea00a402190ef1bf637fc14e907521760eec09a90d9247632c42fa903321fa07dc88841358dde1c643a140fb808643bc03590891fea00a41e68909116e1f54036909b15e2509c8198cb121b10246035908900da426c02190ef1fea00a403b830b21f21cd418186ef066a1c1c9b28f8f025a028ca1682d91c5a242429488b70972002c01a828d1e720b0457883c9206501de03b8f39008a04c404890f526ca3e3c6a594550fc21f2c27090e521f2031e2b790d881231f541e682db148901de01a80911f1e4d9403b90f521b21f541e682db120a48cc49689bd069604d4872856f018b1ce487c40918dde04b40518d4b05b238b43ea852927ee43d203bc7190dde4d9487a87d52a860f32035c04321de3fd4387806b004600747c78f390526426c1839311122224548ef89d112ea26ec03b90d900a2439428393cc80d701ac79c829300d63ce4387804321de426c1839311121e244448a91df118227444ba89bb00ee436402890e50a0e21bc91b93cd21ea14a47c7812d0146031a03bc04321de1c3c6fd8dff04421ccc87c87cb0cd901ae3878041008643bc7fa8dfb1bfe04c402b81fb21760a4484d9311122a22dc2ad8cfd21ca13542708e750ada436202bc05709aa01ac86c84ef03224392035c05709aa519c457926b008a4e7a02bd467115e49ac556909b026237ec6ff9409246e015c86c8e9100a243d42a490e480af1b3465340439fea37ec6ff80431f82015c855807721b2162c79c801d00d6426c036908904de01a48198ccf055642ea035cdff1bf6162c79c801d00d61bcc137803b21123e3c16c829f21760244680890328cd01de02b90ab00863f047fa807721ca4fa42828f8f004603ec84d818d246e0314844418d81f6426c9f48f8f014604b4294854921ea031c4628909052a4b2c84440fba7d23e3c282872700da422499a923721ea14a416e8eb080ef015c85580770542426c03682ad211101de7fa80572156010c7e081351e72007426f9355213621e485d81ab041622c43659233053e0a5485d92852111015e0c68ff50086015c8728fc10266007402282b1054e0a6c85d9089213602441ca8077116203ec919903304b6497c36590d90417137c10f4057a7d221e47c790bb00460acc79c8091054e0a6c844839500ad06361598f3880af426c7e0804527d23e3c2b288b1115e48cc8ef825504b64b2c16a86cb21ea09dc7618c0c80873fd402b806100b2019403190331e72436484d818d211209fc0218509266e43f4289801d07320e0417990e480af3fd46fd8dff0416422414a909b04de436402b8509281217f487e82a721560ab41558f3921760074048839905e6439416f871085e702449f48f8f026e01dc16fc8b5245621cc1f490fe84ff0a9c855426f808213cc8e193c30d9a5022105cff50416426c14d90ab04de43949f485711f1e4364062c2d900520a8479c813700960a7c85d8091018909be7fa820b21360a6c85580290e0209bc28482a11e7204f414f90bb01220e5413f85fd096a12ec294803b1f1e0b6412a89051212230c45b8e8a84ff3fd485d83951e72094c87e83b51a9a2804025821704f3497c86c426f853604a42c790ab1bfe14241508f3902ca00ec9b286f321ea436437a82db0a31082e03690ab0416436427991c30afe182c87c8721056242ec98086212065082e03690ab05663ce402480290e0237ec6ff872704164394406815127d214147c7857521f221e485d826f21ea1bd417092cb0ec60bcc48089b307760ef4935881d206615cc2b584c71cea182c7358279096a4a543d14279896219042e4426f8a0a15249f9890a84171c9c03690ab05663ce410584df2899063603690ab05663ce400f870100160184819850926924cdc25d8ff521fa177c0fa81690319082e03690ab00f243bc1598f39056242ec10584d509be43648e1857f2692) (ReplayFast.packedGroup 6 0xcd40628f8f057e006c01284d5008643640259455211201ac03180671f8240cc0fc8056818b048c02180c482470cd439f806f057d03fe8198ccd1f81031686c90bb01fe01ac03380c481ff0cd439f923481f7140c872406b815642ac02190d90e32009426a8291217601ac7c7801b026e49fa035d0d900d6031681981f90e32009426a80410a0639bc87290f513fe1c42035c041007e05b400b85ff041201aca1540ab8086436438c802509aa01046fd80ab21f21cd418f828f2112007c28190e504163f04062812902723e3c666824d25ba4b1a062c01f2a8d02ae02190d90096009402085ff0a0643946a083e70dd23e3c0ef90f4808713c4012c041007e4f8c87e86eb0086009479c80ab2112007c3d49233137a0314a5390f50e7243e407f874925da1f4c07d40ff89c213a407dc2b721b103162ff804081572c54020409185264222012c02500824f8c87e80430dd600fc2ff8299112e5024a5390ab0a52422487a87d505b60e5c12b89052466272c4de877b0da21d0a012c04127c643f402186eb213617fca049089004a578c1a790331e7208140484025808217fca0490892136010c9f190fd004a3ce4270801f21b21ea40b589012066477c5ed4025a13601042ff8043042202448198bdb121e48cc0124091807e05b402d80c5002d00960208211213617fca04908900da42ac01f94a721ea225c02193e321fa4b2c0128f8f013e152c0484025854a054c8448f8f004a1ea2021c04100862c548444043a17601049f190fd0dd600fc055804321360a5c14e90ab1e72007c2ff8897294e14a487a83cd0faa0b6c4829233139626f43bd86d10e89031601f889700d71e640784043a17601b485582af1e72012438d80ab008200fc6fd8dff042617fc44b94a721ea01ac021854b0a7e151c0b7816d1f1e39c481992cb1786436428d8900815701046fd8dff0156426c03690ab055e3ce427084e921b2439410985ff0086225c0b7853f0a8e39c2055c0411bf637fc14e8f3909c213a486c90e50bfe48ec65386150ae215bc431889680d73ce4024871b003e01049f190fd0dd6439403c87d313d65002021c03f0bfe048c44b81ad074a152c2a3823c808303ec86c806b018a40cc07f80ab21760104855804321de3fd40a790fd286233b40818f38829f01ac07d90d9015642ec02190ef1fea4c842fe8f39281213840d58f95211101ae07d90d9015642ec02190ef1fea13542858f39009601aa062c0c501ff010c87786ef0dd6422426690fc818b03ec86c80ab2176010c8778ff501fe422490f8909116e031487e93211e7213840d540c5815642ec02190ef1fea03fc844921f246626f407d90d9018a0104855943120763ce426e803524ca056487240ff81f6436405590bb008242ac02190ef1fea50c41528f3881f7031405590bb008242ac02190ef1fea37ec6ff84f101f642241479409246e426c2fe85f90be243f43758ced206607c4399938d1d7643e46068fc10ada013c87282770f92271207dc4f1018a02ac85d80412156010c8778ff50dde487c91989bd01f63ce401a932121fa1d0c07f903319da040e14c909a81ff49940f881590e6643943e490f881f7031405590bb008643bc07d909b029e0d3a07dc0ab21763fd40fd806f008643bc90f8909116e240446c84f1008242ac6fd8dff196248ec65390330c1618540238169098a2bc40e480fb025227ac1dd856f0ace42a490d88632461031605590bb008242ac02190ef1fea1c6438d871521b2426c87c84f1051e32c46538299063e4224819860b1e72486c90f804703ea05a41dd80fe81570104855804321de01dc02090ab00e63fd40629089031a064479c8049015600ec7c7887121fa169c4808909116e059c9d190e51f8218141c640ab818a422402190ef031a064479c80491fea00a40208df91bfa087c7c780ab21fa1c2c2fe84bb09e2140c86c90e507ce082c7298166815701247fa85a71202242445b816721ca140c0558102843f0314844804321de06340c88f390dde3fd410f90fd247e169a10fc04321de3fd4014870b0bfa12f425d854b09e2439486c807904163f020c8c041055e42aa0c6c0c521120104855814f055e3ce20a7c4d5008643bc138804909c213a486c90e5015600ec2b78f8f031a24048ef814f04ed06367fa85a7259643f429590f4815701048558dfb1bfe356c87a818d05aa0b847c793cd0a96055c36c94372a2202ac2fc861b09a5063602190ef1fea00a41388fa91202477c13b856f029f15c4606414b8db212e2062c041054642aa048c05f21ca137486c40778e3601ce14b909a80d74e940d5404180e643640488077211201040358fc1008643bc7fa850b264243f40a590e50fc21374062414b829e0aa414992652176426c6769032818b010c8778091264243f4375807321b21c643a289bb012201dc8448073018a436209ad2a7213503161498605213501ce0488077211201ac7e08dff0e1e37ec93984f5246e1a54039409180ee42240358fc100863fd46fd8dff1e72007404880c521b204d426a94090bf217c49c641358ae23ce484d804921de439409e807b115e477c13d87f2818b3ce4048909b008643bc7fa801d09c203145d090e4818b010c8778ff5003a01dc84480c521ea3a4409b8134818b01049b14091808643bc7fa801d00ee422406290f50122))) (q (ReplayFast.packedGroup 6 0x9487786ed25da1d1c04090d881f7017479c8021135e02962b88fc0810300948778715056901ce024807280f3009403b90ee80bb0094877805d21b21c6403c909b0036432c149829d211242ec0409049222e3a02040d03300aa0094877801b1a6e432a02ec081215601e484d8ca7004a43bc6fd8dff05260a7484490bb01f63e3c02e90e50fc203fc87c85770c36029400d90cb005a009487786ed242648cc38f921f04b6177c7fa838f042208d40d740ff804a43bc3f0801b21961c549cc910913763f044e7830b0f4d017604090ab00f2426c149908901f63e3c14e90bb00ba0094877801b219615bc0aa90f926f64e646bf8ff481f70094877801b2196504c22788328103040c03cc07921120a94855808121b203ec9f88fc081f70094877801b21961bb403c9089054a42ac04090d92ad643e4055857521c902ae01290ef0036432c376896e810301e484482a5215602ac0408fc08157006c865802521de1bb4103804f21ca27b415a408180f2422415290ab004a43bc38d801b21961bb42bf90f913da4e641848053137640cc8ef8275077646fa03cc02521de01e44de806a80f3006c865802d004a43bc9099233195a3ea429482d500f202043ca90f4810301e401290ef0036432c376802d2466096c7d492130e3e32b403690ab0e3601bc7d387750a6a1dcc38b90e50b9e0df4410815911a205145334079804a43bc00d90cb005a48cc7d486ed04b6484c38f8cad00da42ac38d806f00f243d47d387750a6a1c5c87285cf06fa20840ac88d1028a29a203cc7bd00da42ac01290ef0e36006c86586ed0fde201c87c90e519d235847c791091f8101ae00d91052195015e00d90cb004a441c8774043841a3492012c0571e720094021909a80af015c85d806b05564222035c0252136015c85d806d056242aa02bc0252136012400d90cb0042015c0358915116e25d403e81f92066497c077405780ae422400d90cb0042009484d84db09ca4364872925f0ae20a9c81990ab199e3f02035c0572112009484d801b2196008403c8fc100d640cc667827e80d701ac13c407980d6436402b9089004a426c2bf90f90eaa09fa035c0572112009484d80490036432c010898919b64d348198303077601ac4bb88b900f201f403d8ff503e604a401e816d01023b940f3408180ae42247e0813104fd01ae012813480af009484d80490036432c01086fb00ae21647fa806b116222bc909923324d605ec12d87a905aa0e441c980ab21ca02042b880efa54e4362040d0fd0dfe0b5400d90cb19c214a438f926b23be009484d86fb1bf237f47e080c5010243d416b87710ade43643938cdb1c1e26cc18785cd129a2082062d09b21f230349b840ab8036432c6708529004a426c03690ab0092008467987051f1e43d401b937f05da43e49b78fc080d7006c865805700421314819925f21b2009484d911b0ba1015e012909b0092006c865802109b6139486c90e524be15c4819886d077a43f43d4890123be09cc2b78c0c804b006c86582a1052a0a6c14f8f39211242ac85d8021004a136c27290d921ca497c2b890331f8207e4a3386d3116100960558ff50036432c14a90890df60a8479c8021053e42ec14d90ab004a43640258e431f1e03144589213246633841e6817b00ae14a487a82d500d64dfc66990f8818b006c8658021135e131407f40578036432c14a90890df60a6c85582a11e72009486c804b1c863e3c01083cd02f643d416a855124c1009600d90cb05423ce4010829f21760a6c85582952112031445888b3242648cc4968ce1079a05ec3d4852921ea0b5487e886726fe43fc87c87cd08f6015c27c802518bd015e14d90ab052a422400d90cb28d63e3c0558ff505423ce4872806b00ae0c2c1a640c581563fd400d90cb05423ce4010829f21760a6c8558295211226bc2628fc1206615c466690e5089e3e3a055c01b21960a8479c8021053e42ec14d90ab052a42240fd8287121222dca338fc100f243642b890e500d6139415d407989b606aa035d0e51e7204f414d90aa80af006c86580210df6096416a84e5093e14a438290f526fe43e401b8fc10f02029c0948e8d01dd009600d90cb101a1ffc855874121e9006e00d8f39004a43bc02b82a12135015e01290ef00363ce4021c2b3055a42ac0369088804b009400d850b1e710106149909a8037010400d934921dd006e00d909b0086436401284d500de015c8728079211201ac148806300ce42ec7e089eb2066014493d8d0c80f3006c84d804321b21c6400f820b1f82018c0558dad2155015e2818024803700942818025018a14a402b88b3129e006c26a90e500f2422415190ab0fc20b4203cd0e5018a015c45791df0e560c0c45b89c3116248cc00d871b004a1354037806d003e3ea427e807921560b543de87dd0fa643fc87a848b0aae05741bc40c580ae22dc4e1802509aa010408290fd0dd6511202bc02509aa01bc02b90891ad2140c872807913d5015e00d802509aa010438783a7054642ac72d8f8f00ae12942a58d5121ca07cca314057808217fca15401b8e36009426a80412176006c1a790ab2112031402b8f8f05d62e3487e903b137649ac26a92a709e24362062c71b004a135402088af116e477c4e18bdb207640cc87e816d020a2e348e481b280af012426a816701f5006e85d873f00de) (q (ReplayFast.packedGroup 6 0x84210ac10d2a39084e23991128423488c9ae41df821a077a106c05f0eda49ca105c88d0fe108261f8924e840f0ddc90c42058d264bea0f3c0751a0d077e0839223109d072621091e4838712dc25a800b0ed906ee33085e88367063c9d441ad888e0f8c9d78d1083571a4c22d91c7199a121a0c8c68b0302178c9c8418d8ede20420c5c383253105ee35386930d9105ae4ae898c82cf0cf489b4155813205720a7c5ed0ca617ba09bc38307e251446c4924e826b23940a24131858e108c1c482f9037239e2091d5d51919041619f888711e9040e2d5930e81ff01948e140fb9a063e4c058407794fe278202ec05d00ed03be1a889ac818f1a9ca42853c818b1a845c040ab8d5a147c34c8ee5015610c42148d3f0a7902ae1118d350cfd029634689f08143116c11e40918d4a16ac9da4081810202445448189158502460bf8185164d02065858aab0302307203fc39b106e096a029c053269d01f6331853c80f7116449540799f76475c8e04077933a3e22039c0db0d321ab408a8cc280db16bc06d928280bb08cc4ce85e080af1ab49b6405190ae0ec2024d2950cfd011e35385bf13a501166498919168d010640c8765103500b608f8119002e5214aca40258eb60d7415f8033057100860b4804d1125006e02680a31f2d000601290ef0036432c00084e71e72138c87284d921b215bc87c80810dda008484482a521561f2c4e2802521de006c865800109ce3ce427190e509b243640109089054a42ac2b7802d0c4240cc70f8040805b0094877801b2196000427190e509b2436426a8ca7213615c44514021808a42ec00084d50036432c01290ef09c6439426c90d90102139c79c8dfb1bfe00b4023820d042240cc7fa8169243e0e54480890723be235c90b818b213608ac65382990ae2159c8558fc10c3600840268f8f112600bc0aa854f014203a2023c0452176000426a801b2196009487784e321ca136486c808109ce3ce402f8d4f1f1e0084855829902b2426c9bd809f1fea003c90f890123be485c81986210ae24bc2010c02521de006c865800109c6439426c90d90ade43e437687cb0041011601290ef0036432c00084e71e72138c87284d921b215bc87c805f09aa1bb410a82af1a9e42ac7c787cb05524224010d2b705b22414496953f0149000600d90cb004a43bc0008f390042011c855805121ca011445888b72426270c65683011ff2127429490f51f1e3f2c87f404580ae42ec012801b00020174028851521ca011c85590cb1e72008487786ed0ab60f1c7e0903300da012484d8045051e43e484487151d061f2429887451f1e26f46669233243e3fd2036c025003600040288f3900ae42ec86590ef078e40cc01090e50ab63f0403e816703f639f47c74057804a006c000805121ca011c85590cb1e720084877807900e6015c4de89c3242622dc65683011ff201ec29490f51f1e166c07d89ea80af009400d8047215601e48658f9b21dd014602e84f70036432c0008f39004a04c487740478036432c0008f390042009487780571376270c93588b7135e3f0402385750ae243e486c87151a45011e0008f390036432c0108057138622dc4d78fc1137a484c028909b00ba009487786ed21ca145409e8ff90afe01ec03f8f8f21f2011c742903321763334082406b8e7a14f202bc02521de006c865939921f2015c3f090e50aea0094877805d00ae1f8487284f721b21c6400d90cb00023ce401094351f81015e012874921dd0116022887e80a3006c86580011e72008401290ef0dda012419589ed21ca43e40638769004a01ac877400180ba01dc00090f500ae42ac028909b00da4224019802521de1c6c00d90cb0fc2070c05582071f1e43647e08147014e21d417a805f26264b8c2ac832080030094877805121361c6c02b90ab00ba006c86586ed0faa1d1485c89bd13763f04909860521b213ec8728fa7000227b43f94051804a43bc02e80510e3213fc86c405180ae42ac01290ef00a21f8406290e480a3024402e801b2196009487786ed0e8a4b3c4dd852924d60314872852f038643d47c784ff21b201447e0910926260bd484440918036432c016809080af0a6484d805700ba13fc07740c58a22017203bc51121c9017600d90cb004a43bc376810300ba1d1c3a480ff00ee43943f090aa80bb048c86c81030036432c02e8f390042009487786ed137a270c90988b7195a14a409a8f8f018a43947d3855b21ea3f042bf90f90e2a1f2407d90ab06563a1484d40fb8036432c01290ef0dda01cc01c82ed0786422401b89871fe9031602e8f391376477c09190d9020603ec85580730ae215bc14b80c481f7270c45b812321b2006c07d90ca826b0094877801b2196017479c89bd2426270c45b812321b23fe49d180a521c9048e00d90cb00ba3ce40128baf21dd040e02e8f39004a43bc00d90cb0206048c098cbaf21b1040e08190e50036432c02e8f390042009487788b1116e484c4e18cad1ff23e9c3a485291f1e43d43de87e110be42aa091c10321ca42ec00d90cb00ba3ce4010802521de1bb42ad83c71f8240cc2bf90f90e2a1f242d28f8f00ba3ce401290ef0036432c3108ca72136333467a810583f63fd2081d0bb0036432c02e8f39004a43bc07f89bb138606ec8ef90d9116e0f1c819856f0ae23f0402280c50c42329a07fc01b2196) (ReplayFast.packedGroup 6 0x4860718639017221dc434887310ba014c0ed86af0d3604842c7880f10061fdcaf68a8503724ee40798b3b1716543c56d8c19136a2c8a0dcc6191716142463a4121835e0484542859f0a9e1884091c59f1fde438c859902b073207dc5594121835e1abc53480811fde166409140e390e6217431c81db035e014c35481b90f1616b407192f3276e048408d87f92ade37aa071c6a90c42133c268853d049610ac08d853929ce038c00b41b983b61abc02980b90d521a6c28c857f101e200c2f0853d049618ac210842d0242046c2ec82fd03720be22f0c2250d521874293856b03c2476c210842d1d8e0bf22bfcc831be6153e86790dd0a9e136425b90c08a9f433c86e84d909c2430401a8f2e8a33089435486210c2a1464125454d8b3e02022a3c03527ed014e318863d00a512ce259854709b220e22a3d0d109ce3cb2259d0bf2186138479540e38ae6038c2b8857f0abe381c25986e486a3151c01a8e2521cd04b6113947080a718e40ed81af0d5e014c10c88911fed014e05c81db035e1abc354860b06a2147c44885e121ce3fdc70080810a9a40d409690db00a643fc430861721e219fc26c85472199014e02a870d12e625dc46d89171cce42f443c90f100a61384ac4909c825b380428f80b90c16186c30f856f0ae2153c00090fb1f863e4438e812d025642b479d82af053242f4980909c8a9b380405c86210c3a436c2a68547219a136426d90f11e764994159956e86a31abc47383508433086453b45e18b3e168c64045d7880a35ca165c2cb05f9174622d84868b9f1a84ae545a5837a33ea2cdc5a30b32323a2c5c25d06d247322bac3dd14b1076e0ed8a8483170fc40c540a1819e02822b9c78d0f0a1b922b6c68314ed159643488770765156e00292e08867463431188e123010bfe44882ff0866580c68b45598aae2ae41ee8ab48aaf0f841f18c108aab1944a8a81448a931b3414780b88a8b1b6442045398bae55e228dc667016114669c6862a84bf116c12f41d783ae338a24fc4431af5033e067849e83b718c40ed45138d0a324a0edc1db0c7a31d428c84630d42472411186af2b822b6c28989a523aa1aec6878fbb048e06dc079851b0b3218e450e83510a6b2124295884d0f623472295c7830b021d4c335451b97f6391c6244519a392143c284c4630d42570456d86a90a2626944d589b123aa25e44ae86390d763eec65981b7182230b46138c2110a2142425f862a8a27275c35c8599190d143e22d86650bb2028424380df0361143602f957a8a13126cade41db8c7a076c5c54507888613ea1a8c8912ada439a0edcc7503b60d449918c3486a30c3c61a41dbaa52472422d8505058e076c06f8237007a0d42282c19715b61406659895b130619442cc8c9286a30d4417b44fb87c6184a187c6ab04c209cc9b384fb061d13f604f926500b2092a27dc42d26524aba0edc6ab08ea476c29e81db1d3513e631c8c60892f164424b430f861e0782139c26104e513ce35088ad1a1d13be1b2948a89ab004c00581b0899b343c07c813e898f1ebc40b44c5a84a52fa25ec44307c6061423e8e871b8512e600984d28963147c41293de89571a1424d86b511ba14e224fc0df002d0b9e22285a30d0a02fc3b9849f17e6196429d898512ba2484173449f888a269c4d8891b12ba0b9e173841b14a90b9e05f877305cd127641392d489170fc489642218ec61bc41e1406b88ea0b1c22d83e900d6088474d8ef126d6476a035c1cb031e01aa244c88d2995113e225823087e7166470e43e988b656b21f3c0cf0cca4ea4778817283a30d4c3bc40d18d5a535c34c80ab27360344661413788ae08941c181d108e6548c7cf95e1026d0f369a9952487932bf464a43c78ede52fa1e1c7a513a2252a1dec45f18a50ea64409256874f118c5c243a59c46290a1c9c2c929090e463c59344871b4f440f443818be23aea1bec07513dd0aee4cd94a7245908ce22982ba80bb0174119434f80ea566a1a6c07528210d2e1b282dc863f50dc44b939c8603116c69e411f88c22ffa08cc357058e116c23a82250f6639249c387af065e365408f811906023b42072c0e523d50c3e2939368860b0cf423082c51b0228fa180c66906410bd619e889885e74cb445542ef911a0db424942ed87c238ea097cd2d025e04ee096813b2b990ba68fb82f70ce60e2c17442eb837a1d2a170c78b1f6d0b7e4218aeb1b76306a063c69323ca121c01b80a788e6031c05393a682631e0c098407da64647a4a6d819b0cca033c778807d085605cc9d442dd88d60fcc4b242db801e1772068c0d11de10b6607f881085af22ec5f942d1911e522215dc36d056f2234ab242b59a0656aa158c25d29710aae38584b4854f20fc41842a390f61d4c41586e4853f0b34a42429d90a22baa14bc24d23b50a4622381c50d4632e2147c51f1bb1059e2308166851b132428f85a92611042e34c85bd0446147c354830d095219fc08581110bb2005a13ac46f0d5609d43bf427fa90a092213dc5a91d5909e626880e181a2038400b40ab823602aa13bc45b292d09d6666853c84e74c8c772426f86de21aa130c5d903b6064c9864259948232ca12bc88719a107360e681d5812e085a0e6c1cd03aa340a12accb7049b04340838016846b11bc8ff422188ea3a6c124421f842a11cc34b824923b607643378d0301f6)))) (q (q (ReplayFast.packedGroup 6 0x195c32d865d0c62320c221837b1936061424d85e9131e265c4a188f312660b0c09d839d04a62f5232cc6310cb1096612c86eb150909666028adb0dde31d4230825917a61bc66498d8b168d09660d182588ddf2b6c63a86ef0c62118432c825984b230d2377cadb18ea04544fb8ca5067e316452091c08cb316e408a88490cb2161c88e84cf0ddd196642487b10cb214ac31c84b68ddf14e429546ebaa521a32369c1811a291b4619b8a9c8ab3129c0d683e10d990c3e56d86050d56014c1b786b51352238c3688b4708b60364add81a3046e326ca948c3502ea156462c844306f607fc18781b704a614f42168bd48da31ad44508c35134e233c05693910166326c41f84070be91b3661a818b18b11b2e1f08c548d37118419b946c88ff060460a42558b8a559a0f0c44508fd068e35582610346034c064824d03c2092a0d1c6ab04c2068c12a81e1049a143a0d1c459034608da346cc750102065c6498bd315b631641a18445017e0f8423e8959119a19ee1a786168bdf02045e9459b8c62570229ac53517da0d1c5c7453586820ce45d9451b94222fba287d1db085a146c66144bd8692349c1a18b9289674b5c553443fabd2037c97c439f85720afc019809e865f41e460f90ae804f0b1c013400380060cbc21c408181022a121cbca830b2e29d21c2c5f9070a1d2a1c5c7650e521cba098c3971a31009e1448131004e10fa197c76f1da904c61c5828b02610bde1cf82f684bf345c8f941a19926386c61a40818a6a014c43b894104be014c446863d0c720cbc28781a108a621dc246845d085a10aca5a8631167621cc43488851a0a020497f9581013e017c354851f0b0a163c2cd84bd0bdd02060d78b3b05820afca04921b09662dd4563808115c63fa4339c1f91e19068635785c911ce068485192ff277a577a336c58f0b9d19ae36c8fcc8cc3453432f91a90f9646ba32fc7c50faa46aa30ed47305f517d612e8ea123e506860d08e511b264c0a2cdca9509e62a9212fc25f00a622341b6859b092917be32889a523aa2d643508fbb17cd178ea53924884bf097c442853484bf143c029825f08061254029825f0a1e100c229848d085621a4682458185fa1c2417b425f84be14d628792bb00a5143e1b2805284bf472412f42cba65e1eec2b982ca84bf014c12f88771281079614481e526f1132633d93150171097e318863d0a6a160419795c116b2143c2cd86a10d7226948ea86a900a6114c3578365091a10b422e825f0b9e091407981b70bc6134426485c9013e06822f1c85d0c55166e20680528b03168c2cc8bf68a6b166c19795c1097b13cc5c5432f80a611bc1b2845310ee1232029c0531509037e2258b2080a731d42f780df0f16014c139c8850bc5037e2f780df171609cc61a84630c62115c3508c930d0a16643a586b5036e26948ea82471a1e03cc6028535058e1ecc1ab938884e7037c5c585ef19261a142cc861908c61a842c08c5904e6301416383570f6a11c41978ce70d6909ce231833d097a09ca2c0c4630e9606f413944ad88c617d2187c1850d6a0e7449989b081bf324c2f79229180a0cf4230861d186a062c62c80df168e111c89488cf12aa11f41f082738c7a2b6a06fc30f0c62212422b80df034608fc32c84ad099e09cc98b44ad8a5612b42c046598f6235f429584ad895a14e230ed229180a118419e863d15b612f430cc631193512f625e86178c72320a2fac33d0be918162f68c748bf3343c350889e8bdf17bc63a45f59c66343a2f7c0530bdb221c65245e38b5a153a029c05318e9178661d8c39093630da2ecc79b2a690e461ab83908aff206440b874d0f05075e1c1885108e20fc40eb924f076654ac078405380a62a122a7c36927fd14e625a870b15d10ede7018e010d99014e3188052825f1a1c0978b8a86a3117c5b441db84ae2e22029c1db0d0e04bc0298b8a85ff15cc72040538a7248a402941238932157a029c53900a6062c0cb805303b6111c091878b0c7216b417f88cf12aa120c19e8bf5134e360a17fc68708ae1abc05686bd016605d49e2855f28120bfc6c78afb076e0d448f14123888e153c4d389b1119e257489481230905153e328863918f114e612785388a9b1d7c6b3453983b6111c029818b032e14e44d8895d0a9914e6029818b032e076c22385390a9b120c1a4833d180114e64aa88cf03b618f429c939115b514e632885a3193114661c1885108e20fc47fe41db83b62d1a284c33d13151416343812e8a031a1c59041b98d0e1a0c58e416798da3064aa88b22827730d464d9551168d0486a0482fa80c3147c2d6858280a718c4030805303b606e409d85ad0c72439c2828b3b0b3e0484630413b83b601842828c7503b606e4030805302ce0d5c856863d16922e2c231813b15b62a8c0568501162506e603081db0a0a014c03081b90c7216b40ed863d035e439c2a68ff68373076c0308509037218f463581af157e3fdc0c081851611142603081db0a0b18f40d782191fed06e6029922903b606e431e95290a090186318806082cf2ccc5a3812f16fa059c5ad41b99626309c0b38bdc82470cf45fc40618c7a0182090cb75025e2caa071c59f18f9018602981db0c7221a443b80e3024216b40308a85035e048c64140618b5a147c59d86a9036e1884979858301e601843da87f92a1a4b1c97f8e4d144d) (q (ReplayFast.packedGroup 6 0xba4663472d87f60d6c13e809b2ab114ae1f5805318ea14ac382c6850e2d14ae350868510a214ac35b4027800a009a295c9a523aa1aec0db892e87972dcc4438b88841308241f58b8b0c0a014c29583cb168e1a845e98ce511d247547dd86bb18b218660db8caa87972c84029852b0d422ed41e58ce48a571a84029852b168e186447491d51f761c1462c4619a7221862295c053164214ac60b86a10bb60f2e1e588e88a570d8c442852a8e4f269c4678ae5272233943188b4e879747547dd8705187908261048b8a861f0fc41e5420987d6014c35086850d6e0c3c4288208861f1a844d289a713624754467895d1f7630f435d830f162d082623889a5134e26c48ea88cf12ba31d423186bb196606dc187820916251c1608b955487d7014c562805307d61c145c58b4706be1a8423688850926329461a859712791c165c5805307d622145a386a108da0d7c2498c350bb623a48ea8fbb18b221441fb82b70846449a1f5c05307d62e2c5a386a10d0a329416b8bf317a6269c95c88cf1a2230d21f5cb8b00a61c1434283eb16022c5a382c6a10c021a1438282c70d6e0d4e4d38d4506a51c1623694f08d6726944d391d5119e3eec382467b9a2233945d2459b934a269c8ea88cf1f7614e66888c1087d70d7c23694fb056d0d4e4d388cf1a222e92198c3eb06a50bde05982f6840f1dcc2cb8207123e5302103c685130625443594053980a166c649820701021c9c442805306622a1429c8b8b17a619ecac68b468cf725a465245399aaa2f4a198cadb00a60cc429c84550e822e2a29ccb47040e020411586eb04b223bc4668539150a0ce433d4539840e17ba198c20701020cc45508d5514090cc63938885040e020429c805308d20cc41758a591aaa2eaa29cc63916350cc604086a1066214e422a94cc8a732be46aa8a188663096447491d51a3e14e4198425999ca2f4a119c6a10466165c6198c5702fe3b72119c6a10e9624f40de8c10840f324c029872d00a61c9c10382330f2a0dc412c43d399ca030ca1c4259994a2f4c19d8773214d08ce2348adb110a114c1b59565194a31642cb82ea840f1cbc0298727110a2b6c234874508d208cc10386a106ee16e431c8c450b221ad44d291d504b2091a103c6a106ee11ac42883f7056e081c21183d3036e09143a188f7119e339431c8b2c846711a45e9823318b21d160de87430c2d14ae2dc86310a551d0e2c8874a8aff2bac0d7434f96ae0d3a29cc3f7299114ae31c88490a7215fc3d8852a8e4f324c39387430b32164431c8a688e8730143938053150a17bc05f83390d0a13cca8b80f30efe2e2a3a0c46f1c791cf67c8830b817e2b7212cd0a30616096239dc87510291c9e3938c048e6b0dc4a5a47278e4e1cbe029872d93722e2a393c7270e571a1438d472987a6108c2484727aa522e2c029837100a611ac42883f70d0a29bc0db83d3084652d238fc7891c811c6e56d87179602316232fcb1916022a3a12cc0f304b2428a184c3712aa50c1e32f8dd71fb20c247eb4259860e0962384c70915251c563b98b528e231dcc5d4470d96023152384cae7136a2d7a382cb1919ca2eaa37fcb5519ca2b9a379ca1519ca28da377c0f328411bae6d28a19018628ea346c33906822f4233ecbe916022d6a32fd151227a0c1c7ee453583ee3322029c05319250c8e44383228523119c14842b5801e0ad2052c343014906ce0cc81b280a714a402944bd8a6a04a425e44b3a65e12ca170c36905c1156e3ed865e87570eac2ad45d39102174a023c691008d19763028ca281bf110c06f435188c60d4227ac0811941083627a820c81df0b1c07745d588e2369a1a9c3530ba910e62388bbe85ef2504163846d06a610e422982f68cb71bb46e4465988c632e232bc44d1a150f2e22b83ca8c571a8c464461d8d0e1ad2195c4e90655179e38e87a08b9731ec2ce8c9080a718e402985598b22320a29bc5970b223202275c46108c62d6a151c4611491068e22f8c56831b1a1c2238612829f1a849374053980a014c0d184eb19262e2c56d86a10d0a1814230874b0bf21ad40de8a85134a269c4d58c590b7247544bf899112f2091c0798619036e214431c8c830d52221424d814f105a06343d687b10a6e0a8c61a44eb80a6068c55f95d72336319c5b884690e9617e435a81bd150a26944d389ab23aa25fc4c88979048e03cc31886050b721aa40db8885187a31ac428863918c2126c0a7882d031a1eb43d88537182e0a8e0c285e90b960fec151414f836e179c0a785cb03ea18ac25f84ea8a6f214442483f11afa1d4c43d418d90a2357c81b8d1d0a2e1494151853710f20632029cc050b3631d42308adb034615645c586a12b9a1ae407989a5134e26c48ea88cf12ba091434d830f168e2f4c029836f01b239fa2acc46117161a8435c89a5134e26c48ea88cf12ba3eec122869b061e2d1c5e98cb3186a116402980d9194a0cfc2428c5907b60e0c12e83671f3a1872187c4470d7a07dcaa6425982c6438483a90948347068c0408a850d1a0eec4fb80f30c7231d456d86cd190630145e983e300ea118419e867d147d068e12c811513ee18142dc8c75032e2b6c62c8c93180a0f84342830f17a6111419b855908fa2d1c4aa81a3186a379c6f19598861f096463a8c930d0a2b6c08a89f718b20f840cb860506de19641878639186a) (ReplayFast.packedGroup 6 0x1d14149815a823f1a14650869f0c26110c61a40fb81de01c43428053023e069414182590d3e1adc4d291d51c5e2a1407d8b8a84b30e0c53e8bcd04b203ec174895b13061ff44eb8c9681f7044c31482151ab2198c33781d901f60c82174c4450d0a0e9c5c2848107b62bbc39681b70e8631fa141c11f0d0a328434f86b704fb26c44ae8c050d362f4a0d2c05300e203bc08f868519421a7c35b89a5136247544ae8e2f050606945248a2914a228ec1f18485068a009454141a584fa2e2c089835b034909f6ada827c8507118434d8cb3174909f65aa869b16b5047e342845b023e1a7c35b89a7132209f41418cb514f20ade1c183ed04ba0ebca2f8d0484fb047c342869f0d6e26948ea8e2f04fa2a141748113171509f608f86850d3e1adc4d291d51c5e26c44ae827d14a20a8c659427d84fa322c659427dab6a2d7a08fca7d04b2047c13e8c2f050703641b383ed04ba47cc68b82c91d6a020c14194ae823f047c1d3811305d10966ada80a881df01c407785990ca2269c4679129168d03be5a3807100a6096434280ef056e328434f86b7134a26c48ea893512ba38bc187830114322b9c5828b19058e11d4089835507c2117c0e083292a9e09c4a674301888e0c0418dc45f18b10c0635b89b112ba0c02187c69f0d6e26c44ae89a5126a11841878415088e2c641f081c123820f1419f8271108e2d12187c6b713622574230830189020b5e1f08c58856f155c15b869f0d6e269c46782d708be14e458c42d78d6e26c44ae8cb30c26111c58942b7877a0ada077c0ef19421a1434f86b7134a475471782d7171608947238c0485af0e0c2308b470d6e269c4678457088e1af4309817507b652ca077c2d70d0a328434f86b7134e233c180831b06aa26948ea8e2f06c232bc0778597061d0d865738d1116bd03be16b86850d3e1adc4d388cf060226948ea8e2f0e12044c077431b94a2176c50c430f8f6a30cc2ed8b4486032f742ed8b0485af1a1423082b70d3e1adc4d8895d196630d215bcc2f1b822d0214fc3931aed021634b80d908b60dbc042427d8d0a141a038c07118e900b61c183ed225e5214577402587f60d7413e8025005a26b414f9556848712fc41741a188e60c02038c2d70d5e090c542859903421e5418d90df21ee172443984f70a06144487490d3218a01c479941a1834211543a080530342328422a868517160c3c5808361056e31621a5c1c1037e2da2121c1a1069611bc1b2824286970d2c3958b8a8343014c0d08b4704b332844fe89a7119e09620d0ca850b321a1427a869f0d6a269c46781a1168e24340c0840319360d9441f848a8343269c46781a1168d106e23782ee84cb09946c4407180e234da16bc2d718ea26e4029841b0e0a2e2a20dc45508363284187c685061e2e2a16ec37105b9122e12e85f513020ed21fbc9a7119e34442cd8b5e86bf1c6c5c5433198ae36a45c442d785ae0bde4dc8c7485af0fdc029848b18ea02a416b8b8b0d0a1adc4d388cf1ae209b432f86b30b36104c33e82f704610b5e34280a90d6e269c46782d717121bfc2cb836b239e1c2216bc6850d6e269c467826d06be2d1c34282d71a2230d4602833117a50d7e6018b4506be34448e78c32891702a43428c9f18e22d045c28bf305ae26944d38bcd23aa233c1b58fbb1a22314c8e78c2e88370d7ca5a423f996a31aa11cc24b0cf2056a0d2c47323b609243318215043e076468189f302b600c411c4085834a08fc0ca808524464abca584085822202140af43f79b9631d2187cc0504db11a46b841e59c8e10f418741dd90a211c4111845907e210e41c18849091607943dc86e503ba393ca28826d002e0ec416683aa87a7111c34386a108c61adc309853515c50bb6231844505d9014e0298c92829f233c0a7434f86ba204a104c773068a0d3a029c053049e08221a9c3630a490d3e22288eb08360f4a104c20915b5090e206896484132e2c12186af07ee197410483f706a6014c2f7835d017e1664350868518ea0d0c1a790a30b62320a1fbc24300a60d64aad439786b2554a1a9c2091509090e5c583530412090c2cc839684871a841a9820901021a1402986b9134a26c48ea895d150a090c2c086a11f762eac30c8bb68487014c54286850d421ae44d588a9119a269c4bf86af048602fc2508ca48487020434286a10d7211b44d291d51f762eac42883f706b2090a28bc27d057912863b983470a7605043f285170bb10c6e5e987731949090e13e94ed07a206dc121831a86a72e2c34286a10d6e0d4c104808100a626c44ae84a1150a2f4c2c0ccdd18e90fae23892a086a708241a983eb0ca21664513452b940e030c50d43eb86a6082404080ed134e1c9c4678b711cda223439e43538d0a1a8435b8053041202041a986eb150a31d46968b4686a71a844d291d51f761a141b08601111a0d4c24a83f7162d082629583eb0d5e1974104852b1716014c3508363110a1a1435a858f0a4b1ed44fd42098a560fac357865d0a5608241f58b8b134a475402986a11f761494231824701e631641b18d908a4b26948ea86a11f76014c61e88850b020d8c35487b50b7252ec40c88170a4a1d4c3cb452b8a562e2a3a2c2c717a91cbe5b383e118d2553a2c0c36308e2088c22d82c701b247dc2c083a90f061ebc82046198c321aea174c4710446116c16380d906aa))) (q (ReplayFast.packedGroup 6 0x6a194c8fd25d5042e35480db0446147c2d7810b12c5022e065808b06510e761ba80972b090d6e0ba929e862f0d6c18b42c986ce056c16483858222005a065c9cd1aba10b40e581cf1de2032ca5843299aba04540e581cf0196056a0aac5b302a90c5e1fc955684bf0d9c12e840504bd0b2616494b085d3222c32486350d920a466ae81151b42180ca07924a84ef09dc3688abc84ef0cfc19d8a9684df57c4485881a84ab11646b781931a0608f2061c0c327ca3392121c3dd052106b65438abb03122aa20d0d16b1f4614c48bc418380ce0af20bcc3df02f2344203fc6f900fd012e0e081bf16c500960128b0d030a2cba012c17f0302308a003cc93004a012c00385ec81fb0f842d2409b87c6110c23e4085866e06b2020c3e1003b11142308de0800f0ca4012804b00a632840038b8b0082163c2c8859919062a143568629022a56d44e68c0504de09440cb842117a60074222833708fa254c4ab899911c607fc0ba84870d2e492c1218c9a80830094025832900a632840038b8b0082093c60240418096009402983291942001c5c5804117a61114342869f0d6a26c44ae89ab119a269c4c8891b134a26642308337058a11f41f183e1186a3164ada8cb5150a326c05f814505c607e4ac88d2f103e1cc2020cca10d0a1a7c35a89b112ba26a447189a7132201049148c0508c2021462c81c103fe05d413b8a85067a2f0423e8c8308860da42d88c35080e4502042c461134e2644020845b13622574ada81a1150a326c19e847d08860adc61a404188b60f8c1f08c3505d23162003c8850d0a118c717862b23aa163c2c8859912a6320c542800717a6111400e847d066a0cdc52e87b5180900763ac888507b60f8c61a8375013601047228254800f2a146418e2f11f2229c47188fb124a06fc442808506de326c52e8255105e34bc3cd87b10f6a1e0c3918c05103a001c4b9897b108a0f846e381830401001e26192a7000e03f400e847b062d0ca6012804b00a622143428ca1168e1a7c1c2832917a6339447488ed119e26644718993134e1ad42c8859919062a143ac86ad022a09441ce8c35080e190c64d85cd030217aca1e8d2e873b0f8c44d4251836e0704128847318b10ca65a384470d3e1a1416a8329193617349c88191030223b4467849b1326269c2f586b5105a16641988a85022a0e7414f8c5907c222721cec41d19364e4447689310302111c61a81af07c60e746988e6511bd0ca61948591074f190c64143298d3e1a1435a893d134e30d4467883f065238321c2cca1168e1a145c584631c5e06fc3a188f71906233c9c883618c86326a025c02506c2012c30241bb8a6214b40dd433191d20eac476404b8096009419888852b190cc60258025110a014c650869f06622d1c49e87f118690cc62cc82e793722a12119c4552901012e1b0804a82f305fca32404b804a1abc32e8885009616644938a8480970094357865d009611545c58053194206fc44286850e9611a4a628c04809700945c58053194202a402581790466165c5a183312a722f42119c6850d661ad20bcc6af0cba22140bc821f88a252220bcc21f0d0a1ad41d389a6809700945c58053194206fc357865d0152221434295a102f24ae4025821f8b2e3292025c6af0cba114c5c5888500960e141b58a8482f32e2c0df86af0cba221434282e70b2e51fc5a18685046611a4601404b8e961174ab2849305cd00760ff8201003a05e402593bb098508560e081bf16c1041e10a821f020e2ca410892230846034c68194852941060e0c1927e877b061462543ab9326086c32a43a7919e19ec5a343938b322f5a1b0c02506bf557463a432982ea1fb214fc457044a11cc1f88383295a54ac1d88f9f1f3a0eac6c4829e8603190c62542e78d6a1d2c1fb846716310b5e34d8ba885071a7c35b427d897a28ba11cc3ed2959046619f8af481f7118465940ef9426339451a4071838206fc50f402d84da2dc2012c07101f6166432889b112ba046401282d7090a0d0c5e94025823201c407d80531942166432889b112ba1a1431580ef044609f42388025070611643dc8b8b05060f6c01682cd07d6001472783b0804b09f408c807101f6014c65085990ca226c44ae86850c5608e418083e3174a00941a182e718650c0603880fb00a6328434285990c5619444d8895d023208e413e8283864612141a1802517a108e65aa823916bd09f608c807101f6166413e865084730f8c1a18484823301c407d805319421664342862b01de0a0c11c830117160b5c08c832319490c062cc865113622574342862b0aae0c8c1808c35093e48a462a430186a232cc5af42398b3219444d8895d05ae08e2141c07101f6014c65085990d0a18ac07782230506391caba8300861f0f8c191430196be0f8cabe83230f6a2e22141c0ef08b603ec0298ca10b3219444d389910d0a0a0c174ccb5056e326a141c07105060a4e1f18c34850701c407d85990ca226c44ae8239890a0cf4602411f89d632ca07dc0ef00e21a1402980fb023e328434f86b7134a26c48ea895d1c5e08e4127872e84731a7c35b89b112ba065c12c83e1047109665d5869b17d108e634f8613034b11145e9411f8d0a047c542845b01b20d7c9918cc1046e198c0c9824d06ce08e208fc1a50aae047a0d2c45d08be065c1a88a59058e0d5408980d90652) (q (ReplayFast.packedGroup 6 0xa7c5e98c75107e100c1b2848a839f168c3c89524824702041158a85194a03d42d1879080c300240e782b5194216b43568687044a2b6c5e98c7513fa1e2c1b689a7119e26440308c9b0b9a060411685e90166048a030c5ad0a3e04d42dd950b00c203fc40a42b599420a7e34f951b1509073e0408bd3150a2b6c30b83390176107202bc11500ad072e08a86ad139a357421081cb039e340c15a850f275109a62e180dd29f100260048c34833f03743c583251c6104de31e8052826b1ec428f85d31afa54c42579416801300246024119910e2b5a06ac3370231032e223848312aa233c070869f17960f24569401f866e04da004c01f08f2089400480cb110a181406a82b1034903561b780dd0f16170c7db871f01aa206c7ea855f0e9a0e1425d40cb8012007c09a8457139a032c215819f04d2275209ac009026a06948e48b46826b06940048461003e037409a427985fe1b9209ac4470d0e089456d8135193620fc14f8c5907c2184c34f8549194104d69c88ddd119e0f844d386cd026905562e18f7c81a756dc08a86ad1aba072c0e781548013007c23c80090c0a034c120c11507ed05de44283e1021b0fe462c40d3803e11e43028adb000e170c44281150d5a5014979940d080e0dd43ad83f910f6486c9e582be819354c41e24009803e00240bb91e929b6034c064810c82ef007c0048bd3022a1ab4adb8d5d0396073c37881558b5e4bcc689936d02aa503a004c01f0012116449581a48013007c5a395e902ee00240d2c00715b50026356811508c204a412082250a3e16bc2c4879b0012069409bc33f17a100263438461066e0b1434d8d1512a625544918137119e4bac05680a3004600220bbc129022a05dc5e941a58d0e120c68a895512b6233c4c180ad01662a844fe8181179215245e641778d0e11841208337058a362c34d8d1512a6255449188cf015a008c05b813700121e6ca0280071591002618a8009063104de0bb8ada81ef4894056407d8c1a436a020c2c50cad007e020801f186a03dc27a813700fa0692139c6471675069634f81970c8e2cec54288871a52111c5a3413593fa328207bc7bd08f209f41bc88870d5e355a07acb4717a65494542401f980a30d45428041003e03d4652807d09ea1a7c5a38687088e03dc6498393008903de3c5827281eb010400f807d09ea0cf434f84610269007e542801f1869030eaf48b3b1131007e020833d08f21abc00f860506f2355a00fc409067a06945e982c504f2324c3428599017e007c0cd863d08b232848f4869f0cc61ad44d389ab12362334171814104a603cc2fd83ae803f2f4c64980bf0b320b140d2833d08c203b45a380450436030c32b80a511d223bc47882530dea03cc07a80f712462334a91814518b201bc00f825b0eb60af4480923304e2224c4de831506fe1ce468d841e84f3443c5a39525119e269c31e8ca10d3e1874130c59f03171934641404180822b6a072c445153d010661a8a85008230142d18887000e062c22c826109ea368c3288323134e0f844c88c9b01ca3162130c6af0f7a11e444884610692168c443837922a62f4c2d48a551906256c4c18d8283171abc3de8479112211841a48887215a0de427a869f026b03845a3404180822b6a04ac78b13410106542804108f21abc04a865d008202546188c010316118419e8ca10d3e03845a187fd08b2326434189d71132269c2228991056e2f3a070c6871cbd02561dd81350d9a30d400386af194202544d388cf04c2326c9c88b4707060fc4442875b2552193c28f869907e211cc13c940d1a5621ec0708a5f0ac5025634f838307e2221400384730b5a0b5c64d86830d6a167c6418759012a116413c940d0f5a21ec13283b0812b17343568473168e14f48ed8447271e06440db811b0eae23a424c89990c22025425f851485af32d43218b471906167c30e425184a207f213cd2870a3e16b43568583280a204426595c92a61098665a883f168e0a7ca928bd2826b30d4003818b1942301424089b112ba142434d844717a62d1c099c78b2441039634182b680832a146528c0501ca30d42308007026626a44d888e312ba01044428c5907c2070451f8bc117a60b84641404189ea2f4c0208c588267001c19e846104c20cf462c83e1038204cc34386b10d062d1c64d8361034e01d45e080b3026904ce0e083e10d3e1ad42cf8c830c86326c2e6813317a64a1c4898b468267163c0e083e1003a254c4ab899911c6184410084bf02664edc3cd830484c3328427a88490d562f4c62c844507c211f44aa88cf2a4a2d1c1308ecb0b5a3b9413c950b25e61e1c55340e5800e30d419e82d7090226c44ae91c10a121a6c2238ba904ba0da40728b16890334e46c1836186c2320a180c30118850b5e19e8ca109ea12044d8895d23820b5a240cd830c2d09e634c86ab0a3e3b9449482790b09107603a859f0aa910562e1878b0789101623189be86a716e41a943f98b860fec3ad83c514be21ea1c2d2550ba615ca196c5af29620e140ae410b8d32042a126c06903d105ce337853c81ab035470a4101822e1edc1964009809e0024080410d9de21994331853d049610ac086824d1bca05ca1fbc5b91ef90fb62e2816287bf0d8c3da8a64878b0dd49ff43ab884636ba096c12d1a2509fe0378164830f11cc13f410b8216215200dc169030e) (ReplayFast.packedGroup 6 0xf2c1228cb50645091615b828313622574ae18b70801b0034650421b9926443c5a340c3934e233c4d291d5089a0924117400d8c7a030c02983050642086c1bb85c3001a221442482d31afa1d4c3c3881a801b0c1419080530186086ca638c0508d200340298b3b2a7603cc201888d05ad02d664d80b5168d086e60286311936014ca63821b08d22cec424840315b622143508b4704f21e6c165824511ee233c18c4245848a3eec0db829d18a90c6657e8bcf06d61252165c469059603cc1868c830b3a1d2c17581b7053a3162165c4690d42091c47b88fb23aa233c49289a5271e1ad420b87e3063109e6a638b470b5e147c3508e37051a4c240798c83099e091c47b91d5119e269457e822d0d6a02cc2ce8bcf06d6381c13c421b8c62114402985af0d52531c350835b01e638dc9798b3b099e1adc4d38b4715b6086c1b580dd05950d6e2348b3b2a750d063508b3b0d6e269c4678b0118962ea457e8b1686430c8460242d7909216b43548f8325e60b5c6be43218102014c23486a115b62a1468f80f917a623ec1628339124a0c643cd832086771a0c64d4321851a320c2cf837c85ff1d343fa88010a421b920e7cb87144e2d4c0e78ae485a7205c40c874d2a61003631783b7087a00340be8e388187030c65041379b162cfa061c0c3026d03561588bd28187030c65040c981660a3a061c30501aa301406188850642212406486a90b5a18e43188617168e2cec17f8c9b01c6111c5e98a85066e0b4c0798f8325e635f420382d78ea6187c73b42d3858a11a4350824711ee23ec4678925271e0c4c56d82710739032619085010b5a18e4590863118d60bfc31c8c6101c62a1444285ad10920b4c0798f830f620322169c2d308d21a8412388f7119e4e3c16b43219d9618c42d686390c2e326c036868301c62a12175c68305d501b634c806d01b6178a071c59f0bf1030e06a8c05060a0cec07185ad0c7218c417f80c282172a7c1e98af6818757a43188b3b109211a435080c32a1e1adc19b80f3134e2be47c188cf045e0d6c6be40e381aa30141828469001218c431c863d021616b435486990f320c8426892f301e64bfca9d800d0d0615b407190e686770354182833b0a0218e4318863d0b5a1a8417f86b7134e233c6368bb716462bf4560433b980a11a43188cf90b5a18f435486992a761e6419080f329c9042e2d6810a860b00245c542ff833e13d2177c68715c9042e085806d110213243c38d7c81ab181406a42d78c7a2afa06acca1026e002460282ef18e62e1c17f80d509ea18c459d85af01aa037416b833b066a33540b042d78d42256c4c182d681ab18f43188341060a03521a0c6a108c2030a19dc4610906111c5a1430587a609da17fcc0505de31cc18280811a4e0bfa192c68319310bfe04083791b9e0cea177cc0500120bfc09b83250d420bbc318834109ea16bc357889121ce0d262ce8c828683118419f83250d420bbc1a080b906762cecaf48ef90b3a31f21a0c0b90bbe030c19dc6af0216224419d43258c7a0cfc23086af11220cec1828631064a2e0219dc0811c410c9654986d315c90c8e3418b7e862b1a6c5a942ff826e0bfc2d786af1122439c2ce84f8860b042c31c80b88217116408542ff801230145b8808106f209f46e6862f19f229842d184f285e7037417d42ef88d20c3414680f30f36091c47d91d5124a254c7a442d98d5216bca7242d793ae326215bc2b7067e0cdc5a842b796de0cec5a542b5838a1d2a124c175049107360cd81cd29b5006e34384630d4226944d391d5119e1aec12386bd003602b214fc591095509262008245036e07520efc60d000100260048c04832b483ca924107820e077c0ca82492582057213ac0bd01762e72128d2c909aa4c72004c009186902ae356845512be02aca104061853e2c4a01cc9a71a71002601c8061001108fe2ce8a688013002463a42358c9a3182030c46f29c608d4434880880730024030803884571a0c11f403998ea11442018275151a08ac128846f12ca114435694210a7a4ca408d8eb5208a00e481c928084eb001c23782f3168d094623782f28457014c34c941d04ea08f210dc8cf193602d657e8bd280c3018400482f680af170c11286ad026a015a030c00900c202d40d2404186720102095c59f0d6902d65428adb016a13d4650812b17a6549405d833911de233431c955d18c6082e03a859f028904ae3468bd30246549447788cd01761a1c4f8814501e601d41868c82816b14a444286870c161a7c05a87bd02562f4c22682c52a4a02ec19c865711de23b4467876f123a264c4d382e30d6a167c10d822b041631aa115c1810b9a17a4670888912fa259a10dc5ad0d5a089409a8643280a0b649db412b816a106c63a40b58d3e1a1c05a8bd32a4a233c4d386b50247168c65240b58c0a22142774061801201840038053140a2b2c5608ad50b3211bc34f951915420bbc0038a051596014c56a869f0d0e166435c89ab119a02f43568ad90dde25c2030c00900c2048c356852904563284542829f194a2b6c1a085a313fa26a447189ab1152269c4c888cf134a2664491869f0d0e086c64d85cd030208b49c78b250bd202d420b84130832251c15a831901e604ac12842b58dee17343cf879d0a3a25144e389bb0dae1df440f87e72092183a115c12319421a1c4fe89a7119e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a66a98c7481ef354c5db40f587de0732060c34518a902de3418bc6809b2f4c026824f171501365a38b3b0d421adc4d388cf14460ee405b80c1134a47541c780b503e603d407b84632a1e063435d804d02d205ac1f28541127d05ae4d291d51b5203f207bc0b523f631d207acb3b0d421adc07b80f5060629dc300801b14c103de59d80f5150a1a8435b80b523f626c44ae8c75131a329207ac0f70d422cec35b89a7119e04a407a41098c7a02d207bc24f15ca02d407b951b0d3e03f631e8ca081ef093c5a940ef86160e8c5a640e5838a1962066c0ef14d9032e3418d390b9a4eca016ca57005a54645d440b595b601e60038079071e007c16380cb016a181405a888500f20e3ca3f801e816b001c03c838f003e0b1c05a80cb8f16162a05ac079071e007c95c86af112240fc357838f003e01e495c889101ee05ac05a860b037e07ac81a40b580f213d41c7801f00f20b1c1aa800701ba47ca03cc1a515b6032c084888501ee0e3c00f8079196a44340ba8b8b019a02d42318c9b01ca3282066c6a11092077406680fd18b103363508601110a31ac61e8467037a37a412b8a9111f2163c1ed88e303fa0d743ad806f05a6206c15f8d9f2abd01e6065838f003e04240b58079107e18c45a380cd0d0e118c65089dd037e18ac47b88f90b1e233c47180f5015a0d8c0bb80b304fe080205ac38f003e180463a407982d6032c084838f003e069c03c8ca11c5e23dc46780b480f30e3c00f80cb021205ac0d3860103ae06fc59d86a1110a2d1c5e98c6b03022bf447488ed1332238c4c9807923dd075e1c7801f0c0231ba0d3cbd3034e02d447491d51bd21aec28c8c58834f22143008b4710922cec3508c6b15fa23a446791d5134e37a435a858f187a0fc421c824510a254c40eb887b084a1d4c17f84c6821305ac06683d3071e007c5a38cb5221a0cec1e98b4708c62c04a878ae301e606dc9f68eb518b20e0c1f894b6819b31d4065838f0c02007a065c1a5019a181406680cb110a11641c794d3003d033656d80cd0196069c8868193196a05ac76584590446092411f81090e1909261c7801f08e20e0c1f887b91c9e09241d882cd002e0a2413281c6821308fc5808c3d0212312a11fc6a10d0633e45e382ed1895069e56d8ca50196033465094c702d609e42ef81a70ffa190c059823f0ca226944d591d5119a37a41808ba914ae0d1c1a6423f8b4608fa13cc33b037e0e3c00f846d08b2088c07b8283160226944cc8c5907061ee464d8e4f1a5e0b7c41840cd819605ac1c7801f0c62077419d871681970e3c00f80cb110a042c30240cb81962b5c065829d019a2d0c1e98c72819b03dc5c340cb853a03dc066827915262afc5468a9f08c60d1447a80cb0b3a190c5634279819a0a7407b838f003e2a4c55f8a8d153e14141a28a0311ea09e42ce8ac6819b05ac13d829d054e2c8459f80cd15ed0a9e14e83d318e90a7656d8bd304f605ac15b8b4719421a1c1418b01134e3164467829d054d0ade5a38ca11cc202d214ec175026509ee0b5838f003e09ec42885d484f718c41a0416b81ee2e2a084c4630d421a0c4eb8d71136205ac5d340cd9c5e475c4c640b1859a042429180cd016109e608b830c84ef147c13d426d8c5e328212bc46705d506560ca861c84930e0c1f580050761091621c883d1076393c16795310f5e1482117d54b134d08ae3dc8e4e836b21b41da41a983ee19ca099c44d0d0e08ba08cc1630aa2056a085c45129a503de1c7824f003d025636e86d910a5007e56d8009003e301400680952aba001c2018b8b08d2277447b88cf01ee531c5a3810b107e1a1c201888508a20dc4245849308560ecc0ba822f089a2f4a085c1bf0d0e1d2c2c789dd11f2229c47b8991119e001c442860b0d5e326c2e681b5105e4e2c0c0822d108612fc41685e9016621ec24c864f0e9e4214972855e81ef2e2c542846913ba23dc46781bf110a13bc5e983392a4a2d1c07b8c9b034e190c0598c8300ea133207bc68302461d2a04ac00d180a0c1413686830d0e326c65a8b46805b31542d18a56803f2b6c00f800d180a0024003802d18ea03dc41f809500123014006801f005a31d407b8007196a20fc2308b8b13ba23dc8ea88cf12a62f4c07a8177003903de2308b8b13ba23dc46780f7168e4e4464d40f788c22e2c0038885221a05d464d80e58d06277447c88e311ee26440da80799086182c35795692a020f6c416887b0eb2193a016c0070d3e00b423080e5037e09b44ee83d30ca623ec47c91d5124a229c4a989a50c221a6c07b8cb502161e2c12e858b1c620b0c50b833d1b0603e403c933f062503de136827902662cea072c02d000e046465a82ef0506269c4d888cf12ba03943c580f715c90466016800706460a0c4d389b1119e257407291c916fe4e4457240e5862a00b65b8826d0456140200fc00d180a002400f8adb0c0a001c01680e5023209b41e98e2f167647545a189a50ca2095c2c7859d142e147c0d480dd2121046634f8b8708c20cfc0708ae4805b0394280802c81cb4724003401f801a30140048adb01ca181408c868705de140457b801f08d215f4717411984da0912072c24901ca32d4302827881cb039408c8abe81cb09dc1248469157e039465a8ace81cb1a7c34180e5113109e623489dd23aa26944a9826d1a7233e434d8bc68493) (q (ReplayFast.packedGroup 6 0x531c64940a983a6032c05440d7919e04ea065c6a116762d1c35b89a7119e554464d40a9805a30d2043c63d0152035c04386850152030c0168b71182e31bc69c89a523aa36a461e83fd0196126c11a40cb9a72269c4c885cd005a032c2f4839907360cba06bc64718d5021e054808718cd02a65e9863d0c8e02a46508343018611140438b8b19ba35d44ad89831a723212054ca850c8e02a2062cc3501c23162054c0c30152021c0e995c108c611140168c352a1e4bd43098ae301e60cdc1ee81b7180a0c5c62c408798ea2f4c07e81d3010e33744ad8983018a0336328859f01ad03160e9808719ba256c4c18d391935021e0e9802d010e293c32384630d4211142b692f50c262b8ca878335066e0f6c1ee81b701e6291caab8a56810f0314036c92b084a213c0c794d701b606742d794b1065a021c03640c5818a31d2064c46917dd03160648687018a03cca8781d28193031407980c9039a1a84231824723aa254c57c8cdd1431032606281cd0d4203cc231824723aa254c08b8af70d362c0a062c0c9176a030c064919b019a546c06280c914c1033659080c98266032428280c3019a2d543438d0909d655541a840cd818603342828b54819b14143439509119e269c0ed40c982661a1c06281370d4203240168141145a033451986b90b2205aa0a0c167018a032409b86a102661a1c0168a4f019a1ae40168a4f08c6050453a8b1b2c1a2bb4405857482cf032409b86a1026603140168167146628b451b80cd17e5059e0648137026603143438141068a053c3798a70819304dc09980c5019200b452881412c1a1ed471a950514fa090c52c40c9818a04cc09b8a3b005a03245284141888e1a1c97a40c988c61a1c541898d068a255447a8d15119e16740c480ad14d6032453c413781860314513413395ee09cc0e681330686111497a4133818a285a066c505134e233caa886470199031632380c481cb075c0ae40e187ba0392062c0c3005a03845a480c5028204dc35086b7134e233c099413796ba04dc46789a70c7a27f45b64141818a2c82099c133176255445cc413399ca04cc63281891825031607080c502822d2435086b7134e233c0b3955117923394643416782822d240ea414196921a8401681b9028200b45d141418d6e269c4678ce51849031607080c303962d2406181cd028203145bb86b7136223cc6728b4e8283554446789a713fa18f45c2413581320fb2070c0c3005a059c09a858f01c2074c3508463028204d42c780e103a62cec0eac4630d42110c97a861315c60f740db81d483af52e43ad873a83ab2c6457c8317066e2c0a0e9c0c3171507360618ae681c3030c0e586a108c606e434381cd01c106e60168b1282cf06e48cd86b7134e233c0b341418d0e038435b8335134e233c0a041cd8d6e0cd44d388cf134602b20e5c02d16bd057e059815d812e0dd40af41419346113a09ac155026904de570955116d504d62d786af1122439a07ac6ad0a3e174c09a8e970b05035e3228c828187191c64d80f5026e035c061824f150a002463a8c0517a6324c2378489089202fc1038ca481eb04dc06b802d03de03d465095212a3e074c079845d150a208c2418959119a05740a08bd3017e324a0aec63b163503d606b869f0d06500c07a413781a2030a07ac02d03de2f4c5428c59068657fa06bc1cb0187035c07a868702ba301c12780c3026e31b20aec0f501ae030c64b8bc90d3e546a061c0d7018629e209bcbc9238a2ff207acb3d01af030c5a380f5005a035c46789a71a7232846038c7481eb2d1c061824f0012554446789550312111c07a8509180903d623c82a32c1a345206bd55114a228ac5d240c3ab6a03d412780c31372002406980d718d903d60618b3c81af2f246268c8708be0f7457640c3849e00240619551119e25544d382f71a72002434180f501ae424c34e86b681eb54a4004849f04b1035e24f8be50d362e9a061c9b9049e034cadb95b501862c7c57f8af3026e2cc2061c04d0d3e2cd457c8b1916462c141ee81e112b6260c24b864d165902dea948ca0811f035c2de808f02b901361278008805b00b41c7804d060900b605a802d1f560734061838f016a00b40268c05001a1a7c305826b0d6e26c44ae869b14c203d405b41cd816a00b40cd804d180a11a4204826b15c606dc0ea8a3881870e3c05a802d0336013460284690812003406080c3034f11a457181c518b1030e0cd845913c60a9481c402d816a09cc5e9838f009a3014006802d0d3e1adc4d8895d0d3631d2016c04d005a1144602826b0e6a2a12016c38f009a3014234800d016a09ac57181c5005a1ddc52b402d871e0134006869f0d6e30142348ae3038a2f4c05a802d01862c5a0b5c64d146105a67d58b3a82130f34702404d816a191c02640f7800a40e2016c02d162d0136127804d1715030679f8216816f05ac637404d816a013405b80c129fa47a205bc04d016a3eac02680c1016a102c0c68109194202dc0b581a7088a4bd41a18a58816f013405a81091942063405b80f6818302d40268169021206348f48681039a075c0608c9c83af111405a91e90d020d1497a41cd97962ea405a91e90d02069e23181c515c50306222846315c64bd40e280c0816f02dc2318ae3038a2ea20c6c19b08b2088c1c18471045636320b5c6a10d6e26948ea8da91879) (ReplayFast.packedGroup 6 0x34c2c7854e808b037c1af833d003a021427a869f008a489c64d86832392324c2cc85f90d6a2e2c4d8895d0132500c62c404581be0d7c00e808509ea0e3c4428b470d0e011404d813b119e0b844d380e5190501165a38687067a110c64980450b3202f41f988cf01b22e2c4aa80f30132548c62c409b8d0e02143c5801d09ea037c88f82770166320c08c844e810b0214602409987ba0262042cbd3010a02941af8461058a037c19c8adb034a0f8c04d80c10d3225544ac895712b62e2c48d8991119a238c4c1812b19361a0c0c28dc30406320c2d6863919421a7c2e686b50bd204e424c83c72a6504ae56d86431906167c03a8bc10416050c0db80b301e632da052c35f08c20b1422480df014a324c6aa8b8b280631641bd83dd0ed6254c2088dd11ba9029604280a501be1a8468791d5134a191c64d812782ce062a052c0d117150216052955d010a31d2052c0df2aba04dc1c78bd3087e2d1c16286872a1202ec47488ef23aa233448e8d0f05c62e2c1298127192631d423084a707ba1664052959f18b1049e208875b0d0e037c2d682610d5a03640a280f300de548c5f592f28233483c072410d97a6320c19c80bb0415041e5c89302820b5424aa88bc881cb1a7c09540df803a2a1206ecd0f01f211a419440d99196113a06ac05b03d1034e34f893c81930d9471f40c188860f8c25640a386ae276204cc443293100764e48605003a22141a9401d980a00740068c35018231d444280990146014c20a808588c22b6c5e98085168d030663a8461003a003444280990146014c20a8223186a1a6456d8bd307c60cdc04d895312ae475447180c117161a846f4824718b203cc35484b107f10306355884f125605d42108df4814718f404c40858d0e021204ccca1003b2214493801d0c09025e23382b480db108c220401d9392007202bc1ad015a11fa00ec097016a30d400e864300da2d1c04b8adb003a001c2e186870c16015c06a8b8b0192296a00ec88500da025c56d8007168e02d420a8bd3087e326c9c788e911da233c8ea899312aa049c41680991c5e05dc5c5801d2086301204cc06d168e025c56d8c9b0d0e02d44428007082a10fc9c788ed1326049c4168c1701460fe461e40978c8e034c15880990c162f4c0608c930b861934641837501aa301419b8097073a52e43ad8ca72812123a06ac7b507be045c6da40c180da2d1c0608ce481a7191c61a806d168e1a1c4428c9b027617340c488ed132617a406984151926126c0c540d3993601b45a38c350b9a216c41680d9192603540698b8a81ab2214adc810c8133191c04c864d026622141a9809904822e2c34f80c901aa23a48ea824701e6055206ac06d168e02645e98687077202cc2e194f8813301b45a38c670132030467280d48183233c4d3806d168e1a1c34f80c0813301b45a382411716305c06c836f01be1a7c072836f0d0e032406e85910132320a06ec5b90d0e1ad44d289a723aa233c123823101e6057a06cc06d168e1a1c34f8bd319ca233c4d380c18d6a16440c540ad82fe061458e40a3838205e2036c6af00da028ca63865c81470694036888528f61812036c0ad0c162214036801f0182036c34c85c3082a2b6c5e980d9186a07bc60283e3066e0074202895512ae2e2c4c888e3014624ac4278c9b084205d434185cd0bd207fc24c81b702e6157206cc0c1298e31d2060c1a500db01b432686470b72324c6418c9b09361644a7c9437218102b6442823306a61812045c021011601e603c8c34814724ac210884f01b6041a045c023015a531c01080a3011602b601080a99cc62d1a051cc7512762e2a045c0730047001c010cadb0037025c06c808b00c2006c1b58453081e1234216802101ba0bf422e868702320594079866c8043006c3bb864d0282025c04586a101b21a1c00d806106d61ae44d388cf08a6103c246845d0b9e03cc060898102b5006e63a808b00c20084323816b0c9a01841aa80e506061a8406c86870252326c0a0801b0d71008604580d90042111c343819d180900860108061014609a406e808b01b2111c34380610046032a010c061014609a406e852901160a3c01083491949008606c80a90041028e045864d0146156464940a380c2036435086870d72269c46780ad0d7a02cc0518647180a041401140a381b21a8434386b9134e233c05680b32b9a03cc2dc815c804705d464c818904be30c2010c6a10d0e573447a86b9134a269c8ea88cf0d7602b435e80a30046128c01088be811701841b3808a81cb045c2dc87b501c9022e030808b171504d65f78465187d02662e28099026a059407980b3048e4d4c22740e5a972097407240d981b22d1a0cec33f25e905ae06e85af02d5036603083e901b2116c11b818f012e0b24030416b86aa4f3a0b3c6830255050629b85ca826f208c28d41338b86067a093c68b271503862db81268193118c06440c382220b62054c2d500c101e60f98078803f0e3c00f400d871e0032003c1f3000d021e2818e7480ff221c6944029805201fa03bc07720fd01863238bd3193602a403081d3010e1a0c542826b158a3012030c0610816021a030c0a9018601842248b470d06062406581ce80c302a431e802d00c23282065c6a1045e1ada054c63d03a6032c0548ca1010e038434282dd034e3012070c455081e5372065c0a9010e))) (q (ReplayFast.packedGroup 6 0x1c5a3404d89ea007c003800d0d0e1adc4d388cf0bb6283caa882192a362a6a013c00d1cc6009a020c007001a2c8c5318bb72a360024127919a807313d400f80071676176c0828a04804f00745684023800e00340208b4919421a7c35b89a7119e001c09d4021801a00241fa8060800f001c03c8020800f002401080070046410c01c8b8a8047002401080070046013406d80b11256043c1084023809a00e4004802318ee2e2a011cc9b0042013401c802308860f8c006868319422e2c34f80270636184a026c023004201bc5424039807200340108023127602040034039801a0084350802307c6110c052954c804f0084305800703e6002435780b10226061c047864e804731d4562800880432b6c0108009001a01840358b8a80430134010851300120034030801f025200e4013802318b2071437385991636175c61340238012003403080230072009c00f869f071e110c062402788b6088c0134039803e003401c8c59038a048c373403980460024006806108b6088c01c8c35033647b41f780f68073118c00f869f00fe3292013c11d0f6a0d5c16384710752028c14580270f060be2011c00918ea00345f88060804300340108a84803f0034030801b09e900260048c04803b003401c4009803a007c011805300e6001c0048225001a2d1c731826c80e702ac00340538046014c094801f000e07cc00e8009071e022c03984f5168e04ec65088ef119a18e4086408b88de1a6422a920d283a257c1284073801a02a2011c073003e001c011869500a600740048225001a31d407d895b1306360c3288c830b1e129407a94be810b06140bf8b3c8047014c00f801d0012003463a8c9b0046118422183e3030a1a7c0f38617194101ce029801f003a002463a806f861e3292029c01d05ce007c00e8009001a014c5a385db119e255407d8c7480a7007c003801d00e62a12011cc7519361184341808a803f007c56d801d00120034030801b0046110c0298a850a12256c4c180cc80a7110c27a838f001a014c28480d712a9008e0118c7480a7003453c8a19007300e4aa84023803a00346208060803f007c0378ada803f007c00e80d115b5007e00680230082328434f95c1003a002400f844300a6118400682f51409007e356800d18ea11bca10853d02362b6c77883e900c100765c5801d010a1a1c006801b003e2b6c04c8c34803b00745a3408b8886025a00ec08504460034011808b04da0214006801b003e007404e8c35001a1a8408f80a592b6260c4eb8c9a813b0034010401d803a31d204dc763239502160428b8a80df00340374099829e176a042cc05010a00345428d0f23aa26946c183a6810b02145424097801a13ea042cc051a1e47544d28c9b0d4200344eb4081844609b203fc44300fd01be913806080a70214030404d801a47240304039919e00e2022c16f0361010600680530102018200ec00d298e008a006c00d008201345c5400d803a181400680df008a098405a400d808230d405a80fd00de00346498685008230d435080970d6a2f4c4d2835723aa0794052406f801a324c342806f01bd003606f8885001a02641c88bd28133037c0068041186a02d407e809781be010461a80b50d4206545a3818d0c8e31640b48096801b1a846028d0f23aa26940068bd3239218745a3400d808230d40068c05016a04247088ed9168d01be2fc8c04803b0114442801d0fe22e2a00ec0450806007454280b500de4ae43238c0502d2038c64183650a9901be022888517a6042c00e8045150a02d40068c050212355410d4045986a010602286050132221456d8007008210344028b8b0d4201bc5e98e69019205d476e8c5880df0104442840d100a2e2c00e8a8508aa53146028d0f11f2238c47d892508d203e404c8adb000e1a641c782d5058a0ce406e83130f3609c404d858f0b3e320c28f828d0ebe12a465095af037e0af403784cd291a07f204dc04500822214206880517161154a628c0508d2007454283391a1e23ec49280f9058a0c4c13880dd089223dc48d86a101322b6c43e806f00ea320c3af82bd04a60b943e08643064a17e2020c09915b622145a3809b171601046028359298a10943438a0b024a06dc4d6817918b10106022801d150a2d1c442809915b64af45e980bb0bb623bc466817f000e0e3c02083390ede082c641875f04ee16a40d78ca50b461f4480b409b81322b6c5a385db11d2475400e8a85110a343c6f48c05072e316204cc01d110a2a1420780990476532c4028c9b08da2e2c60286a11a1e47544d281268133221455b888529260cd45a3844b0d0e0074542840f180a02642378c07270232842298bd3058a02eca9288e911de233ca0186ad124624744d38c5923b60b8c072846501e6094c641831304e2027204ccb8b0d421a1c00e8a85180a347c47b91d5119e269470d9525089e55446498bd30166326c27a80e5051e320a042c099031e06cc0428011019d02661f491ff0856116c11b83e7090d02163568199031e06cc772850e808b011444280990c9a026c64d801d150a01144428c83010a1d6c3da824f21020d3c5c58c930ede1a8414f8167017e26945e991d509ea55f4052cda918b1026e02288850c8e026656d800706ba1d6c840408586ba01166028045010a2b6c0038099250e2d1a04cc085000e1e2c00e84f5110a) (q (ReplayFast.packedGroup 6 0x34ca07ec6490019035e0958f2e8163003432483670f7a00344e68431016202f43ca801b15b6108421595b5022a35740a186a70c6a0a44364888510e621dc07e858701ae01a41f083e32116121c2b28b971812082458340fd801a02f4353863505221b2443987bd139a10c4058863f1aba006c07e84b7049e089499792950cfe15dc0c540f7801a502c6f88149039103be79a90d50256048c87590c70c7e1d7205ec5b7001902ee27880f709a501de0b58f2e804330ac0c08b10800f00940f984b50e1e57c4a1b8267034a001c037821901760084077807706ea4824060402183e601bc10c810929ee0302003c021004a07cc00380bd0212222c06040ef81de2bda05dc367017502f613381a51e5d00860d284b50e16099c387802503e6055410c806f026a3db4010907f017a0e6c5884155804a57c413384b50db206940aa81ad034e03020d6c109035a3dac7b841ad83ea04ac0d487d120da07c48d141a9a33a07c48324155834a099ca1b95f1121600940f9815500de08640d380c1021243720d3c37504dd06960f980070b6e12d438581f3034a099ca1b870f004a06bc10c8f0125ee02f458841a583e6001c03785b7043105560aa8f72833f1084929419d87e21c0a0cdd0cd21ce047c86d4199a86e099c0b241978ff64e1460d418b8316065c861811f21a1065e0968127217d065685890af024242d20c7d17122c604848b6418d904a21ea0c5d0cf2182048486e41899ee2048c8d141878b821a4431f817e830b02c432480b881631a94112824f022a4e6c2d5851f26da03940588895265e384a0bfd4f5141249d40b24179872a406a0bbcf5d023e3d920b9d1932342048c7b7416ba1ba04dc860416182c205aa04bc2bf0582329c04b416b9e563cc40908f2c82d3432486b812121d901ae017803300d5057e9e5815e82cf3c5c3068f2c82c30584861812321a105860958137217d057e65383d482af18f40e14151801a1a4c353815702a2330a0aed2032789056e31f8649294d05567b485331e09053e6758b91071905160558b7e82870dc463a40ed8e662e5201cc0ed007105060938121232104ee335804c827313b4641413789ce320a09ac595190504ce2d08c82825f1394641412d89c6320a095c4e1190504a626f8c82824f1374641412389b6320a090c4d91905047e26b8c82823b1304641411b89d2320a02bc0570359014e1ba8052817750dc05d40ad809e02b208cc7e91f9d044e1b382f2821f065c09a410d8c4e1272079c693273a00c44f94097a8120322046c63f0d861afca0c407580f218d405f81ea80df01d464140398f2a00e47c68097170d0136037866101e619843e487d322b50106020804c8107023404180168217438451e90a281bb037464141098b26320a082c05d191e041485390df0fc243a2082c1050fa61f548514105a186429486e87db04c503f6005800f1bda07a207dc70724e9015e0f9805681df05fc0c08b9e81cf38a473580e681bb0374a838f4b09be4582064c5150192320a055c49b190502a62d580ab278a02a452140538b8e23fa026ca0d1b4a2c32020c275149900e6077852b144900b667781a90139001e0038039009a06240294007800e010401640f78c5a12da07ac04f23be02b2066d02903ea3fb2025c0cd0096311a079d1550f86455a072c6910a3e1892056c7212755015e02b80ad16110306618817f0181038e0718f750f8e3de2071c7bf0fa23dea06fc68f224103768b1916d09b63d3a06cd00903ee4162020c1810081035e8ba80d722fe1f4c8be40d7a2ea035c3e4917a81af1f0c8ba40c9819210cc31189da81a340bc0688f3281a7332c04040d183ea3fca067d02d03ea3fc2066c04b037a2de2065c39b1861032621980c909ca135c7b140c99eb2137c8c140c58cce411a061c6910fd63f5433794a8818330c40c28b38817f115416840bbabe2048205bc88f0fe102d61ac8c048163147c2d586a5020612cc2c440ab8b561a44262899a81532e44a078102814b1b6430340a38d2252fa04eccef1e2e07ec7f0409997a632943b98c92812f1c545bd408f837e07045b2408b9b0a07d46d840819ad632f40fa8d9880ff42dc79981fb1fe501e6654800c80e711cca42911280df156c33087cf0fc246ca035c4232609018638e8061108a1b5436789e50bcd018638e89e912f627444e093d70bcd001e0038b3680a7001c566404d800e2aba020c007185100e60038a8a805b001c587402783021a2c2e686a3043a0cc40dd822c80472f7c96c4021896e50dc01a8f02803f1a4c6b7401d8a9650da00dc0070c96328a006c007194500262d781170d52030c28f812d02c1001e004824f00a6003400380b5003600b400481d1150a2e2c2828c74800f30d4003800d003a00240298687003e176c46789a70d6e1a743148b8a803f027400e4007801a007400d8007168e1a1c22580cb02fe2b6a00ec01d003e191c02986870012003456d8c5902f22c040db8a0b1715007e01080530012112c343800d15b6398c0bf8ca10196007a010c021001a014c0138023007213d465080412a5204ba01cc00d1cc62b6a011c00d140a298c0118e63016d009e323801c8047003450283d3145100760118009001a2a14029801d004e328402680390d42233c4d386510b3e2e2ca4e8c82803f078c5c5401d80a6007c00e8c9a80a7) (ReplayFast.packedGroup 6 0x91a090c1211fe1093623d90a482433fb40908fea84930fec73542478cfe0076214801c829740ac0a5902883b302ac5b1414b823e409a05dc14b0175034e0698ada8063331433c803108e6076414b4243848643220a0c141048e04b408f91a6848f461c0939198848b42cc85a812d215d090e871812d21d909061209016847f415c0c3c12720b505c678f8f1b025a3c820a0d1ad0282467a079c50d1a9e003c079416382e2058a032c1ab00c9058e2b8923d25e10196032866b0a8e05ac43983d7030d01960328189022e078443995f100ed019605e801f0cd608fc0b584d300be01940b1423f847e21cc0c34241a0220484804423f816a4fda11ece190f2e1d9c1c340298bca00a211dc01f263603fc0b141b9a91211ac8e94179991e02ac64c4131826205e2006c1b90019028e051800c817702ec00640ef81de00320c3c1870019056e0ad800c80eb01d400640f381e60032046c08d001908de44a800c80a7014c0064235a526003206fc0df00190396072800c816f02dc00640bf817e0032061c0c300190316062800c81c303840064233863e0032053c0a7001908c615d800c845f5354006417b82f60032048c0910019040e081800c808f011c006422d91fe0032115ccff001908766a1800c8437361c0064217a8fa0032108d0a90019082e521800c841347940064207a4160032102d4910019080e7fd800c84034e7400641ffa5fa00320fed22d001907be360800c83cf1afc00641e58c5a00320f1c6410019078631f800c83bb18dc00641c78d4a00320ddc68f001906ae445800c83271a9c006417f8b7e00320bec5ab0019054e447800c827b1b2400641178d8e0032087c6c500190416361800c81b71a4c00640c78d22003205cc3bf0bc10296042805f0149021600685c103b6021491680a5028e02e2004c00d0b82076c3528691003e045c00483a48173503c52140a981b60032052c00d0d2253d40a38102810b00342e08691003e1a940428103028e05f41c0817e810b0034352805f041a2eb41c0407b801a147c2d586910d4a054c0548b9124060294ae7405593360032015c00d218a00ac0ba90a721be43a43f086ed025a07cc319805501a201fc79980c9027a0cac5409097126e058a02ac00d0fc21bb4096802f09fe434c9be87191f7a051c69d865b1a9214a402a92b5258606ac81740378abe041200ec00d006e0074325863f035e2b6c6b68021810a0082028c5b5001900de006801d000a10dc70485b7001a192c31f8bdf0c92565c5428adb00de32fa00ec00d003a53ac56d800d29d619a424381930c6a031c324823d006e328405c8b8b00f606fc6cd800d0c6a0014218843700ce4b7c0f58051038d031e00686710862031c29e932903d902e65428b8b00de02e49328cbe803b003431f800d0c92007205cc1bf1b3500760068671086219a411e8487006e1b1c05e801b259214f426a959302ea0014441843b110210dc05c86351942007465391c3281e134c2b885b50b560ccc36c87370cd6397456d8841037621ec17c83db021e01e40388a8103c236da087cb8b021e56ca00ec669047a007424380bd00361354acb81dc83c31f446dc41dd82c2220c21b86770c11011633f85f30089076e00680b9110a316a0ebd4a30019075697d800c83a7081400641b3a0b2417c0909062831306cc0c48a7283a3471c0064165909655fa09fd1c30016292a07cc75d016b007c01a81648167047c78e4079866a0744006920b016605ac650807901f202d203cc079171503e607c813f1c090746006814d0c9201ba0c8c5cd0321062608481b3150105460a8818882cb00ec0b241cf97be4dea0e6c06f1e4d072e43c8f28839340b40909026838b4c0c6b24197994e065a0ddcd8907b106c679381b1213d06e634893c6836f007c0b241b5836a06dc8d2811f235106de0968121233906d68cb9185024e463a0d9c133026a323a0d6c1ad228906260c491948363048c85041ad9e8e048c8a441878d8e062a06dc0db030e007e0b5801f1941069e795812d1e61069678981271e1d068e7f78ff102363c320c2c1a3030a04bc0968f508347458c7a7813722e106167a5811b22c905ae31a800c82bb437406781290c4243420acc12f218503c6831812f20b502c605590c080f71a4c12a401f86ea0d9c03d809902b20034324863f06ce05ac03d8795029a05740df860b0162007c0f9902f19d64b7c078807e803f05340f980b1001a007c50e8193205e09340a44159801a192431f836700f61e540ac8267030a437c862812d056643a20c2c07b06ce026203dc37118ea00340b5807b02ba05341b383351c5e57a48ea89532bee221435287ea830321e40da416b866a05340ae836706e231d40f78293080905760588b8a82ab048c82f41538d2205744cd82bb014a002c269809082a3054408f81291ebd05467b3812f23150536006864b15b5045608a917282933ccc862812321a5050e79d90cd0246436a08acf53025e459a07bc6f50df6463a058c00d0d4e02c42e382e8816302c400680f70c962b5a07bd5b50162045464780f7066a05240a181a30d96129a0a4c0b106ce2f3a08ac00d0d4e045207bc00d0d4e03dc08ac7eb110a011c0c240f7816203f41ba8b43001a1a9c349815102f603dc31f864b0c6a21cc18f8115019205340a98cc2822b01a44e681152116)))) (q (q (ReplayFast.packedGroup 6 0x21849a48181042e365c650810d016e0d2c2358728816f3f8c0948f0a812b03f40f0940902a651e402780750042006c0b58adb02ee00fc9f184bb10f602dc05f8094816f06bc94e845124f902b6005875d28f208c410580ad172239641c5407b8c1a07dc787404f809e080a03cc05f2636329c1cf404f81fa006c03a802102a605ac56d81e106e60d94159804f00f2041c03d80b727960f5c43d86e10a8901ee07e81e104b200d4118407981b60712027c02102a6074c0b58ca1071e01d4ad280fd00360d6497f8021054a0224159836505320dcc03c8adb03c2041c0e78df7253e036493a83d71efe01ec389858d031203dc12d834b1202414c835904d1f5a477c02792ac81b301d4010801b15b603f40f0929f24ea04dc0b181f701b206cc099c12d023e418203cc15300ea01e2086c0c10266086205bc1af026e058c060821903ee04cc0d94079892a0a6411f40758042054c00d816b01fa078403a8079032611bc24a813d0922007c06384230086099c23b82b3031501e667581eb0612499203ac01b00ea00840a980fd02d607840629331092a01e400f81af031e031c09e819303d65224229814f03fa056c2b040399fd63fb40918f0c8043054c24a8359003600840f0816b01fa054c01c80df092a02dc9d0829b10f604340d6c17d14f5043607e8160816f05f4010801d020a079c0b5801b03c202dc7e2846f03e615ac94a810d2afe395a05bc1e1003605ac07e8153004200e406f8ceb03d612dc0dc886102c101e60a9816b003602dc10f81ea8073125405e8299035900860a98495017a006c07e821d00f20a941b2959d040e00e4010817508a2382421583fe804302f40a981e1003603f456d821d00f212541b2959d040e008401c407982a6125405e826500f22a12132c153003605ac56d802d03c206bc05e8ca1043e03f4ad28a8500de0d2c78b41c5842e115426a81c48073054c24a80bd01fa006c1b281e1039e05ac650801b2b4a4cc456d817d1fc206fc01c423f875652220d6c10503ce49940218ceb037204340f940df803a332c06f4187830e06ca06cc13701b207dc11f4177835a05da131d1e310f506b60d68d9703ea07ec094905084c33c840938f1e835b05dc0d68d9703ee3c840938f1c834b036c0ed823304a608020bbc177034a404c0949016800f2b6c51080070345097e10e818e84a700ec2a184bb2a821b74024418f95b6062407ac0f51e5d056e0ad8553031d090633f820fa75a043443d41a582ee094c08d901082e332c498581c3041e082c94a80c703b64e3209bc1a5048101863e3806081e305c4078813702364162059c0b31e35095e1c18ca708ee4cca0acc0770236056211ac1290256418a108cf31024e3cb20f9c2251f8a15ac12341ad9e9e3d340938f50831f33ac0c9813c82c7058c0c74111817a007c08881ac83cb02f400f90a32142047c84f41dd8c1a3d820b1c163023e04b48b741bb855a0ed204bc0bd003e025a0d4c0bd016a12ea0b1d165024e45820aec1470469055ea0788188293031c09e41118222047c0978f4482233d0c09491428013044400440f59fde07ec859407f803e038200cc0191e6601fc0a44087803a04140f393f5007e17fc2a5853f010e091c36e80f502de07742ee4149a1a604ac874407f80fe00640a4407fa692006c43c807f15b504fe380817d0969045608281e70cfe095c70986dd096903d601f816f13e602ba06fc10500d2097c13581f302c50066799801900de053200cc0df003202f424c80ad14e602ac0f08a7881bf3ccc00c812f21bd034643981d4815b031c0be94be803337bc0d48019015a028e0be80a30a3e071c06383810c36078a056c1a9015a006676f8e9f0e020062056c1a91bde03442b390c5042237bc13092370ae215bc65381c3027e03d405640d181be03440d4919724be417400d8adb03f221e408a40df838e03440d48def03ca06ec06f8897121605740ab41bb9bde070c0dd8e7283cb48dc0d485790aee079465381c3027e17f49fa80ada2663f7c8d9913f236a407405691e10b4d079606881a9099e07c40f293f502ae242c80e81f520dd06a60d480d181a23d6a130c2ab038e159c92d40f5838e159c2fb40d181ea188413093f501a2055a130c0f50c2a337c6f780e481eb337c6f78261194e3d0466f8def246e4fd40e18f3d1e2a06ec2fe85f1038e4e347bb867f1e12169c2bb890101ea3dd20d4cdef023643141328269194e098c91b93f5038606ec2fe85f104d640640fa81a884d7071c2b382468353046c25f8def1d9e44ec83f91b103524e342d387331fb624048d791df19ed098e6f7826284d3099408d862104d205f486f4269a7ea0342132c11b1bde055c0be8ecf04ca185407242659bde055c131c17d1d9e09860f185f101c9078e02a80e5007612ec36e86d9097217720abcadb03c6055a12fc10503ce4c2c2b3824715b6078c94a40bb825a049c80680bb2029096628582668177017c01a80ba810b017c04241a5834a049c0969006834b404c08f900a82ef0694788417382e605dc097812923110956055819084a704ac0938f1084a30954128825284af06ec0f385f1048d095612a825122a9095612891b70f9a46ca129c25323761f2c8ae42538fbe1f1c8ad425184a2094c3df87d522bd094e12891b90f8a4562128c7c10fb21f448ab424fa52a) (q (ReplayFast.packedGroup 6 0x328400d8adb004a0704028802303c221b443080750002183485881f703f23fb479680390542565c86983d509aa01649cd8c55055a0acc025899f0e21009608b8023000e008407e81e1204e40a481290350246072478b886100020acc150902320420f5423d80b88047078400d816b0066008c00380fd004a00c40b081170286014401c8019008215ac2b4908b001603bc3e08ca4804708941118022808300940288033000e03f4018816110da05b400e810503ce02f400d8adb004205ac0f08041044600e4123808d003220a402384d525e207a405081251b3a09f41bc81cc808f3414a2184591caa27d4a88908a808300940288033000e03f4018816110da21840b6810503ce02f4010816b003607845ef81af25e207a40f68e4b1a0a04940ce827d036100e600e816b0dfa51bc3c78767011900ce019801b01fa001c56d802500620584436816b194200e40fd8f371e5a3cac08e88610002207c1cc883513ce22944ef91df00362b6c0fd828726b23c8c14a8f24806703f400380250062058485790b10246072a018c0bd01fa05ac00d9265001e33ac8858225006215ac00e810503ce045c0b581e1041e091a018c16b003603f405e926519d60894007910b008611cc08281e703c20a840b2856b049d009600d8adb000e03f40b5804f00b600c493280431a8e4c0c0198ceb08e60804023818b10da2184159875b00920a840c483d120fe0094035813100823e02012c01b15b603f40f080250316017443982b30eb6046408580c0808f03f400d800703c2058c033875b009204348594031809e05ac0238cc5032600c2023c01f009e006c56d8007004203f40f0804702c621cc1568063030208040338057004a42c40d08751023e42ca033d0052002047c8014047803e013c03390a3000e008407e801b03c2062c7f78873055a018c0cd81810402011a033c04f000e008407e801b03c2062c0f28873055a018c0cd8181040211ec02b8fed023e3faa031c873018a0572027c0fd000e0324439815101ba0084027875b00362b6c07e8189150a01bc797404f822211ec63a404990c221b40c08239052a067a023c47b00ad01163ad81888077098478e400d846a418408d905e801304c46b1400780c603f40b5801b03c2001c0438009001a05f401d403f80fa40d201dcadb04ce00b2006c01d020a079c67584bb096e1b7429f80488013001c00e810503ce045c03180fd02d6078400484730a7a47e4006803b0a7e090201dc01d0ad60452006c0fd03c204fa004c00701fa078409f801b01fa001c05e81e7001200d427e4009800e045c07e81e1281205ac00d82bd05820024006939b1cd64e84131400d822e25ac0d6887a80130c7410d400783c2006c0b580fd00c6002401f800d032601cc0279409008a00ec01a8e6b00ce001c29e804708ea024402a92e7057901160f0801b02d603f4004800d03b6013c25d84b7008e08c406381930a86395c23a92d7012100fe0c981db281200fc9f188970976529c36e8045282a4972022c0c7278e08ac210857b041206ba006c009032601cc02780fd00360784006803f008901ce07e81e110e605244854045801a00d401d819308e614f499481a52812001c15e82c10a2e0a1428f85831c2e0152006d4a7096e01cc053800c801303f40f08009046602a40f080fd0012019c25d86dd0466076c031816b003602540f780af0026027c118804f01fa0784033875d23c6006c0b5806303b608cc25d86dd015e34ac00980db0a86094c022817715b502be03380db13e6177492e409583a60022033c03b007e0802004c0090eb600240d5801b01fa07840338035007e08740034067801206ac0574009803600240b58ca101fa013c0f09409016621cc42e81ef012a33ac0f592650976145c15e86db26ee019c97740958002025430690cf21a2062408d8f2d006a02d673d81028167006c00480fd015e00d401f825e815f03f40f0821d096d02b656d81bf17150256814902d024e40aa004c0fd03c2007c0cc80c703aa007c07e81e1033202d4a5391e32812044c0d480f903b6018c0278021003606ac0f78adb001201345e78dbf24ba02bc1da809480134b5c0048102812b30c4060958b18e5018e031801b178a03f40f0940902d601ea049c01f057101ee11281eb084e10d41d78d991ad637140498dd280eb32846cc81df1bbd018e113822501fa0784a04816b0036018c67580d503d21d740c1406380362f1402780fd03c210bc0318bad01022b6a031c00b00c6040c25b404f82d6078407e8ca7041a502402791c30579013e07e81e1281205ac1068ca700161d7415e402181fa05ac0f0815328f2013c03d8ca7015a0e84056815328f2013c03a802101fa025407840ad80f6080c1b9815328f2013c03a8021003605ac56d80fd03c203fc8e180ad03a62f7a056d479042e365c0568188812b01d4ad2801b02d62b6c650834b01fa05ac03d8ca704060dcc0a99479009e01d4010801b15b6078423580bf032e0f541e7842f035e10dc1c48d9729b203940c4407b82a651e402780752b4a008400d816b15b603f40f08095019221840b98ca100f602cc1a580bf0afd02ce059905902aa3c7a059c0b3025204bc82b407b81ba365c03d80b703f602ca03dc1f900f50256101837302a651e402780752b4a008400d816b15b603f40f09409012a) (ReplayFast.packedGroup 6 0x41405e82af07ae1434370800f064e008e2ee826a804302f4002887901fa006c010800702c22f140434007800a03f400d81e1080e001a010c00510ca000443b887110f203f40b581e10042008c15784070552328401f8025005a05fc13381690242207c014860d039100a683e8029217d00b601c860d21a23fb486b802d20f900e68168fe12062407c016c7df019500966289022804700840028865000221e407e816b003632840b38adb019a04ac0674021817a001443c80fd02d6006c0f0800902c2008408281e71cd607ac25d84b7044a1b7429f824e80430fec0024009800a03f40b583fb00850016004817d00120014439821c800f13549bd40058012001c07e816b0036078401080c9194e0014078802d02990016665930b252a0af400280e48043008402f800900b2040a010c01b0012001c07e816b0042029498140218012031c0039248803b017c042930303f90026003802101fa05ac00d81e115b60024653802500460074082810f008e00b49e5805f07ae057c43d940f0dc21b64420803d048a07dc01c8fea807b4dec1d68092807307dc00083c10bc200e409690e700c2438201ccff121e24dec00f824c805b06140fc81a71e5d007600e80250046002400d8adb004203f40b581e1007a00e40228041005900e656d80bd194207040df805f02be03cc2b8939b16fe012c10a825515bd00b601e80250046002400d8adb005a00e4022cdd303f232f201ec03d10ba075201ec04501a2009401180fd02d60024653801b15b6001c0f0803d009201fc07e8025000e006c56d8023030a07e40c48f2e809306140fc83d5009601340848ca11eae06fc0a2403d81fa05ac0048ca7004a0f5402280d1003a008c00d8adb000e0784024804b009a013c00f803c809f017ca07813b07ad01360478c4f037a2e0a024c3d70dc2071c112824b1aba4e3416d8e7a808b06ac0ff403d994206fc0388b7f026a02c2015c0ad1941007607e801d03b5009600480fd0036037c01581db004900ae07e801b0012037c92f816b01da07c40f0810f008a386401e88110056025c0c44045801203f40f886d9261607849c2925f021e21ec420816b194e211c12e866b00560af201ec0fd0036002406f925f03e2001c70c8077005703f40b5800901da006c06f925f021e20440f886d9261607849c2887b1082180c00391bf050210e412b847325fe007c01b402581fa00240e381e126164a540f886d90036037c92f816b01da332c034938d0cfe149c012802b008a06ac01e822c808b03f400d800901be497c0b580ed261607c4653804522464992022c6d9003e04043358307009a300a015c02501fa006c00480df24be05ac07681f1194e001c022801f0106014c15c866b00560134647816d009202ec80e40498a5e3faa022c00901fa07c436c930b270a497c0b5801b03c24994021818919d611cc0d582572aed00ae07e801b0012037c92f81f10e2605ac0769385194e2b6c00382a5045a19ac0268c8f008a21a4026805d04862f6471580010056207c1104045803603f400480df03a9009607e801b0012037c92f81f10db205ac0768069194e2b6c0f08097057e0af401280f5031206ac01ec81106d208f2012c16d007a005a011c00900362b6c07e816b03c2008c012931b2386011c024804504462f7c04e4049803a36cc0978cba808f03f40b5800923864c6c00d81e101b604145ef823b0eb6063a022c02510e6071c09e8041801203f40b591c300224c6c436801b15b6078405e802d0ace09ac5ef84d5011a20a422c949b1cb90096004801b15b6001c07e802501e200b46cc8039803a04140f3811702d607842b3826b011a05bca6c818c804b002407e816b0036078402f815f004a02f408295970a1a01e4152800f00f6576c135402581fa00240b583d70e26017ca07815f2796008c653802520a604b482a402581fa07840128041007204b48279071077e31340558c488073418c826906720d60efc030402581fa00e4012906a808341b40969072807303f44348065004a418c834906720ca1bb440f809b0e710096096902c8047001c813400981fa001c01180250296006c56d816b0082011c0228009194207840df8b7f03222b92004c045008e00e4430802300362b6c00381e1009e01240048d77035d013e0b58ca0808b05ac02280fd03c232540558c88808b006c56d80fd03c206fc0e0804f001207645bf4009807203f4003801b15b6009443088730082002406e815102e607e423d860d022201147b040098072006c56d81c1008e21b4012802301fa0784156875b1aba073c0c481bb20fe0024607404f80362b6c0df8023042603f40f0804f16fd011e01c8873004a006c56d80fd02d607840bd8ca1037e2dfc023804f81562dea023c03910e600940bd801b15b605ac65081bf00462dec003886102d63284439817b03c206fc5bf81c101fa1a240238b6680930124306916103ee401a024d16903ee403a023c5cd0e7e0f5403680470bd226544bc82a101ba05cc0fc860d0271011e0ba81d6808305ac650801b004601040108adb0382064c4a48c3c8083006c56d8021008206fc5b84041804205ac6374039804a001c019c0fd031500c60d98133030e415a012c16b017a3284011801b15b6001c07e8025037e00c40b0819503ee0484acb805927362e2a018c16b017a))) (q (ReplayFast.packedGroup 5 0x410e889680130abc07d881a8003000c002887901fa068c0038003000a21dc432887901fa05ac00d81e10012206c00f8ca10002004c00583fb0a9e05ec25b80e7018e4f12000c00d0002070c00a80170145003666c81f51b65002e002816b00360922000c001001a07d40ee400983c203f42a9800e800f000c002887901fa05ac00d81e1000e002400594a70032007603b8159034d00661eb801d0cd5004e002816b00364f6a005c0fd02d6001443b800b09a608743354009800e000c002887710f203f40f080090192529c2a9813d0326000c07e800510f205ac00d8ceb00560036006803a8013001c001800510f203f40f080fb0315001e0a68003000a21dc07e81e1002600640108007001200940618258804b001443c80130047000c0194009800a21e40098019000603f401a818a800f001407e82af000621e40b581e119420024003840707f60aa417d8023006a06d401881370abe35e40e083bc8047001407e82af00360aa417d8407000e000c438887902d6078473d808900aa099c0da80231af1008600c800510f203f4009800303c200bc01080c7004a001443b8204804b03f400d80b4804705041cd81368043099c0c540198006004c0028879019203f40f08011286e06dc0c490cf01ae4372009c013029a000c002887710f203f40b5801b03c2076c0118019038600840f18bc50101006600c80c500ee08dc3eb8189191e007c070822f02f2327464c8b43170e376c0134023855e083402f8037281e075498181470c0500860768170802f2f14665808a802b070c66c8cd703c5004e001800510ee21e407e816b03c2004c87390f1025a046c866820d1e75004e001800510ee21e407e90e721e2049c86d4011818e003e001800510ee0752001c1e1003605ac07e800500420094082817d00a2000c007801105e251bc33581d109a62f7c00980d30045004607e81e1003605ac0028021004a006405e887110ca15bc56d8571194e21dc43c8001002201bc54240119e4a3cc479b8f351e0e1c9407186e9103e1d8c18883c2801f0014010801b01fa05f402881e102d600943ca80990031000e05e81e102d603f40f381050042000c0be8011002a006c0028025001e09ac0b7802901d2004c269857100a215bc43b88790cd600b2008c0fd020a00840f0801b02d60014012817d03ce000c007826b0ae201442b780bd10ee21e4aed85dd00221b743718017005203a43c7802d84a219d454040298ba203ac100401782d6078407e81050042006c00281e7000625b2007c2290446089c0698bdf002d000e028856702fa02f4007800b2bb6134c12386d90dbe57ac0018792804b) (q (ReplayFast.packedGroup 1 0x8c000c0070006001443b887901fa0784004800100160844094811b21a1002e0f080fd02d600440e14001829a078407e800510f221dc00180070012) (ReplayFast.packedGroup 0 0x1c0b580fd0002000c002887910ee002400e82af00be055a004c00510f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41186 : (runProg 6 (evenMask 217) (s41186,get4 s41186 0) p41186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h62 h63 h80 h84 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have good : Claims4 f s41186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2879,Z7238,(R u1 Z3 1)⟩,⟨(R (R Z590 u16 16) u44 44),Z4738,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1451,(R (R Z5582 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u108 Z2178 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R Z167 u20 20),(R u109 (R u93 Z3150 93) 109),(R (R Z7405 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u84 Z969 84),(R (R Z4899 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1629 u16 16),(R (R Z5784 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩⟩,⟨⟨(R Z322 u39 39),Z3488,Z7489,(R Z322 u39 39)⟩,⟨Z1147,Z5111,Z1147,Z1147⟩,⟨Z1854,Z6050,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3675,Z7733,Z472⟩,⟨(R u29 Z1267 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2023 103),Z6198,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2763,Z6909,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2916,(R (R Z7294 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4773,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2224 108),Z6390,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z194,Z3326,(R (R Z7425 u16 16) u80 80),Z194⟩,⟨(R u84 Z1025 84),(R (R Z4965 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1736 u33 33),(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2386 45),Z6554,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3534,Z7517,(R u103 Z344 103)⟩,⟨Z1186,(R (R Z5146 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6084,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6773,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z501,Z3737,Z7774,Z501⟩,⟨Z1341,Z5439,Z1341,Z1341⟩,⟨Z2049,Z6244,Z2049,Z2049⟩,⟨(R (R Z2808 u39 39) u63 63),Z6974,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2997 u126 126),Z7314,(R u65 Z71 65)⟩,⟨Z724,Z4816,Z724,Z724⟩,⟨Z1500,Z5668,Z1500,Z1500⟩,⟨(R u108 Z2281 108),Z6434,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z264,Z3373,(R (R Z7445 u16 16) u80 80),Z264⟩,⟨(R u84 Z1041 84),(R (R Z5011 u63 63) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1774,Z5974,Z1774,Z1774⟩,⟨(R u108 Z2467 108),Z6592,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z377 u16 16),Z3585,Z7635,(R Z377 u16 16)⟩,⟨Z1211,(R (R Z5182 u63 63) u127 127),Z1211,Z1211⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R Z2649 u60 60),Z6813,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z522,Z3797,Z522,Z522⟩,⟨Z1370,Z5474,Z1370,Z1370⟩,⟨Z2071,Z6288,Z2071,Z2071⟩,⟨Z2842,(R (R Z7080 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 (R u108 Z3086 108) 124),Z7364,(R u65 Z125 65)⟩,⟨(R u84 Z922 84),(R (R Z4857 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),Z6470,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z291,Z3433,(R (R Z7464 u16 16) u80 80),Z291⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3632,Z7688,(R Z403 u80 80)⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨Z1974,Z6160,Z1974,Z1974⟩,⟨Z2681,Z6848,Z2681,Z2681⟩⟩,⟨⟨Z556,Z3843,Z556,Z556⟩,⟨Z1419,Z5522,Z1419,Z1419⟩,⟨Z2144,(R (R Z6316 u16 16) u80 80),Z2144,Z2144⟩,⟨Z2859,(R (R Z7173 u16 16) u80 80),Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2883,Z7249,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u108 Z595 108),Z4753,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 Z1455 124),Z5589,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2187,Z6356,Z2187,Z2187⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z3286 u60 60) u62 62) u63 63),(R (R Z7409 u16 16) u80 80),(R u84 Z177 84)⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨Z1637,(R (R Z5805 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u45 Z2334 45),Z6520,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z329,Z3495,Z7495,Z329⟩,⟨Z1155,Z5116,Z1155,Z1155⟩,⟨(R u108 Z1858 108),Z6058,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2555 113),Z6743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z3691,Z7739,Z478⟩,⟨(R u93 Z1292 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6210,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2773,(R (R Z6936 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2939 113),(R (R Z7298 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4783 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5633,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6402,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z226 65),Z3335,(R (R Z7430 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u84 Z1029 84),Z4980,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1751,Z5907,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6562,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z353,Z3545,Z7529,Z353⟩,⟨Z1195,Z5153,Z1195,Z1195⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z505,Z3760,Z7803,Z505⟩,⟨Z1348,(R (R Z5452 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z6254,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7053 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3028 124),Z7318,(R u1 Z91 1)⟩,⟨(R Z771 u80 80),(R (R Z4825 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6442,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z275,Z3385,(R (R Z7450 u16 16) u80 80),Z275⟩,⟨(R u93 Z1076 93),(R (R Z5027 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5982,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2485 u80 80),Z6600,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z382,Z3594,Z7652,Z382⟩,⟨Z1221,Z5208,Z1221,Z1221⟩,⟨Z1962,Z6130,Z1962,Z1962⟩,⟨(R (R Z2653 u20 20) u60 60),Z6823,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3811,Z536,Z536⟩,⟨Z1394,(R (R Z5493 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2082,(R (R Z6298 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2846,Z7084,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 (R u108 Z3090 108) 124),Z7374,(R u65 Z129 65)⟩,⟨Z926,(R (R Z4866 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2316 109),Z6478,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z295,Z3451,(R (R Z7474 u16 16) u80 80),Z295⟩,⟨Z1128,Z5088,Z1128,Z1128⟩,⟨Z1837,Z6022,Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3639,Z7695,(R u1 Z408 1)⟩,⟨(R u84 Z1240 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2006 103),Z6172,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2719 113),Z6857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,Z3853,Z560,Z560⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5531 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2158 u44 44),(R (R Z6320 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2867,(R (R Z7191 u16 16) u80 80),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2887,Z7257,(R u65 Z24 65)⟩,⟨(R u108 Z606 108),Z4759,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5597 u63 63) u127 127),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2211 u44 44),Z6366,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z3314 u126 126) u127 127),(R (R Z7413 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),Z4924,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1655 u80 80),(R (R Z5813 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2357 109),Z6530,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3501,Z7506,(R u103 Z333 103)⟩,⟨Z1167,(R (R Z5125 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u108 Z1862 108),Z6066,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2574,Z6756,Z2574,Z2574⟩⟩,⟨⟨Z488,Z3708,Z7745,Z488⟩,⟨Z1309,Z5422,Z1309,Z1309⟩,⟨Z2041,Z6220,Z2041,Z2041⟩,⟨(R Z2782 u126 126),(R (R Z6945 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2968 u60 60) u62 62),(R (R Z7304 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z695 u16 16),Z4803,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6412,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z244,Z3352,(R (R Z7435 u16 16) u80 80),Z244⟩,⟨(R u84 Z1033 84),Z4987,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨Z2449,Z6570,Z2449,Z2449⟩⟩,⟨⟨Z359,Z3566,Z7537,Z359⟩,⟨Z1199,Z5159,Z1199,Z1199⟩,⟨Z1937,Z6103,Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z3764,Z7809,Z509⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R u103 Z2062 103),Z6262,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2819 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3035 124),Z7344,(R u1 Z101 1)⟩,⟨Z776,(R (R Z4837 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1527 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z6450,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z282,Z3399,(R (R Z7455 u16 16) u80 80),Z282⟩,⟨(R u93 Z1088 93),(R (R Z5041 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1809 103),Z5992,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2495 49),Z6614,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z389,Z3613,Z7663,Z389⟩,⟨(R u84 Z1228 84),Z5218,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6833,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z544,Z3821,Z544,Z544⟩,⟨Z1408,(R (R Z5505 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2110 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2851,Z7091,Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z146,(R u124 (R u108 Z3094 108) 124),Z7386,Z146⟩,⟨Z936,Z4872,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z6486,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z299,Z3456,(R (R Z7478 u16 16) u80 80),Z299⟩,⟨Z1137,Z5093,Z1137,Z1137⟩,⟨(R u108 Z1846 108),Z6030,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2527 49),Z6690,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3645,Z7706,(R u65 Z447 65)⟩,⟨(R u84 Z1244 84),(R (R Z5266 u62 62) u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2010 103),Z6180,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2744,Z6862,Z2744,Z2744⟩⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,⟨(R u124 Z1443 124),Z5542,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2164 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2871,(R (R Z7196 u16 16) u80 80),Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z2891,Z7267,Z35⟩,⟨Z618,(R (R Z4767 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1472 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2219 108),Z6382,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z185,Z3320,(R (R Z7419 u16 16) u80 80),Z185⟩,⟨(R u84 Z1021 84),Z4957,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,(R (R Z5848 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z6540,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z340,Z3527,Z7511,Z340⟩,⟨Z1172,(R (R Z5137 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u45 Z1879 45),Z6078,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),Z6766,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z3716,Z7756,Z496⟩,⟨Z1323,Z5432,Z1323,Z1323⟩,⟨Z2045,(R (R Z6234 u16 16) u80 80),Z2045,Z2045⟩,⟨(R Z2786 u126 126),Z6949,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2972 u60 60) u62 62),Z7308,(R u65 Z67 65)⟩,⟨(R Z719 u80 80),(R (R Z4811 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5654,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6420,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z256,Z3359,(R (R Z7440 u16 16) u80 80),Z256⟩,⟨(R u84 Z1037 84),(R (R Z5001 u63 63) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1761 u97 97),Z5966,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2459 u16 16),Z6584,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z366,Z3575,Z7570,Z366⟩,⟨Z1204,Z5174,Z1204,Z1204⟩,⟨Z1947,(R (R Z6112 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z513,Z3773,Z7839,Z513⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨(R u103 Z2066 103),Z6276,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2832 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3082 124),Z7354,(R u65 Z115 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4848 u63 63) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z6458,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z287,Z3422,(R (R Z7459 u16 16) u80 80),Z287⟩,⟨Z1107,(R (R Z5053 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1821,Z6000,Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z6622,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z398,Z3617,Z7677,Z398⟩,⟨(R u84 Z1232 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1970,Z6152,Z1970,Z1970⟩,⟨(R u124 Z2671 124),Z6842,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z550,Z3829,Z550,Z550⟩,⟨Z1412,Z5514,Z1412,Z1412⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2855,Z7110,Z2855,Z2855⟩⟩⟩,⟨⟨⟨Z163,(R u124 (R u108 Z3098 108) 124),(R (R Z7400 u16 16) u80 80),Z163⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4888 u63 63) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1606,(R (R Z5759 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6496,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z308,Z3463,(R (R Z7484 u16 16) u80 80),Z308⟩,⟨Z1143,(R (R Z5101 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1850,(R (R Z6042 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6698,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z463,Z3656,Z7711,Z463⟩,⟨Z1251,Z5279,Z1251,Z1251⟩,⟨(R u103 Z2016 103),Z6188,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2756 u62 62),Z6877,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z573,Z3881,Z573,Z573⟩,⟨(R u84 Z1447 84),(R (R Z5557 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2173 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2875,Z7202,Z2875,Z2875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2880,Z7239,(R u1 Z4 1)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R Z4749 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 Z1452 124),(R (R Z5583 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2179,(R (R Z6348 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨(R u84 Z173 84),(R u109 (R u93 Z3151 93) 109),(R (R Z7406 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z970 84),(R (R Z4900 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1630 u16 16),(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3489,Z7490,(R Z323 u39 39)⟩,⟨Z1148,(R (R Z5113 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u108 Z1855 108),Z6052,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2552 113),Z6723,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z474,Z3677,Z7735,Z474⟩,⟨(R u93 Z1281 93),Z5299,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),Z6200,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2764,Z6918,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2921 113),(R (R Z7295 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4774,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2225 108),Z6392,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3327,(R (R Z7426 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1026 84),Z4968,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1737 u33 33),(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2395 45),Z6556,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3536,Z7518,(R u103 Z345 103)⟩,⟨Z1190,(R (R Z5147 u63 63) u127 127),Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z6086,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,Z3756,Z7775,Z502⟩,⟨Z1344,(R (R Z5441 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2050,Z6246,Z2050,Z2050⟩,⟨(R Z2809 u63 63),Z6991,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z2999,Z7315,Z88⟩,⟨(R Z746 u16 16),Z4817,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5670 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6436,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z267,Z3375,(R (R Z7447 u16 16) u80 80),Z267⟩,⟨Z1042,Z5014,Z1042,Z1042⟩,⟨(R (R Z1788 u33 33) u39 39),Z5976,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u108 Z2472 108),Z6594,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z378 u16 16),Z3589,Z7643,(R Z378 u16 16)⟩,⟨Z1215,(R (R Z5188 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨(R (R Z2650 u20 20) u60 60),Z6819,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z524,Z3799,Z524,Z524⟩,⟨Z1380,Z5477,Z1380,Z1380⟩,⟨Z2072,Z6292,Z2072,Z2072⟩,⟨Z2843,(R (R Z7081 u16 16) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3087 124),Z7371,(R u65 Z126 65)⟩,⟨(R u84 Z923 84),(R (R Z4858 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),(R (R Z5716 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z6472,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z292,Z3434,(R (R Z7465 u16 16) u80 80),Z292⟩,⟨Z1116,Z5064,Z1116,Z1116⟩,⟨Z1830,Z6016,Z1830,Z1830⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3633,Z7689,(R Z404 u80 80)⟩,⟨Z1237,Z5249,Z1237,Z1237⟩,⟨Z1975,Z6162,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z557,Z3847,Z557,Z557⟩,⟨Z1425,Z5523,Z1425,Z1425⟩,⟨Z2153,(R (R Z6317 u16 16) u80 80),Z2153,Z2153⟩,⟨Z2860,Z7179,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2884,Z7251,(R u65 Z19 65)⟩,⟨Z599,Z4754,Z599,Z599⟩,⟨(R u84 Z1456 84),Z5592,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩⟩,⟨⟨Z178,(R u124 Z3307 124),(R (R Z7410 u16 16) u80 80),Z178⟩,⟨Z980,Z4916,Z980,Z980⟩,⟨Z1650,(R (R Z5806 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u45 Z2336 45),Z6522,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3496,Z7501,(R u103 Z330 103)⟩,⟨Z1158,Z5117,Z1158,Z1158⟩,⟨(R u108 Z1859 108),Z6060,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2556 113),Z6748,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z480,Z3694,Z7740,Z480⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),Z6212,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2776,(R (R Z6938 u16 16) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2942,(R (R Z7299 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z671,Z4799,Z671,Z671⟩,⟨(R u93 Z1489 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z6404,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z227 65),Z3337,(R (R Z7432 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u84 Z1030 84),Z4981,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1753,Z5915,Z1753,Z1753⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z354,Z3546,Z7533,Z354⟩,⟨Z1196,(R (R Z5155 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1925,Z6094,Z1925,Z1925⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z506,Z3761,Z7804,Z506⟩,⟨Z1350,(R (R Z5453 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u103 Z2058 103),Z6256,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7054,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3029 124),Z7323,(R u1 Z92 1)⟩,⟨(R Z772 u80 80),Z4828,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5691 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6444,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z276,Z3393,(R (R Z7451 u16 16) u80 80),Z276⟩,⟨(R u93 Z1077 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z5986,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z383,Z3595,Z7654,Z383⟩,⟨(R Z1224 u20 20),Z5211,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨(R (R Z2654 u20 20) u60 60),Z6829,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z539,Z3813,Z539,Z539⟩,⟨Z1400,(R (R Z5497 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2083,(R (R Z6300 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2847,Z7085,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3091 124),Z7375,(R u65 Z130 65)⟩,⟨Z927,(R (R Z4867 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6480,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z296,Z3452,(R (R Z7475 u16 16) u80 80),Z296⟩,⟨Z1133,Z5089,Z1133,Z1133⟩,⟨(R Z1840 u44 44),Z6024,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z429,Z3641,Z7696,Z429⟩,⟨Z1241,Z5261,Z1241,Z1241⟩,⟨(R u103 Z2007 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2720 113),Z6858,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,Z3854,Z561,Z561⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R Z2159 u44 44),(R (R Z6326 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2868,(R (R Z7192 u16 16) u80 80),Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,Z7259,(R u65 Z25 65)⟩,⟨(R u108 Z607 108),Z4761,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1468 29),Z5599,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2212 u44 44),Z6368,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z182,Z3317,(R (R Z7414 u16 16) u80 80),Z182⟩,⟨(R u84 Z1018 84),(R (R Z4935 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z334,Z3503,Z7507,Z334⟩,⟨Z1169,(R (R Z5126 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1863,Z6068,Z1863,Z1863⟩,⟨Z2575,Z6758,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3710,Z7746,Z491⟩,⟨Z1318,Z5427,Z1318,Z1318⟩,⟨Z2042,Z6222,Z2042,Z2042⟩,⟨Z2783,Z6946,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2969 u60 60) u62 62),(R (R Z7305 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z714,Z4804,Z714,Z714⟩,⟨(R u93 Z1493 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2273 108),Z6414,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z247,Z3353,(R (R Z7436 u16 16) u80 80),Z247⟩,⟨(R u84 Z1034 84),(R (R Z4989 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨(R Z2456 u44 44),Z6572,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z360,Z3570,Z7552,Z360⟩,⟨Z1200,(R (R Z5163 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1940,Z6106,Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z510,Z3765,Z7833,Z510⟩,⟨Z1356,Z5460,Z1356,Z1356⟩,⟨(R u103 Z2063 103),Z6264,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2820,(R (R Z7070 u16 16) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3051 u127 127),Z7345,(R u1 Z102 1)⟩,⟨Z883,Z4839,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z6452,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z284,Z3401,(R (R Z7456 u16 16) u80 80),Z284⟩,⟨(R Z1091 u81 81),(R (R Z5045 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1815 u97 97),Z5994,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2496 49),Z6616,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z391,Z3614,Z7666,Z391⟩,⟨Z1229,(R (R Z5220 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1967,Z6140,Z1967,Z1967⟩,⟨(R u124 Z2665 124),Z6834,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z545,Z3823,Z545,Z545⟩,⟨Z1409,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2115 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z7092,Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z148,(R u124 (R u108 Z3095 108) 124),Z7387,Z148⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4874 u62 62) u126 126),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6488,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z300,Z3458,(R (R Z7479 u16 16) u80 80),Z300⟩,⟨Z1139,Z5096,Z1139,Z1139⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6692,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3647,Z7707,Z455⟩,⟨(R u84 Z1245 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2012 103),Z6182,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2750,Z6869,Z2750,Z2750⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R u84 Z1444 84),Z5547,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2166 108),(R (R Z6334 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2872,(R (R Z7197 u16 16) u80 80),Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2892,Z7269,(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4769,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z5608,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2220 108),Z6384,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3321,(R (R Z7421 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z1022 84),Z4959,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1723,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z1723,Z1723⟩,⟨(R Z2381 u126 126),Z6546,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z3528,Z7512,(R u103 Z341 103)⟩,⟨Z1173,Z5139,Z1173,Z1173⟩,⟨(R u45 Z1880 45),Z6079,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),Z6769,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3719,Z7770,Z497⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨Z2046,(R (R Z6236 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2787,Z6950,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z2976 124),Z7309,(R u65 Z68 65)⟩,⟨(R Z720 u80 80),(R (R Z4812 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5656,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2277 108),Z6426,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z261,Z3361,(R (R Z7442 u16 16) u80 80),Z261⟩,⟨(R u84 Z1038 84),Z5005,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1762 u97 97),Z5968,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6586,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z369,Z3578,Z7607,Z369⟩,⟨Z1205,(R (R Z5176 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨(R u113 Z2617 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z515,Z3793,Z7845,Z515⟩,⟨Z1360,Z5466,Z1360,Z1360⟩,⟨Z2068,Z6278,Z2068,Z2068⟩,⟨(R Z2835 u127 127),(R (R Z7076 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3083 124),Z7356,(R u65 Z116 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z4849,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1534 93),Z5708,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2304 45),Z6460,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z288,Z3427,(R (R Z7460 u16 16) u80 80),Z288⟩,⟨Z1108,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z1108,Z1108⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3618,Z7678,(R Z400 u80 80)⟩,⟨(R u84 Z1233 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1971,Z6154,Z1971,Z1971⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6843,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z551,Z3830,Z551,Z551⟩,⟨Z1413,Z5517,Z1413,Z1413⟩,⟨(R u109 Z2128 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2856,Z7147,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u124 Z3100 124),(R (R Z7401 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z962 u17 17),Z4890,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1624,(R (R Z5760 u63 63) u127 127),Z1624,Z1624⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z314,Z3464,(R (R Z7485 u16 16) u80 80),Z314⟩,⟨Z1144,Z5104,Z1144,Z1144⟩,⟨Z1851,(R (R Z6044 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6700,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,Z3661,Z7718,Z465⟩,⟨(R u29 Z1255 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),Z6192,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,Z6880,Z2757,Z2757⟩⟩,⟨⟨Z579,Z3890,Z579,Z579⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5558 u63 63) u127 127),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2175 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2876,Z7203,Z2876,Z2876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2881,Z7240,(R u1 Z5 1)⟩,⟨Z593,(R (R Z4750 u63 63) u127 127),Z593,Z593⟩,⟨(R u84 Z1453 84),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2180,Z6350,Z2180,Z2180⟩⟩,⟨⟨Z174,Z3264,(R (R Z7407 u16 16) u80 80),Z174⟩,⟨(R u84 Z971 84),(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1631 u16 16),(R (R Z5800 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3491,Z7491,(R Z325 u39 39)⟩,⟨Z1149,(R (R Z5114 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6725,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3679,Z7736,Z475⟩,⟨(R u93 Z1286 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),Z6202,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2770,(R (R Z6932 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2927 113),(R (R Z7296 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4775,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,Z6394,Z2230,Z2230⟩⟩,⟨⟨Z218,Z3328,(R (R Z7428 u16 16) u80 80),Z218⟩,⟨(R u84 Z1027 84),(R (R Z4978 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1749,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1749,Z1749⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6558,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3540,Z7522,(R u103 Z346 103)⟩,⟨Z1191,Z5148,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6088,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z3758,Z7782,Z503⟩,⟨Z1345,(R (R Z5442 u63 63) u127 127),Z1345,Z1345⟩,⟨(R Z2053 u39 39),Z6248,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2810 u39 39),Z7011,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3021 u60 60) u63 63),Z7316,(R u1 Z89 1)⟩,⟨(R Z747 u16 16),Z4822,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2283 108),Z6438,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z268,Z3378,(R (R Z7448 u16 16) u80 80),Z268⟩,⟨(R u29 Z1044 29),Z5017,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1789 u33 33),Z5978,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u108 Z2473 108),Z6596,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z379 u16 16),Z3591,Z7644,(R Z379 u16 16)⟩,⟨Z1216,(R (R Z5189 u63 63) u127 127),Z1216,Z1216⟩,⟨Z1960,Z6126,Z1960,Z1960⟩,⟨(R Z2651 u20 20),Z6820,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z531,Z3800,Z531,Z531⟩,⟨Z1381,(R (R Z5479 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2075,(R (R Z6294 u16 16) u80 80),Z2075,Z2075⟩,⟨Z2844,Z7082,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 (R u108 Z3088 108) 124),Z7372,(R u65 Z127 65)⟩,⟨(R u84 Z924 84),Z4859,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),Z5718,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),Z6474,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z293,Z3436,(R (R Z7466 u16 16) u80 80),Z293⟩,⟨Z1117,(R (R Z5071 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6662,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3635,Z7691,(R Z405 u80 80)⟩,⟨(R u84 Z1238 84),Z5254,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z6164,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6854,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,Z3848,Z558,Z558⟩,⟨(R (R Z1437 u20 20) u60 60),Z5526,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2156,(R (R Z6318 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2864,Z7180,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2885,Z7252,(R u65 Z20 65)⟩,⟨(R u108 Z600 108),Z4755,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5594,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2209,Z6360,Z2209,Z2209⟩⟩,⟨⟨(R u84 Z179 84),(R u124 Z3308 124),(R (R Z7411 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R Z988 u81 81),(R (R Z4919 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1653 u80 80),(R (R Z5809 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2338 45),Z6524,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z331,Z3498,Z7502,Z331⟩,⟨Z1160,Z5118,Z1160,Z1160⟩,⟨Z1860,Z6062,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z483,Z3696,Z7742,Z483⟩,⟨(R u93 Z1299 93),Z5418,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2029 103),Z6216,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R (R Z6941 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2946,(R (R Z7301 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),Z4800,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2269 108),Z6408,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3339,(R (R Z7433 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u84 Z1031 84),Z4985,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6566,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z356,Z3547,Z7535,Z356⟩,⟨Z1197,(R (R Z5156 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1928,Z6096,Z1928,Z1928⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z507,Z3762,Z7805,Z507⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨(R u103 Z2059 103),Z6258,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2816 103),Z7060,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3033 124),Z7324,(R u1 Z99 1)⟩,⟨(R Z773 u80 80),Z4829,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6446,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z277,Z3395,(R (R Z7452 u16 16) u80 80),Z277⟩,⟨(R u93 Z1082 93),Z5037,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),Z5988,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2491 49),Z6608,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z385,Z3596,Z7661,Z385⟩,⟨(R Z1226 u20 20),Z5213,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1964,Z6134,Z1964,Z1964⟩,⟨(R u124 Z2659 124),Z6830,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z541,Z3816,Z541,Z541⟩,⟨Z1406,(R (R Z5498 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u45 Z2084 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2849,Z7086,Z2849,Z2849⟩⟩⟩,⟨⟨⟨Z139,(R u124 (R u108 Z3092 108) 124),Z7376,Z139⟩,⟨Z929,Z4869,Z929,Z929⟩,⟨(R u93 Z1581 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z6482,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z297,Z3454,(R (R Z7476 u16 16) u80 80),Z297⟩,⟨Z1134,Z5091,Z1134,Z1134⟩,⟨(R Z1842 u44 44),Z6026,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3642,Z7697,(R u65 Z434 65)⟩,⟨Z1242,Z5262,Z1242,Z1242⟩,⟨(R u103 Z2008 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2731,Z6860,Z2731,Z2731⟩⟩,⟨⟨Z562,Z3855,Z562,Z562⟩,⟨(R u84 Z1441 84),Z5538,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2160 u44 44),(R (R Z6328 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2869,(R (R Z7193 u16 16) u80 80),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2889,Z7260,(R u65 Z28 65)⟩,⟨(R u108 Z611 108),Z4764,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1469 29),Z5601,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2217 108),Z6378,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3318,(R (R Z7415 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u84 Z1019 84),(R (R Z4936 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1657 u80 80),(R (R Z5841 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3505,Z7508,(R u103 Z335 103)⟩,⟨Z1170,Z5132,Z1170,Z1170⟩,⟨Z1867,Z6070,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6759,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3712,Z7747,Z492⟩,⟨Z1321,(R (R Z5430 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2043,Z6224,Z2043,Z2043⟩,⟨(R Z2784 u126 126),Z6947,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2970 u60 60),(R (R Z7306 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z715,Z4806,Z715,Z715⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6416,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z249,Z3355,(R (R Z7438 u16 16) u80 80),Z249⟩,⟨(R u84 Z1035 84),(R (R Z4990 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1759 u97 97),Z5962,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6578,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z363,Z3572,Z7553,Z363⟩,⟨Z1201,(R (R Z5164 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1943,Z6108,Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z511,Z3767,Z7834,Z511⟩,⟨Z1357,(R (R Z5462 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u103 Z2064 103),Z6270,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),(R (R Z7072 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3079 124),Z7347,(R u1 Z103 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z4840,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z6454,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z285,Z3403,(R (R Z7457 u16 16) u80 80),Z285⟩,⟨Z1095,(R (R Z5046 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u49 Z2499 49),Z6618,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z392,Z3615,Z7673,Z392⟩,⟨Z1230,(R (R Z5221 u63 63) u127 127),Z1230,Z1230⟩,⟨Z1968,Z6146,Z1968,Z1968⟩,⟨(R u84 Z2667 84),Z6839,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z546,Z3824,Z546,Z546⟩,⟨Z1410,Z5510,Z1410,Z1410⟩,⟨(R u109 Z2116 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,Z7093,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z3096 124),(R (R Z7398 u16 16) u80 80),Z159⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4875 u63 63) u127 127),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6492,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z303,Z3460,(R (R Z7481 u16 16) u80 80),Z303⟩,⟨Z1140,Z5098,Z1140,Z1140⟩,⟨Z1848,Z6036,Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6694,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3649,Z7708,Z459⟩,⟨(R u84 Z1246 84),(R (R Z5275 u62 62) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u103 Z2013 103),Z6184,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2753,Z6874,Z2753,Z2753⟩⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,⟨Z1445,(R (R Z5549 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2170,(R (R Z6336 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2873,(R (R Z7200 u16 16) u80 80),Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2893,Z7278,(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4770,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1479 29),Z5610,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u108 Z2222 108),Z6386,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3324,(R (R Z7422 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1023 84),Z4962,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1734 u33 33),(R (R Z5858 u62 62) u126 126),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2382,Z6548,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z342 103),Z3531,Z7513,(R u103 Z342 103)⟩,⟨Z1180,Z5141,Z1180,Z1180⟩,⟨(R (R Z1894 u33 33) u39 39),Z6080,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),Z6770,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z498,Z3733,Z7771,Z498⟩,⟨Z1328,Z5434,Z1328,Z1328⟩,⟨Z2047,Z6238,Z2047,Z2047⟩,⟨Z2791,Z6951,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2987 124),Z7310,(R u65 Z69 65)⟩,⟨(R Z721 u80 80),Z4814,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6428,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z262,Z3368,(R (R Z7443 u16 16) u80 80),Z262⟩,⟨(R u84 Z1039 84),Z5008,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1763 u97 97),(R (R Z5970 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6588,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z372,Z3581,Z7608,Z372⟩,⟨Z1209,(R (R Z5177 u63 63) u127 127),Z1209,Z1209⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨Z518,Z3794,Z518,Z518⟩,⟨Z1368,Z5469,Z1368,Z1368⟩,⟨Z2069,Z6280,Z2069,Z2069⟩,⟨Z2840,(R (R Z7077 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 (R u108 Z3084 108) 124),Z7357,(R u65 Z117 65)⟩,⟨(R u84 Z920 84),Z4850,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1553,Z5711,Z1553,Z1553⟩,⟨(R u45 Z2305 45),Z6462,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z289,Z3430,(R (R Z7462 u16 16) u80 80),Z289⟩,⟨Z1111,Z5058,Z1111,Z1111⟩,⟨Z1824,Z6008,Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6626,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3619,Z7681,(R Z401 u80 80)⟩,⟨(R u84 Z1234 84),Z5236,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1972,Z6156,Z1972,Z1972⟩,⟨(R u84 Z2673 84),Z6846,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,⟨Z1414,(R (R Z5520 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2133 u97 97),(R (R Z6312 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2857,Z7148,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3105,(R (R Z7402 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z967 84),(R (R Z4892 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1627 u16 16),(R (R Z5772 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z317,Z3465,(R (R Z7486 u16 16) u80 80),Z317⟩,⟨Z1145,Z5106,Z1145,Z1145⟩,⟨(R u108 Z1852 108),Z6046,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2549 113),Z6704,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z466,Z3668,Z7719,Z466⟩,⟨(R u29 Z1261 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),Z6194,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2759 u62 62),(R (R Z6886 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4733,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u124 Z1449 124),(R (R Z5571 u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2176 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2877,Z7204,Z2877,Z2877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2882,Z7248,(R u1 Z8 1)⟩,⟨Z594,Z4751,Z594,Z594⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5588,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2182,Z6354,Z2182,Z2182⟩⟩,⟨⟨Z176,Z3284,(R (R Z7408 u16 16) u80 80),Z176⟩,⟨(R u84 Z972 84),Z4910,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1632 u16 16),(R (R Z5801 u63 63) u127 127),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z328,Z3493,Z7492,Z328⟩,⟨Z1154,Z5115,Z1154,Z1154⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u113 Z2554 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z477,Z3689,Z7738,Z477⟩,⟨(R u93 Z1287 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),Z6204,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2772,(R (R Z6934 u16 16) u80 80),Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2933 113),(R (R Z7297 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4782 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,Z6398,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z221 65),Z3333,(R (R Z7429 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z1028 84),Z4979,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1750,Z5879,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6560,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z347,Z3542,Z7528,Z347⟩,⟨Z1193,Z5150,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6090,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z504,Z3759,Z7784,Z504⟩,⟨Z1347,Z5448,Z1347,Z1347⟩,⟨(R Z2055 u39 39),Z6252,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2811 u39 39) u63 63),Z7039,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3023 u60 60),Z7317,(R u1 Z90 1)⟩,⟨(R Z748 u16 16),(R (R Z4824 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5674,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6440,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z270,Z3382,(R (R Z7449 u16 16) u80 80),Z270⟩,⟨(R u93 Z1070 93),(R (R Z5019 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5980,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u108 Z2478 108),Z6598,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z380,Z3593,Z7646,Z380⟩,⟨Z1217,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z1217,Z1217⟩,⟨Z1961,Z6128,Z1961,Z1961⟩,⟨(R (R Z2652 u20 20) u60 60),Z6821,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z533,Z3810,Z533,Z533⟩,⟨Z1383,(R (R Z5492 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2076,(R (R Z6296 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2845,Z7083,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3089 124),Z7373,(R u65 Z128 65)⟩,⟨(R u84 Z925 84),Z4864,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1565 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2315 109),Z6476,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z294,Z3437,(R (R Z7467 u16 16) u80 80),Z294⟩,⟨Z1119,(R (R Z5072 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1834,Z6020,Z1834,Z1834⟩,⟨Z2522,Z6664,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3637,Z7692,Z406⟩,⟨(R u84 Z1239 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2004 103),Z6170,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2713 113),Z6855,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,Z3849,Z559,Z559⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5530 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2157 u44 44),(R (R Z6319 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2866,(R (R Z7188 u16 16) u80 80),Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2886,Z7255,(R u65 Z21 65)⟩,⟨(R u108 Z601 108),Z4758,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1458 124),(R (R Z5596 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2210 u44 44),Z6362,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z180,(R u124 Z3309 124),(R (R Z7412 u16 16) u80 80),Z180⟩,⟨(R u84 Z1016 84),(R (R Z4920 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1654,(R (R Z5812 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u109 Z2356 109),Z6528,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z332,Z3500,Z7503,Z332⟩,⟨Z1165,Z5122,Z1165,Z1165⟩,⟨(R u108 Z1861 108),Z6064,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2558 113),Z6755,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z486,Z3707,Z7743,Z486⟩,⟨Z1307,Z5420,Z1307,Z1307⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨(R Z2781 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2956,(R (R Z7302 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z694 u16 16),Z4802,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2270 108),Z6410,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3351,(R (R Z7434 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u84 Z1032 84),Z4986,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨Z2435,Z6568,Z2435,Z2435⟩⟩,⟨⟨Z357,Z3550,Z7536,Z357⟩,⟨Z1198,Z5158,Z1198,Z1198⟩,⟨Z1936,Z6102,Z1936,Z1936⟩,⟨(R u113 Z2605 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z508,Z3763,Z7808,Z508⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R u103 Z2060 103),Z6260,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2817,(R (R Z7068 u16 16) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3034 124),Z7326,(R u1 Z100 1)⟩,⟨(R Z774 u80 80),(R (R Z4836 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1526 u62 62),Z5694,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u108 Z2290 108),Z6448,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z281,Z3397,(R (R Z7453 u16 16) u80 80),Z281⟩,⟨(R u93 Z1083 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z5990,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2492 49),Z6612,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z386,Z3602,Z7662,Z386⟩,⟨(R Z1227 u20 20),Z5215,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1965,Z6136,Z1965,Z1965⟩,⟨(R u124 Z2662 124),Z6831,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z543,Z3818,Z543,Z543⟩,⟨Z1407,(R (R Z5504 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2089 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2850,Z7089,Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3093 124),Z7383,Z141⟩,⟨(R Z934 u81 81),Z4870,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1582 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z6484,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z298,Z3455,(R (R Z7477 u16 16) u80 80),Z298⟩,⟨Z1135,Z5092,Z1135,Z1135⟩,⟨Z1845,Z6028,Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3644,Z7699,(R u65 Z441 65)⟩,⟨Z1243,Z5264,Z1243,Z1243⟩,⟨(R u103 Z2009 103),Z6178,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2734,Z6861,Z2734,Z2734⟩⟩,⟨⟨Z563,Z3857,Z563,Z563⟩,⟨Z1442,(R (R Z5541 u63 63) u127 127),Z1442,Z1442⟩,⟨(R Z2162 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2870,(R (R Z7194 u16 16) u80 80),Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2890,Z7266,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z612 u80 80),(R (R Z4766 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2218 108),Z6380,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3319,(R (R Z7418 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z1020 84),Z4955,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1658 u80 80),(R (R Z5842 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2362 109),Z6538,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3506,Z7510,(R u103 Z336 103)⟩,⟨Z1171,(R (R Z5136 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z3715,Z7754,Z495⟩,⟨Z1322,Z5431,Z1322,Z1322⟩,⟨Z2044,Z6228,Z2044,Z2044⟩,⟨(R Z2785 u126 126),Z6948,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2971 u62 62),Z7307,(R u65 Z66 65)⟩,⟨(R Z718 u80 80),Z4809,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z5653,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2275 108),Z6418,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z255,Z3357,(R (R Z7439 u16 16) u80 80),Z255⟩,⟨(R u84 Z1036 84),Z4998,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1760 u97 97),Z5964,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6580,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z365,Z3574,Z7555,Z365⟩,⟨Z1203,Z5173,Z1203,Z1203⟩,⟨Z1945,(R (R Z6110 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z3769,Z7836,Z512⟩,⟨Z1358,(R (R Z5463 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u103 Z2065 103),Z6272,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2829 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 (R u108 Z3081 108) 124),Z7353,(R u1 Z104 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z4847 u62 62) u126 126),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1531 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),Z6456,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z286,Z3417,(R (R Z7458 u16 16) u80 80),Z286⟩,⟨Z1102,(R (R Z5052 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1819,Z5998,Z1819,Z1819⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6620,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z395,Z3616,Z7674,Z395⟩,⟨Z1231,Z5224,Z1231,Z1231⟩,⟨Z1969,Z6148,Z1969,Z1969⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6840,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z548,Z3825,Z548,Z548⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R u109 Z2121 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2854,Z7099,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u124 (R u108 Z3097 108) 124),(R (R Z7399 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4887 u62 62) u126 126),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1604 u127 127),Z5757,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z306,Z3462,(R (R Z7482 u16 16) u80 80),Z306⟩,⟨Z1142,(R (R Z5100 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u108 Z1849 108),Z6038,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2530 49),Z6696,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z460,Z3651,Z7709,Z460⟩,⟨Z1247,Z5278,Z1247,Z1247⟩,⟨(R u103 Z2015 103),Z6186,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2755 u62 62),Z6875,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,⟨(R u124 Z1446 124),Z5555,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2171,(R (R Z6340 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2874,(R (R Z7201 u16 16) u80 80),Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2895 49),(R (R Z7293 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4772,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),Z5613,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2223 108),Z6388,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z189,Z3325,(R (R Z7424 u16 16) u80 80),Z189⟩,⟨(R u84 Z1024 84),(R (R Z4964 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1735 u33 33),(R (R Z5859 u63 63) u127 127),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z343,Z3533,Z7516,Z343⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6082,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3735,Z7773,Z499⟩,⟨Z1335,Z5436,Z1335,Z1335⟩,⟨Z2048,Z6242,Z2048,Z2048⟩,⟨Z2794,Z6953,Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z2988 124),Z7311,(R u65 Z70 65)⟩,⟨Z722,Z4815,Z722,Z722⟩,⟨(R u93 Z1499 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6432,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z263,Z3372,(R (R Z7444 u16 16) u80 80),Z263⟩,⟨(R u84 Z1040 84),(R (R Z5010 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1765,(R (R Z5972 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u108 Z2466 108),Z6590,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z374 u16 16),Z3582,Z7618,(R Z374 u16 16)⟩,⟨Z1210,(R (R Z5181 u62 62) u126 126),Z1210,Z1210⟩,⟨Z1951,Z6120,Z1951,Z1951⟩,⟨Z2628,Z6809,Z2628,Z2628⟩⟩,⟨⟨Z519,Z3795,Z519,Z519⟩,⟨Z1369,(R (R Z5471 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2070,Z6284,Z2070,Z2070⟩,⟨Z2841,(R (R Z7078 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3085 124),Z7362,(R u65 Z118 65)⟩,⟨(R u84 Z921 84),Z4855,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),Z5713,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2306 45),Z6464,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z290,Z3432,(R (R Z7463 u16 16) u80 80),Z290⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z402,Z3620,Z7684,Z402⟩,⟨Z1235,(R (R Z5246 u63 63) u127 127),Z1235,Z1235⟩,⟨Z1973,Z6158,Z1973,Z1973⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6847,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z555,Z3842,Z555,Z555⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨Z2136,(R (R Z6314 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2858,Z7158,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u45 (R u29 Z3124 29) 45),(R (R Z7403 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z968 84),(R (R Z4893 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1628,(R (R Z5778 u63 63) u127 127),Z1628,Z1628⟩,⟨(R u109 Z2328 109),Z6502,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z321,Z3467,(R (R Z7488 u16 16) u80 80),Z321⟩,⟨Z1146,Z5109,Z1146,Z1146⟩,⟨(R u108 Z1853 108),Z6048,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2550 113),Z6712,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3672,Z7723,Z471⟩,⟨(R u29 Z1266 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2022 103),Z6196,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2760 u62 62),Z6907,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4736,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u84 Z1450 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2177 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2878,Z7206,Z2878,Z2878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41186 ok41186)
