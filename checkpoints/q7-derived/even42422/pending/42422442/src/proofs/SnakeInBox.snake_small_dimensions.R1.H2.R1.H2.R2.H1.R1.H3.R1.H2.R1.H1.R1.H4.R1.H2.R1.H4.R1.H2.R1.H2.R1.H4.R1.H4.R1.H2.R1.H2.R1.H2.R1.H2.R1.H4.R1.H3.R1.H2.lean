import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s12461 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 57729259986953) (lf 3522845) (lf 7822320292945868685340)) (node (lf 10134659219) (lf 14430150867) (lf 4496539664) (lf 1008905279020384308)) (node (lf 35736342749209) (lf 8389402717) (lf 112155286855744) (lf 6789041405042750504968)) (node (lf 31339772813337) (lf 7449976939) (lf 1135017065582231568) (lf 101162452189216))) (node (node (lf 9463472261) (lf 119310502125705) (lf 3359035) (lf 1008905279020367902)) (node (lf 6641530511650192507012) (lf 12617996333166656897094) (lf 900803493190197272) (lf 1135017065582231606)) (node (lf 319523) (lf 14832738461) (lf 1135019264605519939) (lf 7305739390291907379208)) (node (lf 1515700) (lf 139104127590605) (lf 810731499300388888) (lf 8560172056890246201400))) (node (node (lf 13356032135) (lf 114912724033677) (lf 3424597) (lf 1135023662652096542)) (node (lf 117657945956486) (lf 5973401625) (lf 1008892084880957468) (lf 1008922871206674496)) (node (lf 57728185999399) (lf 1990885) (lf 1008889885857349648) (lf 972854491231813644)) (node (lf 581699) (lf 139104664330421) (lf 918817891968090136) (lf 581699))) (node (node (lf 10537246859) (lf 1712209) (lf 3244397) (lf 1135030259721961512)) (node (lf 1286173) (lf 123709622395033) (lf 98966985687092) (lf 1098955282677194764)) (node (lf 93091568025198314593337380) (lf 16443547845) (lf 900818886352863248) (lf 7231952421693516349462)) (node (lf 12027736550504451858498) (lf 16980476124) (lf 85765531090972) (lf 12027736550504451858498)))) (node (node (node (lf 1335429) (lf 57730333745221) (lf 3473695) (lf 8265060165114212745244)) (node (lf 46731190542357) (lf 14430134419) (lf 138549404860432) (lf 1008905279020466228)) (node (lf 53330676293663) (lf 6241820701) (lf 117653516083264) (lf 828737101985218568)) (node (lf 4362543159) (lf 1639378441399517284) (lf 1008923970718318608) (lf 1044942872669356064))) (node (node (lf 13221601413) (lf 8560226109437932765320) (lf 3522881) (lf 138546787041310)) (node (lf 7822230220957885309060) (lf 119311441748167) (lf 963853888912908312) (lf 1135024762163740726)) (node (lf 12148056197) (lf 6376054815) (lf 1135023662652096579) (lf 7674728314962298044424)) (node (lf 499763) (lf 15839592656) (lf 1008889885857480728) (lf 9002947957855609290808))) (node (node (lf 110511187370119) (lf 8707800064226900869260) (lf 3408215) (lf 98960341893160)) (node (lf 13745439023113) (lf 6510288969) (lf 4496736286) (lf 1135030259721961536)) (node (lf 57727112224777) (lf 1990891) (lf 900805692213133328) (lf 1098955282677874700)) (node (lf 1630403) (lf 1103514964915290292) (lf 1134990677303099416) (lf 1630403))) (node (node (lf 13758603405) (lf 53331750363153) (lf 3539315) (lf 123151745204270)) (node (lf 14765236372) (lf 761939) (lf 1008905279020490804) (lf 108856349032475)) (node (lf 101167217803412) (lf 7449927751) (lf 4295409680) (lf 9002839852772854530070)) (node (lf 15503909063) (lf 8389402689) (lf 954848888546983964) (lf 15503909063)))) (node (node (node (lf 1597575) (lf 48933703852041) (lf 3440943) (lf 9298167905236374257692)) (node (lf 99516071190675) (lf 134704470319301) (lf 89620398456856) (lf 8265096207105371308084)) (node (lf 35736342732817) (lf 15101305045) (lf 138549404860480) (lf 1044909887320227848)) (node (lf 35737953542185) (lf 1941739) (lf 702645109048705048) (lf 6789149506826970382372))) (node (node (lf 10134560903) (lf 1925323) (lf 3408201) (lf 117653516058654)) (node (lf 47832447000599) (lf 972895731106496662) (lf 89620666892316) (lf 963880277192015936)) (node (lf 56628540203047) (lf 123709823844560) (lf 1135030262339436640) (lf 7969885227341442498568)) (node (lf 4362575925) (lf 8389566549) (lf 1134990677302951960) (lf 8560181070686570725444))) (node (node (lf 109960357789828) (lf 14027415751) (lf 3391835) (lf 4295409704)) (node (lf 31338296188937) (lf 119311441764553) (lf 116553870237726) (lf 9298113888429124780108)) (node (lf 1941669) (lf 1876069) (lf 3624124432) (lf 1044913185855111182)) (node (lf 97926681079912863791333380) (lf 729145) (lf 8265060162915189489688) (lf 97926681079912863791333380))) (node (node (lf 9597698182) (lf 1712333) (lf 3219847) (lf 117653516058670)) (node (lf 10551960966121102983190) (lf 104576584825608356753915930) (lf 117653516083254) (lf 891820486613844036)) (node (lf 30239992635415) (lf 15638257831) (lf 116553870213136) (lf 1062940778772611104)) (node (lf 44535120453701) (lf 3482023) (lf 7379508363183486566428) (lf 44535120453701)))) (node (node (node (lf 1335443) (lf 99135754527527676485861384) (lf 3522869) (lf 4295344158)) (node (lf 117108525703317) (lf 9003002018649834406084) (lf 89620398653464) (lf 117653516058678)) (node (lf 53328528744465) (lf 14832804045) (lf 954875276826345539) (lf 8560027915313891016712)) (node (lf 3825639449) (lf 1941733) (lf 83567178924056) (lf 8560118003799113007142))) (node (node (lf 11208351879) (lf 100344237589254090412032012) (lf 3457357) (lf 1135017065582231582)) (node (lf 118207768879239) (lf 48934106603545) (lf 85766403784732) (lf 963882476215304256)) (node (lf 31338833174565) (lf 15101264080) (lf 83566507786256) (lf 8560262102494514708488)) (node (lf 8389107765) (lf 139104664576213) (lf 8264952076524132401176) (lf 7969930297422576746566))) (node (node (lf 13624254603) (lf 114362766901390) (lf 3408225) (lf 1008918473160097832)) (node (lf 972861642219094152) (lf 119311441666201) (lf 138546787147806) (lf 8265105231896812109908)) (node (lf 61026049810471) (lf 15638241477) (lf 4295344144) (lf 828743699054985236)) (node (lf 7822338331541218279556) (lf 114852565098911132447113276) (lf 8265105198911463276568) (lf 7822338331541218279556))) (node (node (lf 18143082815497) (lf 14027432137) (lf 3383707) (lf 1135019264605519918)) (node (lf 18144022470673) (lf 14765670602) (lf 109962102112320) (lf 1098997064119549979)) (node (lf 1396146674501730326) (lf 7047028777) (lf 918844280247222288) (lf 936849882931986464)) (node (lf 57729796874311) (lf 3375389) (lf 954848888547180572) (lf 57729796874311))))) (node (node (node (node (lf 1106053) (lf 48933703852101) (lf 3359007) (lf 8265042150715703230492)) (node (lf 115458788458643) (lf 16309199059) (lf 10939269136) (lf 900818886352961588)) (node (lf 53328528793625) (lf 6510321693) (lf 116559171977280) (lf 6789068426640514777096)) (node (lf 3825655861) (lf 15906726091) (lf 1135019264605519888) (lf 1098979471933243424))) (node (node (lf 10000343173) (lf 119311039013061) (lf 3375425) (lf 4295409694)) (node (lf 7822122132367603810436) (lf 103366625961301253300994070) (lf 918817891968114712) (lf 1008918473160097846)) (node (lf 1351843) (lf 16980353181) (lf 963886874261880899) (lf 7674674271766769500168)) (node (lf 12416614552) (lf 16980484325) (lf 83566507917336) (lf 7674737348549831868472))) (node (node (lf 22541666230281) (lf 130305886822541) (lf 3473749) (lf 1008923970718318622)) (node (lf 117657878806662) (lf 6510288981) (lf 1008913529384468508) (lf 1135023662652096576)) (node (lf 57727112241161) (lf 1876131) (lf 1134990677302771728) (lf 1098955282677235724)) (node (lf 614467) (lf 1135041812513980628) (lf 954846689523925016) (lf 614467))) (node (node (lf 112710479093899) (lf 53331750395977) (lf 3162479) (lf 98960341893166)) (node (lf 85837127663781805736280084) (lf 1008925627905638552) (lf 98966985769012) (lf 101163324604448)) (node (lf 93091568025198314593337364) (lf 16443547813) (lf 954862082686615568) (lf 7674674279463350894614)) (node (lf 14430052551) (lf 139104597410012) (lf 85766202179612) (lf 14430052551)))) (node (node (node (lf 1138823) (lf 48933166948361) (lf 3522847) (lf 9298077833243826683932)) (node (lf 46732801155093) (lf 102762974726248130400632900) (lf 138546787147792) (lf 1135006070465888308)) (node (lf 18143888220177) (lf 8389369933) (lf 123156241842240) (lf 882780298318970888)) (node (lf 31339772715033) (lf 1639370194860933196) (lf 1135024762163740688) (lf 936857579513495584))) (node (node (lf 13221666949) (lf 8560262142083443769480) (lf 3547567) (lf 109955995140126)) (node (lf 1237015) (lf 14564384967) (lf 1008889885857701912) (lf 1135030259721961526)) (node (lf 15369412773) (lf 1843297) (lf 1008923970718318659) (lf 7969876220142187741192)) (node (lf 499755) (lf 13651140117478999998514) (lf 1134990677302902808) (lf 9002983986652628320312))) (node (node (lf 110511187370117) (lf 8707854109071898132620) (lf 3424599) (lf 954862082686615592)) (node (lf 18143619768329) (lf 6510288921) (lf 10939269150) (lf 9298077857433082495048)) (node (lf 57728185999369) (lf 1925283) (lf 918820090991050768) (lf 738668406630514702)) (node (lf 1663171) (lf 1990871) (lf 7822320290746845429784) (lf 1663171))) (node (node (lf 918820095354028164) (lf 1513262256791027728) (lf 3252619) (lf 109955995140142)) (node (lf 14765236364) (lf 778323) (lf 1135006073083625524) (lf 118753161642011)) (node (lf 134152768102564) (lf 7449927719) (lf 109955995058192) (lf 747687700647411744)) (node (lf 14430036103) (lf 794689) (lf 1008892084880736284) (lf 14430036103)))) (node (node (node (lf 1204363) (lf 57729796874249) (lf 3457327) (lf 3624206366)) (node (lf 117108525670547) (lf 134704738771141) (lf 83567380250648) (lf 8265105214304626065460)) (node (lf 53328528777233) (lf 15101305037) (lf 138546787147840) (lf 1098953083653980168)) (node (lf 35737953542169) (lf 139104127639757) (lf 7379400274593406222360) (lf 8560036937906308562980))) (node (node (lf 11208302727) (lf 15772246155) (lf 3457353) (lf 123151745286174)) (node (lf 30238650327059) (lf 1777753) (lf 85766403506204) (lf 1008916274136809536)) (node (lf 15436406946) (lf 123709823844560) (lf 1135030259721961539) (lf 8560181037701221892104)) (node (lf 4362575901) (lf 8389566517) (lf 810731499434704920) (lf 7969930296323065118788))) (node (node (lf 109961364447366) (lf 14027415695) (lf 3440987) (lf 123151745204264)) (node (lf 119307280507017) (lf 119311441764505) (lf 117653516083230) (lf 8265105227498765598796)) (node (lf 1941645) (lf 7315693637) (lf 4295213072) (lf 7674674275065304383502)) (node (lf 117111747322053) (lf 1024123) (lf 9298077831044803428376) (lf 117111747322053))) (node (node (lf 9346855575561) (lf 15101206729) (lf 3416479) (lf 123151745286190)) (node (lf 10551960966121102983182) (lf 1810643) (lf 123151745310774) (lf 1098986069003108379)) (node (lf 11437233557518980268054) (lf 1892551) (lf 117653516058640) (lf 91266847391776)) (node (lf 57729259987013) (lf 3547567) (lf 8264952078723155656732) (lf 57729259987013)))) (node (node (node (lf 7158066364012550996100) (lf 119310502125765) (lf 3359031) (lf 123151745138718)) (node (lf 117110136316053) (lf 8117540287063797563540) (lf 83567380447256) (lf 123151745286198)) (node (lf 53330676293657) (lf 16980353237) (lf 963882476215304259) (lf 6789149491433807593480)) (node (lf 4362543145) (lf 16980484301) (lf 900803493189894168) (lf 9002839861568947552294))) (node (node (lf 13355835527) (lf 100344827939107644646129676) (lf 3178833) (lf 954875276826345502)) (node (lf 83573018345606) (lf 6510288983) (lf 954852741669879836) (lf 1008918473160097856)) (node (lf 22542605918217) (lf 106994141370981130044981282) (lf 83567178874896) (lf 6789041407241773760524)) (node (lf 8389107741) (lf 139104664576181) (lf 83567179120664) (lf 8560226107782356140102))) (node (node (lf 13624270987) (lf 13960298638) (lf 3309923) (lf 1135019264605519912)) (node (lf 972878684850667656) (lf 123709622493385) (lf 10939269160) (lf 9298167936022699835476)) (node (lf 1360112928808026126) (lf 15638241445) (lf 109955994992656) (lf 9002839851673342902292)) (node (lf 8412634141899923931268) (lf 139104597410012) (lf 9298122867041077215256) (lf 8412634141899923931268))) (node (node (lf 44531361882121) (lf 15101206733) (lf 83567380201488) (lf 1008923970718318638)) (node (lf 35736342749213) (lf 1810525) (lf 109955995164736) (lf 630578716770140168)) (node (lf 1515577) (lf 15638257865) (lf 954873077803057168) (lf 972878680487821344)) (node (lf 44535120453641) (lf 3391773) (lf 963856087936139292) (lf 44535120453641))))) (node (node (node (node (lf 1138821) (lf 57729796874309) (lf 3408159) (lf 9298059818845317169180)) (node (lf 1220629) (lf 14295916691) (lf 4496818192) (lf 918833285130879028)) (node (lf 35736342749201) (lf 6241820749) (lf 116553870237760) (lf 6789077433839769534472)) (node (lf 35737953558569) (lf 15839617226) (lf 1008922871206674448) (lf 891820483057057824))) (node (node (lf 13221568645) (lf 128107668906181) (lf 3408193) (lf 112155286749214)) (node (lf 7822230220957885309074) (lf 12617996333166656897046) (lf 954852741401444376) (lf 1135019264605519926)) (node (lf 1368227) (lf 6510338135) (lf 1008922871206674499) (lf 8560117987306438590472)) (node (lf 1515672) (lf 201218077835366) (lf 83567179005976) (lf 9002902921859335503928))) (node (node (lf 40133852274697) (lf 8707854109071898132676) (lf 3539285) (lf 1135030259721961502)) (node (lf 1253401) (lf 5973385289) (lf 1134996726765027356) (lf 1008923970718318656)) (node (lf 31338833158153) (lf 1990887) (lf 85763920461840) (lf 9002758782482003574796)) (node (lf 680003) (lf 1135041812513980596) (lf 963853888912883736) (lf 680003))) (node (node (lf 10537246853) (lf 44535388905489) (lf 3211631) (lf 1008905279020367918)) (node (lf 85837127663781805736280076) (lf 977398781112287384) (lf 98960543318068) (lf 107756703186971)) (node (lf 134702591025317) (lf 15369543845) (lf 1008905279020367888) (lf 8707691947592964833302)) (node (lf 15503794375) (lf 1024097) (lf 1008892084880654364) (lf 15503794375)))) (node (node (node (lf 1204359) (lf 57729259970569) (lf 3178789) (lf 8265105201110486532124)) (node (lf 46732801187861) (lf 102762089264516544363790356) (lf 734172511369134104) (lf 7822320306140008218676)) (node (lf 35736342732825) (lf 6241755165) (lf 123151745310784) (lf 891787497707929608)) (node (lf 3825655849) (lf 16980484331) (lf 1135030259721961488) (lf 1044949469739221024))) (node (node (lf 13221798021) (lf 8560262142083443753096) (lf 3227973) (lf 112155286831134)) (node (lf 30238650343447) (lf 14430134471) (lf 1134996726496591896) (lf 918844280247222336)) (node (lf 30239724216359) (lf 6510223393) (lf 1135024764781297750) (lf 8560172030501967134728)) (node (lf 417835) (lf 2007283) (lf 83567179055128) (lf 1098979471933685816))) (node (node (lf 83572078723204) (lf 8707854107422429315212) (lf 3539287) (lf 1008905279020367912)) (node (lf 48929945346057) (lf 5973286937) (lf 4496818206) (lf 8265096218100487585864)) (node (lf 3154468875) (lf 1990819) (lf 1008892084880637968) (lf 747675606019473422)) (node (lf 1728707) (lf 1892567) (lf 8265042148516679974936) (lf 1728707))) (node (node (lf 1171471) (lf 14027432137) (lf 3449251) (lf 112155286831150)) (node (lf 120956816359564) (lf 1007711) (lf 10939269174) (lf 134148203479067)) (node (lf 134152566636692) (lf 1908967) (lf 123151745204240) (lf 828752495148040224)) (node (lf 8486466154191170060422) (lf 3293443) (lf 85766202310684) (lf 8486466154191170060422)))) (node (node (node (lf 1335435) (lf 57730333745161) (lf 3375413) (lf 4295295006)) (node (lf 86321931657349) (lf 119311307415701) (lf 810737553325326360) (lf 9298167918430513791028)) (node (lf 53330676293661) (lf 16980386013) (lf 1008916274136809539) (lf 6125057697579801018376)) (node (lf 4362543157) (lf 16980484325) (lf 8264843990133075312664) (lf 8560118002699601379364))) (node (node (lf 13355786375) (lf 1679437) (lf 3375437) (lf 138546787123230)) (node (lf 47832447049751) (lf 48934106603593) (lf 810737553593761820) (lf 1135017065582231616)) (node (lf 126455045701766) (lf 15101296856) (lf 702645106632753168) (lf 7969930263337716285448)) (node (lf 8389140541) (lf 7852433461) (lf 810731500105793560) (lf 8560226106682844512324))) (node (node (lf 109961364447364) (lf 13624729743) (lf 3318163) (lf 112155286831144)) (node (lf 119309428007061) (lf 123709622509769) (lf 123151745310750) (lf 9298122895628379537484)) (node (lf 15839035532) (lf 7315693605) (lf 109955994861584) (lf 6789077440436839301140)) (node (lf 125908377215173) (lf 1007731) (lf 7896161310237346398232) (lf 125908377215173))) (node (node (lf 44531361898509) (lf 1712329) (lf 3441021) (lf 138546787123246)) (node (lf 10551960965571011592206) (lf 1810635) (lf 138549404860470) (lf 1098987168514752539)) (node (lf 1396146674501828646) (lf 1892519) (lf 123151745286160) (lf 882806686598234144)) (node (lf 40136939708425) (lf 3408145) (lf 1008892084880850972) (lf 40136939708425)))) (node (node (node (lf 4630585349) (lf 128106595147973) (lf 3424567) (lf 138546786975774)) (node (lf 117108525670533) (lf 9003002018649834406036) (lf 89620398735384) (lf 138546787123254)) (node (lf 53330676293649) (lf 14832803997) (lf 1008918473160097859) (lf 8560036922513145774088)) (node (lf 4362543129) (lf 2072813) (lf 1008889885857398808) (lf 7305793459875714990136))) (node (node (lf 11208417415) (lf 114912724082885) (lf 3375445) (lf 1135019264605519902)) (node (lf 963853893275631750) (lf 53332287348761) (lf 963856087936163868) (lf 1135019264605519936)) (node (lf 57727112241189) (lf 1892581) (lf 900803493189845008) (lf 747674506507845644)) (node (lf 1441187618913452064) (lf 139104664461525) (lf 1008889885857595416) (lf 8560262136579375169606))) (node (node (lf 1155085) (lf 13960265870) (lf 3178861) (lf 1135023662652096552)) (node (lf 237595) (lf 123709622493337) (lf 4496818222) (lf 9298167937122211463254)) (node (lf 3691421747) (lf 16443613413) (lf 123151745138704) (lf 828744798566613014)) (node (lf 8412670170696942895236) (lf 16980541676) (lf 9298167903037351002136) (lf 8412670170696942895236))) (node (node (lf 10035172900632860393480) (lf 15101206729) (lf 89620666875920) (lf 1135030259721961518)) (node (lf 53328528793629) (lf 6510321749) (lf 109964249595968) (lf 6789032397843495747592)) (node (lf 35737953558581) (lf 15638241481) (lf 963880277192015888) (lf 1044936275599491104)) (node (lf 57730333745223) (lf 3440925) (lf 1008892084880932892) (lf 57730333745223))))) (node (node (node (node (lf 1204357) (lf 44535120437257) (lf 3440927) (lf 7896125283639350624284)) (node (lf 29139004497941) (lf 16309215443) (lf 123151745310736) (lf 954862082686713908)) (node (lf 53328528793617) (lf 8389369941) (lf 117658683621440) (lf 747672307484590088)) (node (lf 35737953558553) (lf 1941613) (lf 1135023662652096528) (lf 936856480001851424))) (node (node (lf 10000375941) (lf 128107668906121) (lf 3440961) (lf 123151745204254)) (node (lf 7822230218758660702340) (lf 12617969311018801217558) (lf 954846689523949592) (lf 1008923970718318646)) (node (lf 10773348927598900822020) (lf 6510338079) (lf 1135023665269669972) (lf 7305793433487435923464)) (node (lf 12416614552) (lf 1941737) (lf 963853888912687128) (lf 8560226100085774745656))) (node (node (lf 40134926016521) (lf 8117504253868195217548) (lf 3359063) (lf 123151745138728)) (node (lf 18143619768341) (lf 5973385241) (lf 1134992876326379548) (lf 1135024762163740736)) (node (lf 57728185999397) (lf 1892515) (lf 85766202163216) (lf 7674674273965792755724)) (node (lf 1614019) (lf 1135041812513849524) (lf 1008889885857677336) (lf 1614019))) (node (node (lf 112710479093893) (lf 53331750395921) (lf 3482023) (lf 4295409710)) (node (lf 10537304204) (lf 1008925627771322520) (lf 954862087988478004) (lf 107760394469408)) (node (lf 134702591025301) (lf 1892455) (lf 1135006070465789968) (lf 828744802190688278)) (node (lf 118210990497927) (lf 1024065) (lf 810733698323644444) (lf 118210990497927)))) (node (node (node (lf 1335431) (lf 57730333810761) (lf 3359023) (lf 9298122869240100470812)) (node (lf 86321931657363) (lf 102762974726248130400632852) (lf 702645109250031640) (lf 8265060178308352278580)) (node (lf 53328528777241) (lf 8389369885) (lf 123158389325888) (lf 936823494652723208)) (node (lf 3825655833) (lf 15906726093) (lf 702645106767003672) (lf 1098997064119549984))) (node (node (lf 9597689991) (lf 1679563) (lf 3162439) (lf 116553870213150)) (node (lf 47830836387863) (lf 14430036119) (lf 1134990677303123992) (lf 954873077803057216)) (node (lf 30239724199943) (lf 106389051217826615441096736) (lf 1135024762163740739) (lf 7674737322161552801800)) (node (lf 11585104750432842235930) (lf 2007157) (lf 1008889885857529880) (lf 7674737355146901635140))) (node (node (lf 900803497552822404) (lf 8707854109071898083468) (lf 3359067) (lf 1135006070465789992)) (node (lf 18143619751945) (lf 123709622509781) (lf 112155286855710) (lf 8265096220299510841420)) (node (lf 7181033515) (lf 8929278100447367282850) (lf 3087253520) (lf 828740400520101902)) (node (lf 46734412161093) (lf 16242229462) (lf 9298059816646293913624) (lf 46734412161093))) (node (node (lf 25840603766799) (lf 15101206733) (lf 3187075) (lf 116553870213166)) (node (lf 10551681742394114621454) (lf 680011) (lf 4496818230) (lf 891820483057057819)) (node (lf 31339772796967) (lf 15638257863) (lf 109955995140112) (lf 828753594659684384)) (node (lf 1646665) (lf 3449251) (lf 1008892084880785436) (lf 1646665)))) (node (node (node (lf 1597579) (lf 99135164195684672269221896) (lf 3424565) (lf 123151745089566)) (node (lf 99516339658901) (lf 134704470204565) (lf 810731500307120152) (lf 109955995140150)) (node (lf 35736342700049) (lf 15101304989) (lf 1135017065582231619) (lf 6789140484234552836104)) (node (lf 31339638497305) (lf 15906676941) (lf 83565568311320) (lf 7674674288259443916838))) (node (node (lf 10134610055) (lf 59928820162629) (lf 3391821) (lf 1008916274136809502)) (node (lf 118207768879251) (lf 5973401685) (lf 89620667170844) (lf 954875276826345536)) (node (lf 126455045701766) (lf 15101296848) (lf 83564897173520) (lf 8560226073697495678984)) (node (lf 4094074909) (lf 68727329169461) (lf 7379508360984463310872) (lf 8560262135479863541828))) (node (node (lf 9597722763) (lf 13960298694) (lf 3375457) (lf 123151745286184)) (node (lf 828746454143238280) (lf 123709622509721) (lf 138549404860446) (lf 9298167931624653324364)) (node (lf 25841409253391) (lf 16443580645) (lf 123151745007632) (lf 747678904554356756)) (node (lf 8412670172896167502018) (lf 2072701) (lf 8265096191712208519192) (lf 8412670172896167502018))) (node (node (lf 44531361898505) (lf 1843409) (lf 3539325) (lf 1135017065582231598)) (node (lf 18144022470681) (lf 1728715) (lf 138546787147830) (lf 1098992666072973339)) (node (lf 1396146674501828630) (lf 15503777959) (lf 138546787123216) (lf 891813885987192864)) (node (lf 48933703852103) (lf 3457297) (lf 900805692213428252) (lf 48933703852103)))) (node (node (node (lf 2483200005) (lf 110514274869385) (lf 3522871) (lf 98960341893150)) (node (lf 117110136348821) (lf 1761367) (lf 83567380529176) (lf 1008916274136809526)) (node (lf 303139) (lf 16980353229) (lf 1135019267223158860) (lf 7231952413996934955016)) (node (lf 3825541145) (lf 1941709) (lf 1134990677302820888) (lf 7674728341350577111096))) (node (node (lf 13355901063) (lf 130306155323589) (lf 3391829) (lf 1008922871206674462)) (node (lf 117657945956498) (lf 48934106505241) (lf 1008895937198424092) (lf 963886874261880896)) (node (lf 31338833174537) (lf 1925349) (lf 963853888912556048) (lf 828739301008474124)) (node (lf 565315) (lf 139104664461493) (lf 1134990677303017496) (lf 8560262142076933308496))) (node (node (lf 42333143965709) (lf 13557612686) (lf 3195245) (lf 1008923970718318632)) (node (lf 253979) (lf 119311307448473) (lf 116553870237742) (lf 1098953083653939208)) (node (lf 1482805) (lf 15906676933) (lf 98960341893136) (lf 972859988789952534)) (node (lf 8412670172895966150788) (lf 16980541660) (lf 85764994220060) (lf 8412670172895966150788))) (node (node (lf 10035389081661512728588) (lf 5839167571) (lf 10938990608) (lf 98960341909556)) (node (lf 18144022437905) (lf 6510321741) (lf 112161125400640) (lf 639585916024897544)) (node (lf 31339772813353) (lf 128108541542600) (lf 1008916274136809488) (lf 1062950674377408544)) (node (lf 48933166964745) (lf 3473693) (lf 1134992876326354972) (lf 48933166964745))))))
set_option maxRecDepth 524288 in
private def p12461 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17dc35a805f0376039420084771002049a341c68305220cdc3594683852209dc3594365852209ec359403b8076096a148c56f0522098413388150d5a08bc1cf81550492092c016831906c90a4619586b30d060bfc17e830106061ab435786b5052217da341c3770ade1acc31583270cd601bc079840507f61f0c22b881b065e0b0c35786830bee204c0754683903a03940db81bb0d061f9c35a481d80ba017c356839f04e21fb240dc2fb065e0b0c357831b063a0c6435a85f70d5a06ec40cc05f01c9204e1bb862b0cd615bc03786b3064e03cc20483f7102a204a40bc2c30d5d20562b7826104ce1ab43f4822f0077015c01d82569027017403f856e82df06b40de816f02b50d961b281dc852f00ac14b453f863208bc3ec45358ac614fc29a429386c20a4a3ffc55701ee1532149c2230526075a3f3c31b0fcd0e5e08e87fe871f0e3c1cb834e90230d7c1ae8298884f10742134469860611a2407c7d1004e03a2406c115023614d21cac395071a0d3a405c3bb077e0d3a1a2c345067a0f22148c323073609c411783e30522091212ac36104aa0774404c06701d9201e169857c8fd309c43f448058a8e03f42a947ff8226041c2f147fb8f6a1cdc0fa87ba8e4307c4103872081d30c8c07447db86460f7a31cc32307c118de19187cc8aff00ec0f6457d81320a6a2bcc315066d15ae1378332807300e409b4473812e039a222c12d02b50dfe18880c084f709ec1bf442b862210aa0b0c15d0306058219dc39b063d0006000833a86ef0ddc22284730a930f9c31c4473888a0ddc2cd8637023a15521c8c39907220d3a236c27706711116315837786ee1ffc23c87fa86ef03ec1bb87db08d90dde08280fb00d215fc18b84730af203a42358805010a15ec182856b02ba15240d882b305ae15f413f83b5032a0a3c0b18377088915fe08281090afd1f6e1f387da900b0c5c07480970ac115262a48803862e0cd2400c311062a1abc1d886b48fff1acc083856e8ffb0f9435a47fb8bee03e42b747f9883a101a3fbc36103b50106020825c8feb0f9c2c047f388021112236c46d0bee042430147f18fa20c8c0a983e08fdf04b40ba47db8b3618123e4c2d70669166e18a853d873a0f8223cc317018111ce2398105020214f2239c59b022e1552236c0fd01f61aca234c08701c5119e04f80e888b710bc1454455816205da21cc15d035d0ffe1ff823888570b3c19a437186e204921ffc43907fd0d261fb84088437086c0ee433f88920a82154c365005a077a14ac349067e0f22128c25105520be2099c29502650956015842a816f095417c4083816e020a127c097064203a2124c24905ea093a14bc29703bd114e14d82f7048d11461af87ec88570a5c3e443d98fde0cca010c0210099038e06e80e281df037c07740f381be03ca093c3d307b1047e08f812681cb037407240f581be03d2078c0df01e1107e215841e881710ac205440188561002000c455000110e623384388867119c21943f788ce0fda20bc46d082d0fb623983ec886f11cc21b444f88f2113a20dc47908350eae23483aa8677116c19d42f188a60bc2227c44f05e10fb622882f080030fb400041c7859e04d2099c1c70fb50496092813283b3071c0ec41df838e077a0f6c1c903d9076e0e381da83af071c0eb403f86e600fa3f7c2f504b5096617a82588fdb08bc1254033806604da21fc473087d11c63e781bc85230a4417c4041824a01021bac12506ea04ca01fc1c9007e0abc0f6445f88e2117a210c22f05f106be23c8421035d07760e381dc8fd7008402847e9845e096a3f0c2ad05f10dfe189833686df0dbc10e835986b20dfa10fc3fb080907860e4821f03c11f260e387c88fbf001c00180ba826b0c441994041808204d214ec099063a0a72060c277066d02fe060800d017d1f760cf819b0b691d561d983b50d85016e12e825700b601c2248c755093a0414248475581fe045c265405780ae01c209bc12506ea04da2c8c2f504ad1076236841c8b1f161c2c7811d020e16622c7c5870b3a04142e3458781fe046408b86328acf1f843ef45638ac6045c08281110b1d158e2b1859101f216622b1c0ff0216178a237c05700d5034e06987dc888311042b383b10ac511061d983b50b0d10be236844083c300940ee41d1837e0742068c1c103c1033e237842e8197033c06580d10ea914fe29b80fb0a7514e629f8539016a14da3f3c3c107bd1f9606f80ad01e10ef61de83b9069d1f8e15283ef87de101a3f0c1190226041c2c747df8fbe165408885c68fbf042c08b85fc863f0c7c1f040a984620e12052c3df07c20eb41ae834e80ab029400380a880a7015400180528fbb00c402947db805607623ecc28105f11f5e18c82f888c711bc23147c1862608bc137824688071f042014081810202ea3e0c47908ad024e04e8093003511ae18e87c088c30c6414d444b873e112a20cc46b08c10fce1d683c286ef0fcc20c413586ee04d2223c479088d112e13c824887df0fbc22547d5863e0932034c32100d11f4e20b846d07f91f4619180ea87e30fc41fb807e8f9f10941fdc47307f507360e581cd05f10f1e1d683c68f9b025c07447cb82ba05da3e4c36103b910a61f984288827119c209440f88f2103a3e3c28105391f1621187c388f2100a034c06901d50fd603f83fb08e60fd23e0c09901d1) (ReplayFast.packedGroup 6 0x1c5c0a18790827304fc38a8139028a051a38ac79902761c9209fc7950f2604fc38c43d586560f542b38547021e14ea383c02b02d90ab615d82c30d7d02de15680b68e030e5c40281150212151237fc30105fe1af236cc7c30fc91b4616182c90af5104609184108d2304b43cb4411869a0d0c20846158c2a063431145d58592205a29bc30105fe0bf4368411b8656163c29b81030236154a29bc537021214ea2e6c2f704bd118616185d485430c94150421f8986087c341415781be055a07ac329016a03d20d7c31b077a0f7a0b9c3b508c1055e3e1841b035e03bc0ab81728497041431040138026092a234c32301490ae615c85cd0d290ae61d98690849b0c742344037801a00da009c2b904990036009800d00e104de2f981110d11035e30881110d9100f60ae846e806704dc019803d01ad025619080951011179636c8111020a179236cc5fd01f218ca04ec31d00ca02720bfc17f10391a461d886908d9b057423046b58372049a357c0870eb1194e1b083c888c306dc23084c28b9b0ed436d456f8b9a15bc34445cd832a060c34d45bd80be1cfa2cec013000e01aa230c08d08c115be0c486808a1f06540de44c3836e0c2404680e2897f008c050446f816a0ca40bb87f901e111863e9816288bb001c006804c86930054004806a80e71d1c39180730ea5079613a837b03ca08a2177c2ef059a0b1c36642ef8bae0b142e642b9816202b432142a583a61182098c2c70db104be21b843f04720bbc14540bb86520ae422e407d869201f2000c131025e000201bc037017509fe13f82b7016a0a921b8c35d06ae0ea20a3c71b0e2a051c38e42a980f61c02094c27f023f0ca42b74041808204a4154839d023d0aa607481670fb5059618482a8823f04a40d2804107ba010419d811f025205940aa86570ce61a6c096863300de0dc402bc057000611ba1f8c30903660aa604480e2825301041f882a90b3a0e7431c837502521abc0d985ea8553195c2e38673055218ca1f8c11f0c66047c339806f0ce6195c0e6869a8747167432b819f0b8d0d9e1df83a307b90736096818d103d01460dd845080830dd40e686730d36195c096815f07e20d9c319806f00821c1c028874c88c7079412e40a9872202a41a7445d84fe15ba1b3c04706cd07ce0f9872e88330bd412f4411878605aa206c1e304ad0e2e1c08419071504a609486690c4e16f4154c06f0086067c3a78709005f00bc206804c82530634154876f025a16bc02180ad0e1204a43ae4051805e0144206c00500e10aa6154861a86cf010435942a9825a0d9a094c031009a04a415443f1839a1b221b3c18d0edd07361f3811f034a073218fc3e70cf907362ee86ab030e19840e680430ede00cc38442a9804605a20e6c50f0d55056e3a882b0823f047c04b83e701d21aac0c4867d0c8a01bc33e850f0cc2062c21181bd035606a40ad8411083a05d2052c1cd0149047e1f382a902f6057c18f839d07c20f7417d816502ce117426184bf0bd617d42f783f1025a0dc401c87710ed61d5c0548355003e1dcc405811f07020d9c231840c86e31bfc1b8874c88bb06cc0de842507f6039402e8154863f1aac308867d0cc206cc32281bd00de062c21142a987ce0aa435585f5067606cc40c83fb084a194c0de42a983120f9c35a87e7073a1dfc18f82a90f020dd41c0876f07120dac22e42a986aa0d4c3b682a90ee91ad633e86450a1e01bc40f457f83661142287c661025a19f222ec46308b9103e1cf827106321fb20b8c0df0f86103c0b881ae87e3179403785ee84b715fc12d429d87e210220d6c0b5065206f43e280f08317106c207812d030a06b20bcc2d305020a72020c3e70a1e05e434d86730b8e195c0c5812d04ea01043b7439980de1ad20bcc3e70a1e2004319869b0cae0634339806f07320e9c0bc439984ea0e62020c0390081207e3a780390edd2076096876e87330ea40a8839902d605a41d6809b0785206e13c839f0751194e0cd8652835b1fbc0d6815a903317d422886a2902b0e6409581548ca70624329459d833606742d4424d8bb202d42ce424b8b7a1a9c057862684470934111824a8a1f143c400481387421b020b8c15b02e203ba3a8c2f704ad1cf61b983ce8a1f0f9c287839f0d76054c33986570d360dd409681a50e7a11cc02f85fc8a1f0f9c0bd86730cae18cc037817984ea142c28780a907520df41bd869b069e04b41e586c5065202d407987f902f11bfe3a58751029204f437f80330e990d061a0833d079d118e23183a48d5f191c2d486530c2e1abc406c7c50379201e01481de848b074c12247ed80ba1fb2400c6950fc70f9c344457d85be15f235ac32901e51abe03780ad01dd1a0e05a832901e119ae13a83a884ab0d8412a4247845e091a234c281100d119e087846887ab047440643ab87aa0eaa1adc1bb06b50e8618e8466852f0d8414b439387c60e841c982f9050e0d3a19ac2dd0669027604e80ec84ab075c190825488a30c3440c424788a2091a2b5c3130ad515be3f180f089fb09dc1ec4365865202bc078435b861e0392148c2910d6603041b282910d6619ac315856f00de13f427c837705ea0bec18b8313062a17dc35686b500be06ec07283f90f8603cc19486b107960f34054834f04ee0ea401d835b02a90d9614886b30ade0ddc1c383650d5a1a0c17d8317062a)) (q (ReplayFast.packedGroup 6 0x134c2498117033a132405882a7089a10a420f81bd0352059a13cc00f0999074e0df81c302420c341ff400f8e8e0b5416d82e1001e12a425381d30252126a11fc307047d003e16d82d50566003c21f82790652076c226840b0e0e0d9407f848484f30acc0df81c50a4609e429783b1060e0a2a13cc279060a0c2428d839b0979003e16a800f065209cc2bc852f07ce1422007c449080a0acc0ed8509001e13c213cc2b3037e07141468085011203a425e423f837e07140e183d3076207ce22d82f083b707140e080af0545074e23d8105093d0296020858c802b070c0e283ec8013074c16f8319013215f400a8453050a0a0c052806300120dec11641478312063c0c185b4811b08fc0a3408b87ae057c1d983c70f050126024808b0b2602342e5408b810e022c30040498be216dc044868c80430d741c180208013002402441c78012076a054c009015106be00481ae8247002423440eb80120e4206ac0090725032e0048394814b00241c740a380120d3a049c009012501ae0048298809f002405240218012032a00dc009003500560f982f70549004613e84ba801f04043f240098012028c2f440098012142c05184a48013028c0048511065611e4008400987ce035413c80a30686003c1a6849d00120c5c248837f0a0603ac1e183b100421c4c02184da801300241d8837f0a05002625b80d5093a09e425880a306860d34004804f0ad613fc14e805f07861d0416082cd0a0e13e413e81c68013002400a827b00d5013e25b849d0962048c027805f09fe0e7c0aa404f893a0d0c004800f069a1d0c1e182db009e13e402286fa81ab028c1a1834d02460d1c23682dd078603521a3c3e7068e0b5c270434784f20d0c1a680a3078a138c1d9880308fa15ac14ec4b7069213fc02f874284f3120c05183e709110916141871683e70c64122417b840a07ca0b7c31104f105b608683f0824306cc38c4001824200020b4c1a902dd059e0c7845481c70e5c2f240c9870e18e2051c0c90fa20e7405140c98e4e048c1ce8154814718e4393409b836e114200cc33300de0a72008c53109ae026c008849903460322008c34309ae00441a682cf0786026c00c80090146048c0b640c98686002400c834d078a028438a8495091900461f380110136135c0b484ad033a03242158410819312b41a1800900320d341e280a109d61c5404384950eb5004604d81a309ae15ac04d80090032048c0718011014605b2008c34b068e0d0c1a683110192004425a40e38ad60d2c1a38343069a0f0c0b38311050212d414d801184fa004204dc4d7013605a423f817b05ae15ac1f384c48137026c23f84d702d20d0c1a683c505ae06cc1f384eb032a06f421283fb0986149c38a808501c60c342b5851e88ff11fc0b444e1868e0d341e744d787ce135a246c48d0eb511fe07d811108fd135e0b484d702221222262c1b308e2131226bc52d02d2135c13d84c507f21f0c34184f4898b147c2bf84888137048c04d416987ce131204dc1690136104225dc2d5067104a605a8128896b0b3c19844a587d60f9c298448d896a123425244b5896a12ec27344cb864603b224cc70309c213b40c9849886670c9c083824284f30b6c199424584f2091224ac65307661922246c495011a123225dc087097512c608b810b096d11f623e84cb022212c225ac089011612d2393c33b069111f639380fb020a11f2393c4b701f2120a381c703030205f424e4703892a061c27146cd833a06f2329c4eb076a149a324c3b109cd17a61f583e50a2100f60be803c870b0e341f082f507090f8e0be86cc877b002c001806a851f02d40c187ca82530adc09440ab815603ba0edc3cd0796032a05dc309011a0a3a025c0af0175012602580490035051607c805082830c9c0a0832e805300a40a281df06c20f8a008c01103b502a600880a8835f00440d7439180220e421c9c01107250e560088394871f00441c7434f8022202a049c01101250a6600883bc819700441a7401b8022006a064c281059e0a62063c0c70eba1c240648758818f032c38180c70e0916862f485a5032a16822f4c199033a19222f3c5e90bcd08060a2865307c5072e3f382e282cb043c0b241c983f2084c3934071901a1c1a00bc2010e5100460e480110396005c038825e87370e6c31c440388060cba3a9c39d07b90a3e26187f3051d1d460ae818308dd03560b680d502d5044e089832e8e8f09cc19c41f3841a07ca1ffc05f07fd1cae1fe842f051917a604580870bd1179e32585e70112168238ec11b0b1e15042ba81010aad0f562b383d50ffe150238dc7010bca155c2ba80fb0a99055e0d8815d037a055c21147198222114238bc22f0fad1c5618882cf0f8d0cce139833281c706dc071427f865209fa2bec31d0af91c1e080836488cf06dc233439386460e4a048c72b040a1ce2041c0910105090e03780f2828b090c0a2402d805a07620f6c33d03d91ade19183e28d5b08343d940e58366039230ac2ff05fa1ada041c289010500b6016870683b7076c004834e8c270b24358446186020c0c17f860a800b001400180708297099c35641498f721efc1008734828f0d7c0eb414586be201a0a1c61503360624309413f859604fa0a0c40301e104fe15d8460827b168c0c485a4827304e40a0813f027a05240a341418272052c0a08146827f) (ReplayFast.packedGroup 6 0x166c2c540158b120fac2b9400f8ea60e741b383bb01520dec1d4400b86360f82004c00b07d6002c1f28513099a13bc26e800901920aec18d850907be0f843ec83b9079a0082004c009001603f4193833b0a02074c284800f04c2098c27d81e3079a0e142c8804e801f002400580fd064e0c0c19784570f860ccc242400b801e143400a800f00521494005852b0012071415b8487008202ec2744029801e0224299831b07be003c04485330a1a0f04274800f001614ac00484d509e603ec01e400b801e002c292850d002a003c04485330a1a13cc1e583cd0012032c1c283dd038e0ebc1df83e309d10056004800f01f61352005c3cb079a003c04485330636032c1ed838500d5002600780150a1a00540078063001e0054004800b0a4a0b1c25584c101d2023c40787d1056e14ac191850d005200ac1628515037e07041e582010f0a079c3f08059003500ae00a800f0a1a00ac243406387ce14ca005c00f002a1304004800b0a560b04031400b801e0054260846b002a003c260850d00160f9c07485328017003c00a84ab09aa143408084f3031e02b400482cd0a2a130418e828105f206fc0e0809f0346002c04981e70eed002e005823301021d840ea81c680c711ac2554029801e0054243802b0081005600a800907ca02340788099005208bc0768079013200a40318323045e0be406480df02120c9c3e8805d0da20f3406a825704aa0984036801905fa137a031c323045e0be4144828703c607a40f580d504aa018c26587d5012e0d741e4406380c6019c00d40298132037c19180c902120c9c04a802901fe0bdc3f0806d837e07140e081c30dde1bc41f6840501e601b42e640ff81320c8c17c8231079a013a078c2c30a5103b6136840c811b00241f2846b059612bc15d808d095101e6165807881bf0b0c26840c98586141204cc2bb0586148a03cc2c3094d002600a800f00f200243f8853280130fac03c8513001209e400a408d8c721f6c1c683cd00d5002600483eb0a1101e61f280888057003c08e8126802b005425c4009801212e40048015801e0fac26040098056003c0048015011a121c03c846b019101e6007850d001e147403c80e9013200a407680df09a903b60078103001e06fc0e281c3089e049c3734079864606fc0e18435087a03c4076807881e3003c0df81c5010a02641468524811b00ac004801501e203a40468325002a06fc0e28085013203240148519051a10f40df81c50386133c06f81070dce113a078c02b0012023400a81bf038a07040e1826705fe1f4402e8239086a111c150408d87d6121200ac0ff02d203c41f4808d064a0f4c00a4169811203fa093c10509a903b602e80ec81ff003c0df81c5091614842998267064a0bfc0938085013214a4146843f01fd049e073800f0a660bfc1928267037e070c02e8239086e03fe22c832f023a144a078c00f06020c2c28e40c9801e025429283050a39025617e82ff0a3101e6064823a801300ac1cd8169064a01e407f809500120fa4242400981be070c0e2830107a60fb422c810707d20cbc1308269001213ea04ac0ff02d20c940f0407982ee12040bb84d102d205dc26c83250642093c04a83e903da13941808325053e06fc0e281c1037203c41db832d051610bc23a8127070e0f1c37b86f90dea1bcc120823d0446076c37080790dbd07b60df81c109ca03c41db86e50dd61ba43768361043505de0b4832502ee0786245810709ee074e0e281c103a505de06f8325049e0fa428280f109c905a600780890a65040e19484d481e30f4c0df81c503860c1c1db81f2805700ac247800f095603c417f84a306020e6c25740f1801e12ac07883e5095d03c600784ab03820714150844d083e112421f81bf0fb6124c1d7828b094e1f9c24b828f093500ae07880af020600aa078c02b01e2040a0b3c16902ed040e1f584cc81e307040e2832505461134205810301e100ae00784d502ce1432014c3230052132c015829703be0d7c35b41db806a07b40f040ff89b2003c26a83e90999022600783e70a19003e044800f0b36144a007c089001e023606f84cc801f022426680ff011a0224284800f09f60ad4194823e81ff022407f8479097103fe0448505062203fc19a849e81ff0224266808d01121424194800f09f60afc0ed844d081603fa00ac1c50382005207fc0f706c9023623682cf0112003c27d808d090a09941238500811b022423682d7093e0b3c28282b3011a085c289408d84f611b4167800f062a03fc19b808d05260f6a10bc089001e13ec0df81c5060e0ec414584430866085c24240ff8112133423682d7093e06fc0e08315066e121407f82510f09022613d80890b360f9c2904247845e09bc18987e9007600143e0824703b9074e05a868307de0a8a044c46d0b3611e404483e7098d02260e982dd01120f9c29484d90a5e03ec09484f683a711e400782830942123c0e9847a8507022423c82b3050612f40b384b28507003c1f3851703a6122a00ac015067d074e13281d2842f06fc0e08045042d022616782d7056611e41f3859b011109f61b883f284f31f6c31c835d071a071a139c1d903ae000c0f641678652076c1f787068113131c2948089095d003e139800f067102ee1da80ba811306fc0e2830901121cac0b6400f801e120417082d5056609e400781c50382))) (q (q (ReplayFast.packedGroup 6 0x12e1f5804b015216641f285c90fce170c09485ba809702a41f5804b01960a7c09d404b822a0d9420283fb01960cec09f804b0d8617e40dd80f0827f01a40654115822a032a09dc09f048a1cf208ac33b00ff0fac03f40fd827e0f9409d8147022a042407e86750c6e17b208ac6190c3a04540a141478296051c06a87e707d619c433781290ccd052e05c80d4828f0fac30c41438c6e177a09fc3eb0cc504ee09d833b01ab0fac06a413b87d616b4075866c81e3059407841318576184a061c2bb0029024608081bc80e30404038400781760242001c0070006030a05dc131017603fa098c203041e084439641278e6e05240fe872e8123024439a410f818a043a089c31b0a79043e160803881eb06a4237409384fe0fbc07a400b8016024a076c1b3021d002e16982810015026e076809b08f214d2076c11301360e7431c83d48137026c07681268257062c2118124824f17042cd83e70ba503b607685990b7614ec2d6806f0b4a06940e640ed8136166c095812707ce150c2d5806f033604c4121827701da0ce2098c4090f86104c21181bd035611142df40ed8a860ca400a80ed05aa09942e7412b87ce167a093c3e70b6104960c281bc821f130c0c884708137171c08785d10a8201042dc85c7036206540de842507f6026c3f88594822717741f385c6821f0f9c2ee40ff8f6a1efc105873681db17242df81890b6216ac1ba81a50d21032e06587f1021d032e07580cb01d903e61f5868481db03ac010832b017e043c07f82bd01f203b2087c0eb00a1040e1f5862c81ff0fac35c405187d6014207cc0b1015e1892079c1b1037903ae1f580ea81e30f9436140eb80420cac00a811b057a03ac05f80df01db1d7c0e580e881d7008400a82bd05fe01fc02b80d504ce01b2074c09503461d7206fc0b1015e188a06dc3e50bfd036605880af0aa1032e08781190a95002e18d8811001503262d081970fb902de16582c90586172a036c10700d9003e13a800e8153006400a40a782fa055a04ec0c50bcd0236181811280430fac0104049836a06cc305402180920144024802104ce015a010c3eb00921bfc08d808d00fe008404cc3e50d39008616580208093046c024408d80ce012619583cb079a0e140d780cb0126048c1ee8371077e0d841ab8275012a068c02a82e70eea1df43ac80990412012203cc3e107ba0c6c1a24025804a008c14d4035806200d4158406d864e100c199406b801a0014053401980f2006402b839d0fe2002c05c83eb0a8e15a42b8802b0abd015e1f5806a8033019400c80b9011901461f286bc803301b41f580d5011a01e41e583cd06ea02a4095881500ba015c03f806f00a200643a6874b04ce04ec32a407f87ca18d2036c3eb011a01e406a806d07960f34037833301d602a4204881507ee017403f826100c20df41d44093870a071a046c3eb011a1d4c29e831b052a0bd41ce863900f2071c0d0836306e2055413a8057077a17543f5825f055e0aac06d8098811b01e41f580d507960f340d0812501d602a41a8808d08c2024c04a814300b60c9c19980610f86115c1e8832e81271dfc3c0876f07020dac1d2846508be0f941c4408d834201e41f580d500da0c9c03783330f86115c0498281063a027417c80b700b6023205bc281012a1d3c01b80b704a60ac43bc82d100c1024e1e380930a6e032402d85d500c20cba06ac3e50ce9032604a878281770854104872880cb08bc138839f0076019205cc753070a0f34051402d83ae0d84016406584e2027c0328248813f08bc138825680b70b6402d409983461dec04ac0990129016e13a81e300b502660a3819d032a16ca04ac1470b76066433f40938eaa1a2c1d88686811f063c328408d849a1fdc0bc40178ff605ec00b87ae80c309a40a5401b80c2006a044c0b9056200d406c4081858618ba03ec2fd05fe18ea03cc32b0e360fac03c83e50fe215da02dc05b0172056a03cc11d020e01b61f287f10c6901ae1f2857680cf0f942e44051866601bc03e4039827e04c42ec40158012166c00a80390d8a0144082864280a3019c01c86d3002a1b14028860d02420fec21280410d2606c42874039802a00e4083811d0c6100e601c806786760022032c36f075100e61f5863100a2005435c803900120c9c133853d063619c419987c308ae0ab419740518fe2002200dc065003500e618182ff0c0d00ae0ae818302e5002600486c70056005401c811108f2183a01cc009005611e4307803904f61b5201cc0090d8e06cc00a812107f610943548189037900ae004802980521b72004c3e70056005400484790bf603e43184009805609ec03585fb03760054004802b0ce20f4c35c805100be0fe413b86310d3201bc0b8806704ca1ac4170816f09fa1afc13e805700720ec43a481590e8901ae23c802b87ce0f943624009801209ec0154063830e02b40778409080e1f0c209841d0846059a004c0090bb6005436381170daa018c30781b302420fec21286cc80130f9c035400180120002035c5c500c600ac03580150bf6042c02883f90f8618c4338806f01de02b434c406b84f61ae2033c3f506b5018e23c802a80b305743f7403d878e1e3a015c0150b1e00ac36e86c50cf617640208693032606d4321806f037a108c3e1801301dd00ae1f2802987d61b1a010c0ad028100562b9801507ce) (ReplayFast.packedGroup 6 0x55417d82f3023e060c1d8858f0076071c007809700ba050c041801b01aa022415982d9023209940e78379008e04bc2188218803f000418e811f03060104081803b024605a40c081a3011500060b4811f018606ec06e82fb07a6060c0d68081024e0c6408d81370e360514037804107f20ff420081030f86106c20b847702ba10e41d9824301de058435a817502c6053c0a682eb0166007c1aa83ab0001049e0718041005504560938149022a05ec39841c788e600ea0e2c2770b22030203cc10d00f1070e3cf87a303ea1c8a05bc2e7016e1eaa0e0c3e7024506761ba817e832f18dc01d402b8206030c0b4802b02a905c60b8817681e71f3c0794171824205c202cc059084e04720bdc14903f21ce20a4c127022a083c0fb8732822b084c1088114824f049c0a4821503fe1eea063c1a7018d023e0ce808e818f03240634017832e005c0bd81c8832f005c0cb820703e21cca0cbc72d03f61ec20c8c2f5066d019e056810100ce029c21182ed0db1036e046819501b6064408580430082051c04381970eb21c2422e84be837f163c0c181010131055e15b8156807b06d401e41ad835a05a40c680d4835b06bc0c48199008204140a041ab818a06aa07dc185036603ec0d6807e8373035408880a281f701fc08f80fb030904b6040812d02d1026e1f380c28017002c04d40a580160292009c00b002506d600582b8835f002c2b74041801601020d5c00b074506a600586a68333002c2b64195801615720c8c00b0b5d063e005867c8317002c36b4185801618420c1c00b0ae905f6005826a82f3002c3344177801617d20b9c00b0d0105c600586a282db002c34f416980161a6a0b3c00b0d550596005858482b7002c3674159801618fa0abc00b0bad055600586c08297002c36d414380161b120a0c00b0c4d04ee0058620826f002c31941318016155a091c00b0b8d047e00586c88237002c35d411980161aca084c00b0d1d041e00585648207002c34440ff80161a5207ec00b0bb903e600585a881eb002c32f40eb8016193206dc00b0c8d035e005861681ab002c32b40cb80161982061c00b0bf902f600586028177002c30440b5801617ca054c00b0a99028e00585ea813f002c32c409980161502049c00b0b19023600585ee8103002c339407f80161912031c06f00c501f612c833680f306cc238816c80db002c2fa81110d3501a6005813680c3002c06b4007800e02ec03080ff040e1eda030c2130d59017e02f865d0766192a02fc3b1076a193a01dc03b00a30c5c00787c9002900ee005846b0fe20ae41e3805b00be015c01d810500a1017e005869b0ce615bc1ba81a10cae04b43cd405b801615d41f3858c80af002c18f405180de0f9c00586950d5619840d8812a8077002c1f38644801f11e4007401980161914052805100ad003e005800f0032051c2ae861b0016010408286728033003c01d805b07ce006202dc00b00b600ee00580570076017c0058041020a18dc322405f8c6e163201dc00b0aca1a04310856f007603d4010405b80b6017c0308041020a11ac31f406180160e842c2405f8016204a02dc00b0fc5015e00586c90c6e1a22028c1050b19012e00580410aae04a42b640198016006201dc00b04961592007c00f07ce11e4005803b08d61b0201dc00b0ce600662ba863300de024c34d400f88f200ec00c800f0016186c08287510cd100ee005801908f21572010c105101a0e6200cc4790016003c0d887f10b1a191408283990f86108c287400f80161fc436486350aee19d4037880305ba1b0c049869c80170fac01080190016187c025800f0c6e1c02007c00b0032187c01080b90fce154c19d810304ce01f40a18081065e11643f880190aa6099c005861f0fce18bc2f1805f0ea60ebc007812f039e18aa010c07f0033002c0108385003214f43a9839d0676005417d80fd00760144051836d0752098402d405180c2015a01dc0210a7a0bec3f88701003200541ce8753070a00ec06180a300a202d40a0836d04c20ea202bc00b01f101461f585688077002c1f5855e8043015c00580fd00420984134826702960144117809f0076206c10e844a8043015c19980a9064e008406d806900da0142010c7c308ae02a4010805680db0bfc02d406782fa03ca030c26700b70aec0364031806202f2010c2bb0119002e033800b0fe21c02005c3eb0016154c2b48067070a1d4400a8279079a151c0d7802b0ae1002e1f5806700b604243338061067600540108279001617b4015866e80c318643a8866680b7019c1c2815f00b6046c38087db024611ac1a2405b80ce0cec1f58079002a008413c800b00b6185407580610baa01b203cc06702be0a7c3a9839d075a01e41e740678132019c02b8119019601fc19380d5048610141fd846700d2036a04cc0570132041c03f409980ae01fc06a83eb0132052c1348019001204c408f806c813301fc1f5809900b61d44004411f85d20c0409d811e823b06c40c881bc8213047408481070ab104762a7811d0c3103ae31185e3005618ba010c0210b8a03ac35c414b87d61ff206dc3eb01b502ee15980ba816f02dc177413f863204fa065c0c50195051e07e866481d708d40754143864a0c9c318413f850a108209dc6c7016a1a72033c3eb00cd036606c8538822b07ec3de404b8236012a078c0b50b45)) (q (ReplayFast.packedGroup 6 0xa400f8021044a089c3b0870506a6007411b8093085a0e2c3b3402980521d72011c2750082005401e801b00a202c405780df013201e41f385e10c7218a2009c2750025006e00780130062008c023800f008a003c1b9825a802f00cc041400980c6013c0434003802e009400180310012006c3ef81d88007009400b83410006077200bc0d3007e005a033c02505c9015e0a983a880a30194005404f80c601fc037403381120204046870c804b0094019404d812a013a014c0290a69000603e800080970274000404980da0002023c1c5000101160c8800080230044000404388da0002020c4bb000100f60b78000807704d400040398af2000201bc59b000100d61ec800080670304000403185ae0002013c2d500010096188800080470b8400040218662000200fc3170001006e189800080270ce4000400f84ee0002006c3c7017e110406c876880130cdc000c01b003e0024007831d001a000402081ad034e011c009828105a2009401a804c802706b40068001003e01040d3845d0062004c3ae401f801a00040208021035a00240d380470e1209d4021877901d6035406b807703620244038842305a21f0c055809e801f003402081a7001a00840348001035a1d64007802700461cfc384804500f609d43bc400f835a00040068041004201a43ac80a1001204fc0338001035a16742de8048801b003c00f803b006e012c03381ad0012003418781bd084a0fec09080e5081e012200fc03b01aa06b40d0810302d2057400683b307ae012c00f812d007210540b18085000200cc0bf4039835a106c0ba4037822e0444010803b00cd0086005833b038203f2000c01b01c60004010402b8052002a010c03b0e39003e0288020801300ac00683d7001200e400783e70e36008401b8168807300341eb802b00720b8c03a871d0079014600080e2806f1c6c01b4039821e055c01c402b801a00ac028800100cd014601580e100e500ae02881c100760f9c38d802a80a30f5c0da83c700ae06ac06281a3016e09d43d4829f03c6025c3d687a508760da40284057835603142c381a30f05006623c800182be015c03a801907ce0002023c01b00a6011c384404f834e013a034c06900cd020e3c3870f01061e2a044c70b01121e12043c70b01161c42027c04f010e02340458724809f1e7c391804f0f4d021e38f807f0f4101be046878880c7018c387401f803e063a034c08700d1019e04d800c8093012408d4001800200ea02ac05500cd003e007801480c71e3402787868003015c00087cc80a3033c047404987ce00341f3859b0c7a0124082858280930f9c2cd863d0cf2160c03780630016014402486a50256196a031c3e70cf2160c03186a4813f1c243bd80cd0eb9011e023804501f10276017825d04420f6204cc62f02b20f9c2cd864080e303d403880d6812f07bc0be409383de0742047c1ef01a1013e106804e808f011c027408d840e013a045c205009d02260fd804e810707d4027408183e2013a03fc213009d01d600d80418e3a0102039c01b01c60082036c059002e0b5416781d6808b0114027405d80e60174154873a80b7013c06481a700a6016a014c5630052154c07b8546800f001c116804e80d3042c0708041009604ec0208103035a051c037809108461f0c07780ad02e5019e1e3809d00be1d6a030c061033e066c0c685ba80c3023c09e405d80ee01d437e405b83861c8438f81fb0f3901661158115009d005e1148017009d015e1eb800c809f0a44027827b00b9013e02780690a91013e027805d00c20164028800b07ce016c1bb8056809f0174030805900a2002c2ad855500da1584033804e80db018402c855506ee0f9c2c083a104f215ec00a8129009d018603087f500d3166c02e4061809e06240d9837700ba06f421283fb02420f9c2cd86ca80bb0f9c006405b8b3619da02cc0590c0a166c05e405987ce17da02bc063009f1a5c027859b02d9013e1f386a08053040408685448043010400d401f87ce020200dc05b07ae006a006c00d0042007c19d800a803f007c010804f007600a4025c04b020606cc05a404b836206dc0614029803e0084025804f0076015c02c811b005202ec08480ed0226056a02cc01f00960084027803b00ae01640b9810300d202d409087cf0249016600f80210096013c01d8057035e018402e80e3011a030c02c806182d201b40b883fb084a047202ec03b02ba038c22883f907f6106c21281250fde020202bc1af01d6027c0dc80a301aa03cc228404f808218dc38d404b8676008201bc1370206030c10f81548053046c08880ba8043003407e801f0196059c0c6811f004203fc01d81b1030a01840768125029610941fd8121031603ec29f80288043047c052810500fd007e049801b801a02640cb853d063605943a983af0152060c0cc871b00360f8c083400d801a04c400f800d073a18e406285670082068c02080db027605040ce80d6803f01fc006c0c5037e0034056801f023e02940c380ff03461b8c0538056803f02b40628021003e060a010c385037e010407480bf006e0f341578419009d007e06281bf032a006c033810680371f9c05c816500960052006c0c5037e05a40cc81670082068c0cc804102e606c40c980c502f201bc010874f03520014006827901421abc0bb4001803e0004190811b063a) (q (ReplayFast.packedGroup 3 0xc02680110011000e0078003004a006c0058133005a031a002c001001e001c002803b03b1001600780050069004e000800f067a00641b6801d03d2005401d8012803b0164024801480330cf4000800f08c60794002802503bd000600d802f001e014c0008042802b006c033400184420002009c00704e60162008c0190055003600d80130346006c0098095003a00f413a8375074e054402b803700220054006804b0272017400f806b01cd007e05f83c700aa017c00f87688027004c0138341003a00f413a801b034a00e41f9815102d5007e2d380f10b2d007600d80610cd6006c00880bf04ea008c0d287650ec6) (ReplayFast.packedGroup 1 0x1940068043002a0aac009800306b20004007801b0016016c008801680070004007801b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12461 : (runProg 6 (evenMask 217) (s12461,get4 s12461 0) p12461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have u86 := (R (R u88 (R (R (R Z1248 u72 72) u84 84) u87 87) 88) u96 96)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s12461 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1828,Z3458,Z5150⟩,⟨(R u65 Z434 65),(R u109 Z2110 109),(R (R Z3983 u72 72) u79 79),(R Z5593 u91 91)⟩,⟨Z783,(R u45 Z2332 45),(R Z4519 u96 96),Z6737⟩,⟨Z1416,(R u49 Z2682 49),(R Z4866 u72 72),(R (R Z7440 u80 80) u119 119)⟩⟩,⟨⟨(R u65 Z62 65),Z1853,Z3589,(R Z5242 u79 79)⟩,⟨Z506,(R Z2210 u59 59),Z4083,(R Z5670 u91 91)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2364 109),Z4615,Z6830⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),Z2777,(R Z4939 u84 84),Z7691⟩⟩,⟨⟨(R u65 Z130 65),Z1963,Z3710,(R Z5296 u79 79)⟩,⟨(R (R Z563 u79 79) u91 91),(R u60 Z2252 60),Z4171,(R Z5733 u96 96)⟩,⟨Z998,(R u113 Z2508 113),(R Z4746 u72 72),(R Z6939 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2991,(R Z5003 u96 96),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u86 Z281 86),Z2030,Z3813,(R Z5410 u84 84)⟩,⟨Z671,Z2286,(R Z4422 u91 91),Z6089⟩,⟨Z1329,(R u113 Z2556 113),(R Z4828 u72 72),Z7343⟩,⟨(R Z1786 u39 39),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z5061 u79 79) u91 91),(R Z1786 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1832,Z3464,Z5160⟩,⟨Z472,(R u109 Z2122 109),(R Z4042 u72 72),(R Z5603 u96 96)⟩,⟨Z787,(R u45 Z2336 45),(R Z4531 u96 96),(R Z6782 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z2756 u22 22) u56 56),(R Z4889 u72 72),(R Z7447 u80 80)⟩⟩,⟨⟨(R u65 Z68 65),Z1867,Z3619,(R (R Z5256 u79 79) u91 91)⟩,⟨Z511,Z2217,Z4099,(R Z5696 u91 91)⟩,⟨(R u86 Z926 86),(R u45 Z2395 45),Z4667,Z6840⟩,⟨(R u29 Z1469 29),(R (R u120 (R Z2887 u119 119) 120) u128 128),(R Z4947 u84 84),Z7709⟩⟩,⟨⟨Z176,Z1973,Z3718,(R (R Z5341 u84 84) u96 96)⟩,⟨Z567,(R u60 Z2259 60),(R (R Z4207 u79 79) u91 91),(R Z5745 u96 96)⟩,⟨Z1005,(R u113 Z2515 113),(R Z4758 u72 72),(R Z7031 u119 119)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z2996 u124 124),(R Z5010 u96 96),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u86 Z293 86),Z2048,Z3841,(R (R Z5527 u87 87) u91 91)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u45 Z2298 45),Z4451,(R Z6313 u80 80)⟩,⟨(R (R Z1354 u89 89) u94 94),(R u49 Z2587 49),(R (R (R Z4838 u72 72) u91 91) u96 96),Z7350⟩,⟨(R u103 Z1808 103),(R u64 Z3280 64),(R Z5081 u84 84),(R u103 Z1808 103)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1836,Z3539,Z5185⟩,⟨Z488,Z2170,(R Z4054 u79 79),Z5633⟩,⟨Z791,(R u109 Z2356 109),(R Z4546 u96 96),(R Z6787 u80 80)⟩,⟨Z1424,(R u120 (R u86 Z2764 86) 120),(R Z4910 u96 96),Z7490⟩⟩,⟨⟨(R u65 Z116 65),(R u109 (R u103 Z1911 103) 109),Z3653,(R (R Z5262 u79 79) u96 96)⟩,⟨Z522,(R Z2237 u111 111),(R Z4122 u79 79),(R Z5711 u96 96)⟩,⟨Z954,(R (R Z2482 u111 111) u128 128),Z4702,Z6849⟩,⟨(R u29 Z1501 29),(R u60 Z2958 60),(R Z4977 u87 87),Z7735⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u103 Z2004 103),Z3735,(R (R (R Z5352 u84 84) u91 91) u96 96)⟩,⟨Z582,Z2270,(R Z4227 u79 79),Z5800⟩,⟨(R u88 (R u86 Z1134 86) 88),Z2522,(R (R (R Z4772 u72 72) u79 79) u91 91),(R Z7076 u80 80)⟩,⟨Z1735,(R u64 (R u60 Z3071 60) 64),Z5024,Z1735⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R u120 (R u103 Z2059 103) 120),Z3868,(R (R Z5536 u87 87) u96 96)⟩,⟨(R Z747 u31 31),(R u45 Z2312 45),(R Z4491 u91 91),Z6535⟩,⟨Z1374,(R u113 Z2605 113),(R (R Z4852 u72 72) u96 96),(R Z7418 u80 80)⟩,⟨Z1819,Z3335,Z5117,Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1844,Z3570,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩,⟨Z498,Z2183,(R Z4074 u91 91),(R (R Z5657 u91 91) u96 96)⟩,⟨Z795,(R u109 Z2360 109),Z4595,Z6800⟩,⟨(R u60 Z1429 60),(R u120 (R u86 Z2773 86) 120),(R (R Z4926 u79 79) u96 96),Z7582⟩⟩,⟨⟨(R u65 Z126 65),Z1946,Z3675,(R Z5275 u79 79)⟩,⟨Z547,Z2246,(R Z4147 u96 96),(R Z5719 u96 96)⟩,⟨Z991,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4739 u72 72) u91 91),Z6863⟩,⟨(R u29 Z1507 29),Z2978,Z4986,Z7769⟩⟩,⟨⟨(R u65 Z227 65),(R (R u103 Z2025 103) u111 111),Z3759,(R Z5385 u84 84)⟩,⟨(R Z613 u80 80),Z2277,(R Z4247 u79 79),Z5838⟩,⟨Z1161,(R u113 Z2551 113),(R (R (R Z4815 u72 72) u87 87) u96 96),(R Z7191 u80 80)⟩,⟨Z1760,Z3183,Z5042,Z1760⟩⟩,⟨⟨Z364,(R u120 Z2068 120),Z3881,(R Z5557 u87 87)⟩,⟨Z779,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z4514 u96 96),Z6641⟩,⟨(R (R Z1385 u31 31) u59 59),(R u60 Z2648 60),(R Z4859 u72 72),(R Z7436 u80 80)⟩,⟨Z1824,Z3451,(R Z5141 u96 96),Z1824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1829,Z3460,Z5152⟩,⟨(R (R Z455 u77 77) u89 89),(R u109 Z2115 109),(R (R Z4006 u72 72) u96 96),(R Z5598 u96 96)⟩,⟨Z784,(R u45 Z2333 45),(R Z4526 u96 96),Z6753⟩,⟨(R u60 Z1417 60),(R u113 Z2713 113),(R Z4874 u72 72),(R Z7441 u80 80)⟩⟩,⟨⟨(R u65 Z63 65),Z1855,Z3614,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩,⟨Z507,Z2211,Z4087,(R Z5675 u91 91)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2365 109),Z4651,Z6831⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R u86 Z2778 86),(R (R Z4940 u84 84) u91 91),Z7697⟩⟩,⟨⟨Z158,Z1969,Z3712,(R Z5298 u79 79)⟩,⟨(R (R Z564 u79 79) u91 91),(R u60 Z2254 60),Z4172,(R Z5736 u96 96)⟩,⟨Z999,(R u113 Z2510 113),(R Z4749 u72 72),(R Z6943 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z2993 u124 124),(R Z5005 u96 96),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨Z282,Z2041,Z3818,(R (R Z5510 u87 87) u96 96)⟩,⟨Z694,(R Z2291 u124 124),(R Z4426 u96 96),(R Z6307 u80 80)⟩,⟨Z1330,(R u113 Z2557 113),(R Z4831 u72 72),Z7345⟩,⟨(R u103 Z1796 103),(R (R Z3209 u94 94) u125 125),(R (R Z5062 u79 79) u96 96),(R u103 Z1796 103)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1833,Z3467,Z5163⟩,⟨Z475,Z2157,(R Z4043 u72 72),(R Z5606 u96 96)⟩,⟨Z788,(R u45 Z2337 45),(R Z4534 u96 96),(R Z6783 u80 80)⟩,⟨Z1421,(R (R Z2757 u22 22) u56 56),(R Z4892 u72 72),(R Z7453 u80 80)⟩⟩,⟨⟨(R u65 Z70 65),Z1869,Z3620,(R (R Z5258 u79 79) u96 96)⟩,⟨Z512,(R u123 Z2223 123),Z4103,(R Z5700 u91 91)⟩,⟨(R u86 Z927 86),Z2435,Z4675,Z6841⟩,⟨(R u29 Z1470 29),(R Z2916 u59 59),(R Z4950 u84 84),Z7715⟩⟩,⟨⟨Z182,Z1974,Z3719,(R Z5345 u84 84)⟩,⟨Z570,(R u60 Z2261 60),(R (R Z4210 u79 79) u96 96),Z5759⟩,⟨Z1009,(R u113 Z2517 113),(R Z4759 u72 72),(R Z7068 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 (R u123 Z3037 123) 127),Z5014,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z2055 u39 39) u56 56),Z3854,(R (R Z5532 u87 87) u96 96)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R u45 Z2302 45),Z4462,(R Z6321 u80 80)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u49 Z2588 49),(R (R Z4839 u72 72) u91 91),(R Z7398 u80 80)⟩,⟨(R u103 Z1809 103),(R u64 (R u60 Z3283 60) 64),(R Z5083 u84 84),(R u103 Z1809 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1837,Z3540,(R (R (R Z5196 u79 79) u84 84) u91 91)⟩,⟨Z492,Z2176,(R Z4055 u79 79),Z5638⟩,⟨Z792,(R u109 Z2357 109),(R Z4547 u96 96),(R Z6790 u80 80)⟩,⟨Z1425,Z2768,Z4911,Z7495⟩⟩,⟨⟨(R u65 Z117 65),(R u109 Z1917 109),Z3656,(R (R Z5263 u79 79) u96 96)⟩,⟨Z524,Z2242,(R Z4123 u79 79),(R Z5712 u96 96)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z2483 u80 80) u111 111),Z4703,Z6850⟩,⟨(R u29 Z1503 29),(R u60 Z2959 60),(R Z4979 u91 91),Z7741⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u103 Z2007 103),Z3737,(R (R Z5358 u84 84) u91 91)⟩,⟨Z600,Z2272,(R Z4231 u79 79),Z5802⟩,⟨(R u88 (R u86 Z1137 86) 88),(R u49 Z2528 49),(R (R (R Z4773 u72 72) u79 79) u96 96),Z7120⟩,⟨Z1749,(R u45 (R u29 Z3115 29) 45),Z5027,Z1749⟩⟩,⟨⟨Z354,(R u103 Z2061 103),Z3875,(R (R Z5537 u87 87) u96 96)⟩,⟨(R Z748 u31 31),(R u109 Z2314 109),(R Z4495 u91 91),Z6557⟩,⟨(R Z1381 u31 31),(R u123 (R u113 Z2615 113) 123),(R (R Z4853 u72 72) u96 96),(R (R Z7419 u80 80) u119 119)⟩,⟨Z1821,Z3339,Z5122,Z1821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1846,Z3572,(R (R Z5230 u79 79) u87 87)⟩,⟨Z501,Z2184,(R Z4075 u91 91),(R (R Z5658 u91 91) u96 96)⟩,⟨Z796,(R u109 Z2361 109),Z4599,Z6807⟩,⟨(R u60 Z1431 60),(R u120 Z2774 120),(R Z4927 u79 79),Z7585⟩⟩,⟨⟨(R u65 Z127 65),Z1949,Z3689,(R Z5278 u79 79)⟩,⟨(R (R Z559 u79 79) u91 91),(R u60 Z2248 60),Z4162,(R Z5720 u96 96)⟩,⟨Z992,(R u49 Z2505 49),(R (R Z4740 u72 72) u96 96),Z6890⟩,⟨(R u29 Z1510 29),Z2979,(R (R Z4991 u91 91) u96 96),Z7770⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u103 Z2027 103) u111 111) u119 119),Z3773,(R Z5388 u84 84)⟩,⟨(R Z616 u80 80),Z2279,(R (R Z4270 u84 84) u96 96),Z5845⟩,⟨(R (R Z1169 u24 24) u31 31),(R u113 Z2552 113),(R (R Z4816 u72 72) u87 87),Z7245⟩,⟨Z1761,(R (R Z3205 u125 125) u128 128),Z5045,Z1761⟩⟩,⟨⟨Z366,(R u120 Z2070 120),(R Z3975 u72 72),(R Z5572 u87 87)⟩,⟨Z780,Z2329,(R Z4515 u96 96),(R Z6716 u80 80)⟩,⟨Z1413,(R u120 Z2660 120),(R Z4861 u72 72),(R Z7437 u80 80)⟩,⟨Z1825,Z3452,(R Z5142 u96 96),Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1830,Z3462,Z5155⟩,⟨Z459,(R u109 Z2116 109),(R (R Z4007 u72 72) u96 96),(R Z5599 u96 96)⟩,⟨Z785,(R u45 Z2334 45),(R Z4527 u96 96),Z6768⟩,⟨Z1418,(R (R (R Z2731 u85 85) u119 119) u125 125),(R Z4884 u72 72),(R Z7444 u80 80)⟩⟩,⟨⟨(R u65 Z65 65),Z1858,Z3615,(R (R Z5249 u79 79) u91 91)⟩,⟨Z508,(R Z2212 u59 59),Z4094,(R Z5678 u91 91)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2383 45),Z4655,Z6833⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z4941 u84 84) u96 96),Z7702⟩⟩,⟨⟨Z159,Z1971,Z3715,(R Z5305 u79 79)⟩,⟨Z565,(R u60 Z2256 60),Z4182,(R Z5738 u96 96)⟩,⟨Z1003,(R u113 Z2512 113),(R (R Z4751 u72 72) u79 79),Z6968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z2994 u124 124),(R Z5006 u96 96),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u86 Z290 86),Z2043,Z3820,(R Z5516 u87 87)⟩,⟨Z695,(R Z2292 u124 124),(R Z4427 u96 96),(R Z6309 u80 80)⟩,⟨Z1348,(R u113 Z2558 113),(R Z4833 u72 72),Z7348⟩,⟨(R u103 Z1797 103),(R u64 (R u60 Z3276 60) 64),(R Z5068 u79 79),(R u103 Z1797 103)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1834,Z3488,Z5178⟩,⟨Z478,Z2158,Z4050,Z5610⟩,⟨Z789,(R u45 Z2338 45),(R Z4535 u96 96),(R Z6784 u80 80)⟩,⟨(R u60 Z1422 60),(R u120 Z2762 120),(R Z4896 u72 72),(R Z7462 u80 80)⟩⟩,⟨⟨(R u65 Z71 65),Z1870,Z3635,(R (R Z5259 u79 79) u96 96)⟩,⟨Z518,(R u123 Z2229 123),Z4114,(R Z5708 u96 96)⟩,⟨Z941,(R u64 Z2455 64),Z4686,Z6842⟩,⟨(R u29 Z1477 29),(R u123 (R u113 Z2921 113) 123),(R (R Z4968 u87 87) u96 96),(R Z7727 u119 119)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z1975,Z3724,(R Z5347 u84 84)⟩,⟨Z574,(R u60 Z2262 60),(R (R Z4211 u79 79) u96 96),Z5769⟩,⟨(R u29 Z1056 29),(R u113 Z2519 113),(R Z4763 u72 72),(R Z7069 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 (R u123 Z3042 123) 127),Z5016,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z300,(R u103 Z2057 103),Z3861,(R (R Z5533 u87 87) u96 96)⟩,⟨(R (R Z722 u77 77) u94 94),(R u45 Z2304 45),(R (R Z4470 u91 91) u96 96),(R Z6337 u80 80)⟩,⟨(R (R Z1358 u89 89) u94 94),(R u123 (R u113 Z2603 113) 123),(R (R Z4844 u72 72) u91 91),(R Z7400 u80 80)⟩,⟨Z1815,Z3325,(R (R Z5104 u87 87) u96 96),Z1815⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1838,Z3563,(R (R (R Z5197 u79 79) u84 84) u96 96)⟩,⟨Z496,Z2177,Z4070,Z5645⟩,⟨Z793,(R u109 Z2358 109),Z4571,Z6793⟩,⟨(R u60 Z1426 60),(R u120 Z2771 120),Z4916,Z7516⟩⟩,⟨⟨(R u65 Z118 65),Z1924,Z3671,(R (R Z5266 u79 79) u96 96)⟩,⟨Z531,Z2244,Z4138,(R Z5715 u96 96)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4733 u72 72),Z6856⟩,⟨(R u29 Z1504 29),(R u60 Z2962 60),(R Z4980 u96 96),Z7742⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u103 Z2016 103),Z3756,(R (R Z5364 u84 84) u96 96)⟩,⟨Z607,Z2273,(R Z4235 u79 79),Z5805⟩,⟨(R (R u86 (R Z1146 u85 85) 86) u94 94),(R u49 Z2529 49),(R (R Z4774 u72 72) u79 79),Z7177⟩,⟨Z1752,(R u45 (R u29 Z3124 29) 45),Z5036,Z1752⟩⟩,⟨⟨Z357,(R u120 (R u103 Z2062 103) 120),Z3876,(R (R Z5540 u87 87) u96 96)⟩,⟨(R Z750 u31 31),(R u109 Z2315 109),(R Z4506 u91 91),Z6589⟩,⟨(R (R Z1382 u31 31) u59 59),(R u123 (R u113 Z2616 113) 123),(R (R Z4854 u72 72) u96 96),(R Z7434 u80 80)⟩,⟨Z1822,Z3393,(R Z5133 u91 91),Z1822⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1847,Z3575,(R (R Z5233 u79 79) u87 87)⟩,⟨Z503,Z2185,(R Z4078 u96 96),(R (R Z5661 u91 91) u96 96)⟩,⟨Z797,(R u109 Z2362 109),Z4603,Z6812⟩,⟨(R u60 Z1432 60),(R u120 (R u86 Z2775 86) 120),(R Z4932 u79 79),Z7688⟩⟩,⟨⟨(R u65 Z128 65),Z1951,Z3707,(R Z5283 u79 79)⟩,⟨(R Z560 u79 79),Z2249,Z4167,(R Z5723 u96 96)⟩,⟨Z993,(R u113 Z2506 113),(R Z4741 u72 72),(R Z6933 u80 80)⟩,⟨(R (R Z1627 u24 24) u31 31),Z2989,(R Z4997 u91 91),Z7776⟩⟩,⟨⟨Z247,(R (R (R u103 Z2028 103) u111 111) u119 119),Z3810,(R Z5401 u84 84)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2281,(R (R Z4379 u87 87) u96 96),Z5855⟩,⟨(R u29 Z1255 29),(R u113 Z2553 113),(R (R Z4821 u72 72) u87 87),(R Z7296 u80 80)⟩,⟨Z1762,(R (R (R Z3206 u94 94) u125 125) u128 128),Z5049,Z1762⟩⟩,⟨⟨(R Z374 u24 24),(R u120 Z2073 120),(R Z3978 u72 72),(R Z5579 u87 87)⟩,⟨Z781,(R u45 Z2330 45),(R Z4516 u96 96),Z6720⟩,⟨Z1414,(R u120 Z2666 120),(R Z4862 u72 72),(R Z7438 u80 80)⟩,⟨Z1826,Z3454,(R Z5143 u96 96),Z1826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1831,Z3463,Z5159⟩,⟨Z471,(R u109 Z2121 109),(R Z4031 u72 72),(R Z5601 u96 96)⟩,⟨Z786,(R u45 Z2335 45),(R Z4530 u96 96),(R Z6780 u80 80)⟩,⟨Z1419,Z2734,(R Z4887 u72 72),(R Z7445 u80 80)⟩⟩,⟨⟨(R u65 Z66 65),Z1864,Z3616,(R (R Z5253 u79 79) u91 91)⟩,⟨Z509,(R Z2213 u59 59),Z4095,(R Z5693 u91 91)⟩,⟨(R Z908 u22 22),(R u45 Z2386 45),Z4666,Z6839⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R u120 (R u88 Z2879 88) 120),(R Z4946 u84 84),Z7706⟩⟩,⟨⟨Z160,Z1972,Z3716,(R (R Z5335 u84 84) u87 87)⟩,⟨Z566,(R u60 Z2258 60),Z4183,(R Z5741 u96 96)⟩,⟨Z1004,(R u113 Z2514 113),(R (R Z4757 u72 72) u96 96),Z6984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z2995 u124 124),(R Z5007 u96 96),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z291,Z2045,Z3830,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z2294 u124 124),Z4442,(R Z6311 u80 80)⟩,⟨Z1349,Z2575,(R Z4836 u72 72),(R Z7349 u119 119)⟩,⟨Z1800,(R u64 (R u60 Z3277 60) 64),(R Z5075 u84 84),Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1835,Z3536,Z5181⟩,⟨Z486,Z2159,Z4051,Z5620⟩,⟨Z790,(R u45 Z2339 45),(R Z4536 u96 96),(R Z6785 u80 80)⟩,⟨(R u60 Z1423 60),(R u120 Z2763 120),(R Z4904 u79 79),(R Z7471 u80 80)⟩⟩,⟨⟨(R u65 Z115 65),(R u109 (R u103 Z1899 103) 109),Z3642,(R (R Z5261 u79 79) u96 96)⟩,⟨Z519,(R u123 Z2235 123),Z4115,(R Z5710 u96 96)⟩,⟨Z953,Z2457,Z4687,Z6848⟩,⟨(R (R u29 Z1483 29) u31 31),Z2946,(R Z4974 u87 87),Z7733⟩⟩,⟨⟨(R Z189 u72 72),Z1976,Z3733,(R Z5350 u84 84)⟩,⟨Z576,Z2269,(R Z4219 u79 79),Z5797⟩,⟨(R u29 Z1057 29),(R u113 Z2521 113),(R (R (R Z4770 u72 72) u79 79) u87 87),(R Z7071 u80 80)⟩,⟨Z1723,(R (R u123 (R Z3049 u91 91) 123) u124 124),Z5019,Z1723⟩⟩,⟨⟨Z308,(R u103 Z2058 103),Z3866,(R (R Z5535 u87 87) u96 96)⟩,⟨(R Z745 u31 31),(R u45 Z2306 45),(R (R Z4471 u91 91) u96 96),Z6533⟩,⟨Z1362,(R u113 Z2604 113),(R (R Z4849 u72 72) u96 96),(R Z7412 u80 80)⟩,⟨Z1818,Z3333,(R Z5110 u87 87),Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1840,Z3566,(R (R Z5203 u79 79) u84 84)⟩,⟨Z497,Z2182,Z4071,(R (R Z5653 u91 91) u96 96)⟩,⟨Z794,(R u109 Z2359 109),Z4583,Z6795⟩,⟨Z1427,(R u120 Z2772 120),(R (R Z4921 u79 79) u84 84),Z7580⟩⟩,⟨⟨(R u65 Z125 65),Z1936,Z3672,(R Z5272 u79 79)⟩,⟨Z542,(R u60 Z2245 60),(R Z4146 u96 96),(R Z5718 u96 96)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4734 u72 72) u79 79),Z6857⟩,⟨(R u29 Z1506 29),Z2965,Z4981,Z7748⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u103 Z2024 103) u111 111) u119 119),Z3758,(R (R Z5368 u84 84) u96 96)⟩,⟨(R Z612 u80 80),Z2275,(R Z4246 u79 79),Z5809⟩,⟨Z1160,(R u113 Z2550 113),(R (R Z4779 u72 72) u79 79),(R Z7189 u80 80)⟩,⟨Z1759,Z3158,Z5037,Z1759⟩⟩,⟨⟨Z360,(R u120 (R u103 Z2064 103) 120),Z3879,(R Z5549 u87 87)⟩,⟨Z778,(R u109 Z2322 109),(R Z4507 u91 91),Z6617⟩,⟨(R (R Z1383 u31 31) u59 59),(R u113 Z2617 113),(R (R Z4857 u72 72) u96 96),(R Z7435 u80 80)⟩,⟨Z1823,Z3395,(R Z5138 u96 96),Z1823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1848,Z3579,(R (R Z5236 u79 79) u96 96)⟩,⟨Z504,Z2189,(R Z4079 u96 96),(R Z5667 u91 91)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2363 109),Z4614,Z6829⟩,⟨(R u60 Z1433 60),(R u120 (R u86 Z2776 86) 120),(R Z4935 u79 79),Z7689⟩⟩,⟨⟨(R u65 Z129 65),Z1962,Z3708,(R Z5293 u79 79)⟩,⟨(R (R Z561 u79 79) u91 91),Z2251,Z4170,(R Z5732 u96 96)⟩,⟨Z997,(R u113 Z2507 113),(R Z4745 u72 72),(R Z6935 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2990,(R Z5000 u91 91),Z7797⟩⟩,⟨⟨Z262,(R (R (R u103 Z2029 103) u111 111) u119 119),Z3811,(R Z5403 u84 84)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2283,(R Z4395 u87 87),Z6017⟩,⟨Z1307,(R u113 Z2554 113),(R (R Z4827 u72 72) u96 96),(R Z7300 u80 80)⟩,⟨Z1763,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z5059 u79 79) u87 87),Z1763⟩⟩,⟨⟨(R Z377 u24 24),(R u45 Z2084 45),(R (R Z3982 u72 72) u79 79),(R (R Z5587 u91 91) u96 96)⟩,⟨Z782,(R u45 Z2331 45),(R Z4518 u96 96),(R Z6733 u80 80)⟩,⟨Z1415,(R (R Z2678 u84 84) u124 124),(R Z4863 u72 72),(R Z7439 u80 80)⟩,⟨Z1827,Z3455,(R Z5146 u96 96),Z1827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12461 ok12461)
