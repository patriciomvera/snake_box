import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s33275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 16643981328) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 9371864822732938641460) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 882783596853772302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 138549404860432) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 109962706092076) (lf 1564851) (lf 1564851)) (node (lf 942147) (lf 1135023662652194900) (lf 942147) (lf 942147)) (node (lf 140204310421719) (lf 882795691481956388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95119098552453) (lf 1144006672785104936) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 139651667968076) (lf 14430036103) (lf 14430036103)) (node (lf 66527500738633) (lf 138004547862550) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358887615) (lf 140751447654456) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15772016811) (lf 139648916504640) (lf 15772016811) (lf 15772016811)) (node (lf 16040845521) (lf 9298077839840896450600) (lf 16040845521) (lf 16040845521)) (node (lf 139104127393965) (lf 1130538760359821392) (lf 139104127393965) (lf 139104127393965)) (lf 3457321))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 103366241173668) (lf 1144009971319816208) (lf 103366241173668) (lf 103366241173668)) (node (lf 778323) (lf 8855401025763917086774) (lf 778323) (lf 778323)) (node (lf 68727329415221) (lf 1153030365788028942) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1215980696489771014) (lf 12214362166) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1548461) (lf 131953073193006) (lf 1548461) (lf 1548461)) (node (lf 8929278100447367282850) (lf 138001863180296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 66528440295481) (lf 1153055656032239652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811084653856798556166) (lf 878300895061114926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 136355548954736) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 1130531060959739942) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304291885296) (lf 9076861041537218084932) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 97318390243469) (lf 1080976073842098252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 783720899605282860) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 140754334695542) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 104465887019174) (lf 136347495432208) (lf 104465887019174) (lf 104465887019174)) (node (lf 1126021967398977738) (lf 1135023662652096576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905641205941) (lf 891803990382395414) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14094319763) (lf 14362894422) (lf 14094319763) (lf 14094319763)) (node (lf 1441187619047702584) (lf 109963377180726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933)) (node (lf 17249018089) (lf 129754184122424) (lf 17249018089) (lf 17249018089))) (node (node (lf 8486322021408760414342) (lf 954862082686738484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 783718700582027304) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 138005219508342) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 1153055660998295662) (lf 3211529) (lf 3211529))) (node (node (lf 11142328850567594852366) (lf 1144031961552699459) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178579145) (lf 1144008871808598060) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 140748628738056) (lf 17114718383) (lf 17114718383)) (lf 3211591))) (node (node (node (lf 108862792384647) (lf 548880) (lf 108862792384647) (lf 108862792384647)) (node (lf 11511308765289750364200) (lf 94569274638376) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523620447) (lf 1144024264971386952) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511255) (lf 1107994367903711254) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 303139) (lf 774711497837576227) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 16912449600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 16844783636) (lf 6912794663) (lf 6912794663)) (node (lf 114852565098911132447113276) (lf 140753059053672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128104447402149) (lf 1116999922186387510) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301381) (lf 954855485616947240) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630988) (lf 1130533261996294212) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162391)) (node (node (lf 8781505959783715651726) (lf 1144050653250650179) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916741) (lf 1144009971320225838) (lf 14295916741) (lf 14295916741)) (node (lf 132507192074417) (lf 140750642249736) (lf 132507192074417) (lf 132507192074417)) (lf 3359063)))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 16308920467) (lf 92363272028176) (lf 16308920467) (lf 16308920467)) (node (lf 1761493) (lf 1116991671688233012) (lf 1761493) (lf 1761493)) (node (lf 1990771) (lf 1062927584632946702) (lf 1990771) (lf 1990771))) (node (node (lf 42334217707533) (lf 13087604776) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056371) (lf 11543511084) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1135039055815114848) (lf 1990885) (lf 1990885)) (node (lf 140204310323383) (lf 140748494667812) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 107213926957100) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 17181925398) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106334) (lf 1099008059235991608) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59926403964941) (lf 1080973874818842696) (lf 59926403964941) (lf 59926403964941)) (node (lf 13624729743) (lf 9298113868637915480104) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 1130537662458789992) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506477))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 1098981675319574692) (lf 98962489376784) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 680011) (lf 1116992771199860790) (lf 680011) (lf 680011)) (node (lf 66528305913909) (lf 114354578178068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95667109314694) (lf 548928) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 138004547862536) (lf 7047258181) (lf 7047258181)) (node (lf 1693419988264583224) (lf 140749300875302) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 96218610196615) (lf 954870335063883822) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035271) (lf 139654620758136) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 1130538757541249062) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195139) (lf 1153049061244076102) (lf 3195139) (lf 3195139))) (node (node (lf 130303739076749) (lf 1144026463994478659) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 819749696624312364) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 108856348950536) (lf 140203907735783) (lf 140203907735783)) (lf 3440961))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 135252682399910) (lf 1080973869248479248) (lf 135252682399910) (lf 135252682399910)) (node (lf 8389402717) (lf 138546787385408) (lf 8389402717) (lf 8389402717)) (node (lf 139104664330421) (lf 114361021104150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132456466) (lf 16107462768) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 565315) (lf 12214599734) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 140754333827084) (lf 15369543845) (lf 15369543845)) (node (lf 1007731) (lf 891820490170613828) (lf 1007731) (lf 1007731))) (node (node (lf 22542605918217) (lf 107214464090164) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 7822230227550390878248) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 138001997414456) (lf 68727060930667) (lf 68727060930667)) (lf 3195149)) (node (node (lf 97318524477583) (lf 136352529055840) (lf 97318524477583) (lf 97318524477583)) (node (lf 7718215763) (lf 7896026214343152943150) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946257) (lf 114361021104136) (lf 62129856946257) (lf 62129856946257)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 98966985670672) (lf 40134926016521) (lf 40134926016521)) (node (lf 499739) (lf 11274813480) (lf 499739) (lf 499739)) (node (lf 2089183) (lf 9150539935839179931724) (lf 2089183) (lf 2089183)) (node (lf 65428660084791) (lf 140753058463766) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1400995) (lf 107213658521640) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 117661166649416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 138004279394324) (lf 15638257831) (lf 15638257831)) (node (lf 9445872513900345131228) (lf 1108019660563857524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044931881915957412) (lf 109955995140131) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886822541) (lf 7527172394363048755240) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 140754334285892) (lf 132507057873101) (lf 132507057873101)) (lf 3326231)) (node (node (lf 132503030849709) (lf 11274616848) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 9150404814656219037748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 140751447654408) (lf 141303419347177) (lf 141303419347177)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 1144006672784883728) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711852233) (lf 1135007169977516086) (lf 16711852233) (lf 16711852233)) (node (lf 16443662547) (lf 140747017994254) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472331) (lf 11678277678) (lf 13758472331) (lf 13758472331)) (node (lf 4362575917) (lf 139649520484396) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 137998104625160) (lf 1990887) (lf 1990887)) (node (lf 9372063017957968363702) (lf 8707800041680603316260) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113757855906) (lf 107213927219244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 131955757547606) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130531060825522212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9408965512754617893054) (lf 140753461166136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11068532857727317475340) (lf 1144024269602144328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040648847) (lf 1080956277062631464) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574827) (lf 1130537662727225452) (lf 69826572574827) (lf 69826572574827)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3211639) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508519) (lf 100059853537296) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 109957605818432) (lf 1810635) (lf 1810635)) (node (lf 139104933028083) (lf 17181310996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 13691543628) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 17181925384) (lf 7852564549) (lf 7852564549)) (node (lf 136905775554793) (lf 1153035864956862502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127004935774343) (lf 1144009973803499566) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012101) (lf 7379472340983537303592) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 16845766712) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326211) (lf 1153055658985029712) (lf 3326211) (lf 3326211))) (node (node (lf 8707709976289488486540) (lf 1080980466318344259) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 900814489917128748) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735727) (lf 936838887815544840) (lf 140203907735727) (lf 140203907735727)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 66524279136309) (lf 1117004865827602448) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 918844281589432392) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618382004) (lf 134148203675670) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47832446984199) (lf 16643981379) (lf 47832446984199) (lf 47832446984199)) (node (lf 1614019) (lf 139650191573046) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130511268139532302) (lf 7986815079) (lf 7986815079)) (node (lf 2056435) (lf 140750777352262) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241161) (lf 900827140072210486) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 7896026211044618059816) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 138004682096696) (lf 68727060930661) (lf 68727060930661)) (lf 3457297)) (node (node (lf 131403519221903) (lf 139651063988320) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 900815587818078254) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 17181310984) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3490125))) (node (node (node (lf 9740205152082650513412) (lf 112161125400592) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516123) (lf 11275075624) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 1080976068271931468) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538391) (lf 7674593222366639472676) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 55528357437477) (lf 918841537642201128) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 138005219033108) (lf 16577781959) (lf 16577781959)) (node (lf 9335178535360133824700) (lf 936856480001851448) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 116561319460928) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 9150485872852442087464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 1130534361642156102) (lf 139104396091621) (lf 139104396091621)) (lf 3309861)) (node (node (lf 131953275027628) (lf 12214255632) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426780905495) (lf 1135006070465888308) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347121) (lf 140753863868424) (lf 141303419347121) (lf 141303419347121)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 95661806960656) (lf 64324987297813) (lf 64324987297813)) (node (lf 136353804878024) (lf 9150485880549023481910) (lf 136353804878024) (lf 136353804878024)) (node (lf 9224480056519836713138) (lf 96766553161742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 12080930868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 112161863598126) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 137999715434504) (lf 1925315) (lf 1925315)) (node (lf 9372058511608756486326) (lf 1153035864822644772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 16107044960) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 137999849816102) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224751857) (lf 1153030369411907652) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 97318390292621) (lf 112156629106755) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 9150666016837537234984) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574767) (lf 1130538762373087342) (lf 69826572574767) (lf 69826572574767)) (lf 3211577))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855654) (lf 109955995140112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1080976068271767616) (lf 2056415) (lf 2056415)) (node (lf 134706483601589) (lf 1108015258624950292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250834952) (lf 14227767363) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 17114325167) (lf 136351522422836) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 138000521592844) (lf 16443580645) (lf 16443580645)) (node (lf 16712130793) (lf 107763951239224) (lf 16712130793) (lf 16712130793))) (node (node (lf 127005875298439) (lf 107214463828020) (lf 127005875298439) (lf 127005875298439)) (node (lf 7181279307) (lf 9371720700947792756776) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052578913616040) (lf 138004279984232) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3482023) (lf 1153056760107286632) (lf 3482023) (lf 3482023))) (node (node (lf 61026049810471) (lf 1144030862041055299) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716465226405969936) (lf 963864884700430380) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040943791) (lf 96768163627016) (lf 16040943791) (lf 16040943791)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 35737953542185) (lf 1144031961552699408) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810637) (lf 963880277863219272) (lf 1810637) (lf 1810637)) (node (lf 2023543) (lf 1044943972181000214) (lf 2023543) (lf 2023543))) (node (node (lf 1810573) (lf 16913031292) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 14362001472) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 16844505108) (lf 7449927751) (lf 7449927751)) (node (lf 14020088513050675347548) (lf 1062977067220303976) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999369) (lf 107214598307894) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 9297978760649094119464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 17181925432) (lf 68727060930605) (lf 68727060930605)) (lf 3195157)) (node (node (lf 131403384938639) (lf 1144046255204073539) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 918829987938271278) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 129749620293640) (lf 141303419363565) (lf 141303419363565)) (lf 3244369))) (node (node (node (lf 9597722763) (lf 131952334995472) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 963886874932985940) (lf 942181) (lf 942181)) (node (lf 140204444672183) (lf 936845490522816548) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274378863047984037892) (lf 107213658783784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 13690994764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 16844783638) (lf 1908841) (lf 1908841)) (node (lf 14093884496544365527102) (lf 1098987168514752568) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7181033515) (lf 131954482479168) (lf 7181033515) (lf 7181033515)) (node (lf 14027415695) (lf 7896125290236420390952) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091565) (lf 1130531063778312272) (lf 139104396091565) (lf 139104396091565)) (lf 3227943)) (node (node (lf 3691421747) (lf 14227767312) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 9150485879449511854132) (lf 14430134471) (lf 14430134471)) (node (lf 132506789224625) (lf 738668406630432782) (lf 132506789224625) (lf 132506789224625)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 16308936883) (lf 16912449552) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951430) (lf 954862083492184116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464107209818288) (lf 891790796242731022) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 909820592747806859) (lf 139648916504592) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1564843) (lf 112161729380396) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1144030862041153620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310421687) (lf 936838887815708708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 117661971955796) (lf 15503777927) (lf 15503777927)) (node (lf 57731139051561) (lf 138004682096662) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304358756543) (lf 1062977062656868408) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966988943) (lf 9371864816135868874792) (lf 14966988943) (lf 14966988943)) (node (lf 9298240007368016167116) (lf 140754334384208) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522857))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 98960341893136) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778315) (lf 9298122883533751631926) (lf 778315) (lf 778315)) (node (lf 68727597867109) (lf 1153049057485979662) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9961448974183116652550) (lf 13087719478) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091053) (lf 136351119769646) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 138001997414408) (lf 1876069) (lf 1876069)) (node (lf 66528306077753) (lf 96768163774502) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120682653817520134) (lf 819750800632234030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 1130533259983028262) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304291852528) (lf 1153055658179723332) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 130304007577765) (lf 1117004868713644108) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 810742497369554988) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 96766552817672) (lf 140203907735787) (lf 140203907735787)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 138546787123216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1144030862041055296) (lf 1810525) (lf 1810525)) (node (lf 136905641074869) (lf 936839987327189014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801122323) (lf 1335392) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028284) (lf 112162400469046) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 1130531059214909452) (lf 15906676901) (lf 15906676901)) (node (lf 1153058410315284712) (lf 130853695766584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8486322024707295297670) (lf 98962489376803) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 6715425583125804515368) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 17181311003) (lf 16040943787) (lf 16040943787)) (node (lf 3260681) (lf 1153056760912593012) (lf 3260681) (lf 3260681))) (node (node (lf 97318524510375) (lf 131948912312387) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757064) (lf 810743596881182766) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 11811618824) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3227975))) (node (node (node (lf 22541129293831) (lf 1597456) (lf 22541129293831) (lf 22541129293831)) (node (lf 11511308769138242404392) (lf 95668786282536) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8523604055) (lf 9298276015816687157320) (lf 8523604055) (lf 8523604055)) (node (lf 69827109511223) (lf 140750776483862) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 319523) (lf 878297596123529256) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 17046683712) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 138001863180308) (lf 16040927463) (lf 16040927463)) (node (lf 141304224719085) (lf 1108015262517346412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104984289447) (lf 1135007172595253302) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323589) (lf 92365419708456) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 1130534361507938372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211543)) (node (node (lf 8781505959783715618958) (lf 1144050657881211000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416787) (lf 7379517383576880857140) (lf 16443416787) (lf 16443416787)) (node (lf 141303419363537) (lf 936857579513495560) (lf 141303419363537) (lf 141303419363537)) (lf 3490135)))) (node (node (node (node (lf 548871) (lf 3359083) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 900812289282998288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711868617) (lf 1135006070466150452) (lf 16711868617) (lf 16711868617)) (node (lf 7986913395) (lf 1071934784021905422) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652990688889487364) (lf 11544059948) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2056363) (lf 131952938975276) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 1144046255204073568) (lf 1876163) (lf 1876163)) (node (lf 140204310192311) (lf 7674728330355460833316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 138552693194836) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130494776941264932) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099734106302) (lf 1108015258624950328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 963862685677174824) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 1130538761970434152) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522861))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134153036538020) (lf 1080962874132037648) (lf 134153036538020) (lf 134153036538020)) (node (lf 104576584825608356753915930) (lf 1144014369366736950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329300533) (lf 936838887815544852) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9346855575561) (lf 1597504) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592303) (lf 12080119860) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 138004682096648) (lf 7047258149) (lf 7047258149)) (node (lf 1693419988264484920) (lf 936839987327336486) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127005338443943) (lf 95668451147822) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 139654889193596) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 140754334040102) (lf 132506789159081) (lf 132506789159081)) (node (lf 3219847) (lf 9076861042636729712710) (lf 3219847) (lf 3219847))) (node (node (lf 6936768500368374268044) (lf 1144026468625399884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 94564442964012) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 747687700647411720) (lf 16175194343) (lf 16175194343)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220161190) (lf 954875276826345488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 1135043453861691456) (lf 6241820749) (lf 6241820749)) (node (lf 134705544077493) (lf 17181310998) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645083369476) (lf 16107044931) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 137998238924814) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1007723) (lf 1044942877501489220) (lf 1007723) (lf 1007723))) (node (node (lf 57727112241189) (lf 1116991674574110772) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 810740298346299432) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 138002668585016) (lf 62129722712141) (lf 62129722712141)) (lf 3162383)) (node (node (lf 131403519221927) (lf 138551552344160) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 819750796135940142) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 127555160834056) (lf 62129856913489) (lf 62129856913489)) (lf 3457353))) (node (node (node (lf 9740061023700435124228) (lf 107214463729680) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1007677) (lf 109962437656616) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 9298113888429124780108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975031351) (lf 1108015258624950294) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 900812289282998307) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 13422559304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 138004547862548) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345131196) (lf 140753864360052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127554691580068) (lf 109964249595968) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 7822320299542938452008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 1130517868967493702) (lf 132507057873069) (lf 132507057873069)) (lf 3178789)) (node (node (lf 132503030849705) (lf 11543085072) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 954862082686713908) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1062977062656868360) (lf 132507057856721) (lf 132507057856721)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 94562295316496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745097) (lf 7896107283534492270646) (lf 1745097) (lf 1745097)) (node (lf 16443662515) (lf 7674584203072756809742) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 11677491246) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 98967723868206) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 137998238859272) (lf 1892547) (lf 1892547)) (node (lf 9372063017957968232630) (lf 8781587017975575740452) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412490009117514285188) (lf 1080971124496269356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 136353804124246) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1130537657895387172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002361) (lf 140753863868472) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11068532865973856059404) (lf 954875276826345539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845455) (lf 1116985074618466344) (lf 16040845455) (lf 16040845455)) (node (lf 62129856929839) (lf 1130538762238869612) (lf 62129856929839) (lf 62129856929839)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508503) (lf 918834384642424848) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 1135017065582231616) (lf 2056413) (lf 2056413)) (node (lf 136905641320629) (lf 134148203675668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 13690830915) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1130481581190922252) (lf 7852564517) (lf 7852564517)) (node (lf 16712130805) (lf 1153049059096592422) (lf 16712130805) (lf 16712130805))) (node (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 7527046293573482151976) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 138001864065092) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 1153056758496673872) (lf 3350935) (lf 3350935))) (node (node (lf 8707709974640019669132) (lf 1117009263874179139) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 9298059827641410191404) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 1044925280483049480) (lf 16175194287) (lf 16175194287)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 35737953558569) (lf 1135019264605519888) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 8855355999663247949896) (lf 16980353237) (lf 16980353237)) (node (lf 9150688575524852891828) (lf 17180327958) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1252047976952643590) (lf 16644595832) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1630403) (lf 13422362688) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130531059349127182) (lf 7047274567) (lf 7047274567)) (node (lf 2056427) (lf 1044949474571255888) (lf 2056427) (lf 2056427))) (node (node (lf 31338833158153) (lf 954863182198366262) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 819747497601056808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 138005084799032) (lf 62129722662989) (lf 62129722662989)) (lf 3490065)) (node (node (lf 96218744414351) (lf 1117024657037197379) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 918829986595995694) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 107756703383560) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539277))) (node (node (node (lf 9740205152083120300038) (lf 116553870237712) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1007679) (lf 136350717116456) (lf 1007679) (lf 1007679)) (node (lf 193520556818512) (lf 1117004865827766348) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775538359) (lf 8560036937906308562980) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078338053) (lf 954870334661230632) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027664485213765386246) (lf 139651399532616) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 17181925396) (lf 16577781927) (lf 16577781927)) (node (lf 2089087) (lf 1044942872669356088) (lf 2089087) (lf 2089087))) (node (node (lf 3154485291) (lf 10939531328) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9298059825442386935848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949)) (lf 3326245)) (node (node (lf 131953275027624) (lf 524304) (lf 131953275027624) (lf 131953275027624)) (node (lf 12618104422856248672326) (lf 7527172400960118521908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507057660081) (lf 140749300662284) (lf 132507057660081) (lf 132507057660081)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 954858784151683088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 9298059833138968330294) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 1044931880103510030) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 137999849668616) (lf 1925283) (lf 1925283)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 1135014320024813612) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 16643981408) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1130511269750145062) (lf 132506789404841) (lf 132506789404841)) (node (lf 1157564759124410608) (lf 8560226106682844512324) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 130304007577771) (lf 112163273048140) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978771065159822) (lf 9372062974519473537064) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 140754334629998) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3277113))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855638) (lf 112155286831120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1117004865827602496) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 140753863868436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 139650796011694) (lf 138550545711156) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638241477) (lf 137998104985612) (lf 15638241477) (lf 15638241477)) (node (lf 141303956283625) (lf 108863462883384) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6715398561535624495238) (lf 918833290969448500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996939) (lf 6715398561528040243240) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 138004548419692) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 9076870070726705397868) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 117654187327555) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 9371909854331165917228) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 91263223513096) (lf 17114718439) (lf 17114718439)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023605) (lf 136347495694352) (lf 66524816023605) (lf 66524816023605)) (node (lf 2072797) (lf 9371909869724328706120) (lf 2072797) (lf 2072797)) (node (lf 69827109511283) (lf 1062958370958917654) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1810621) (lf 17046986878) (lf 1810621) (lf 1810621)) (node (lf 46734412161093) (lf 786496) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 137999715434516) (lf 7449927719) (lf 7449927719)) (node (lf 14020088513050675347516) (lf 1071984266475061352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10920724715757726105608) (lf 1080963977066709046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100344827939109294114897932) (lf 9371765736944066543656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1130512371275055172) (lf 62129722466349) (lf 62129722466349)) (lf 3277077)) (node (node (lf 7010555477762724118670) (lf 1144046259834699888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879364) (lf 963865984212058158) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 134148203675656) (lf 132507192107185) (lf 132507192107185)) (lf 3391829))) (node (node (node (lf 11476770955) (lf 131954482479120) (lf 11476770955) (lf 11476770955)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 9371909876321398472788) (lf 876647) (lf 876647)) (node (lf 136905775440087) (lf 1044931881579905060) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414891845003001860) (lf 1080971124227833896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 131955086458956) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 138001863180310) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358953199) (lf 140750776483896) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745468587) (lf 136350381572160) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 918826689403387944) (lf 14966988999) (lf 14966988999)) (node (lf 132507057627309) (lf 1130533262801600592) (lf 132507057627309) (lf 132507057627309)) (lf 3260711)) (node (node (lf 7717953587) (lf 14362001424) (lf 7717953587) (lf 7717953587)) (node (lf 16577650899) (lf 7822338320538517733428) (lf 16577650899) (lf 16577650899)) (node (lf 141303419117745) (lf 747675606019391502) (lf 141303419117745) (lf 141303419117745)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 17046683664) (lf 12282388627) (lf 12282388627)) (node (lf 14430150857) (lf 963869282746941492) (lf 14430150857) (lf 14430150857)) (node (lf 9445818464106941382832) (lf 936826793187524622) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1155085) (lf 139646432993296) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 116559775957036) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1080981565830070358) (lf 1892581) (lf 1892581)) (node (lf 135805995245751) (lf 1044925280483213348) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517145063557) (lf 810742501865848876) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 14227865684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 138005084798998) (lf 66528037642313) (lf 66528037642313)) (node (lf 140204310388959) (lf 1099005860212703288) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 16040730767) (lf 954855486422417448) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 1130533264412213352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391789))) (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 134153036538034) (lf 918833285130780688) (lf 134153036538034) (lf 134153036538034)) (node (lf 1007711) (lf 9371909859828724056118) (lf 1007711) (lf 1007711)) (node (lf 68727597867093) (lf 9076861011850404134926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 524323) (lf 11745222795) (lf 11745222795)) (node (lf 2072765) (lf 138550143057966) (lf 2072765) (lf 2072765)) (node (lf 7315726437) (lf 138002668584968) (lf 7315726437) (lf 7315726437)) (node (lf 1693419988264583272) (lf 936845490657034278) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811120685952352403462) (lf 95668450885678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 139654083887216) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 1130534359494672422) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304157634800) (lf 8560226107782356140102) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 103915728511117) (lf 1135019269370642508) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 9297969755648862617644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 140747017928712) (lf 16175194347) (lf 16175194347)) (lf 3375425))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 135252682399922) (lf 918844280247222288) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510321749) (lf 131948912312384) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461525) (lf 107763951239190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801122309) (lf 786499) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028280) (lf 116560447045686) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1130533258238197772) (lf 16443547845) (lf 16443547845)) (node (lf 1024123) (lf 134152230699064) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 98966986031156) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 7379508369780556333096) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 17181925552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293449)) (node (node (lf 97318524510351) (lf 131954482479200) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 819750793988456494) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 107763951239176) (lf 1974385) (lf 1974385)) (lf 3260743))) (node (node (node (lf 40133315338247) (lf 94568939094032) (lf 40133315338247) (lf 40133315338247)) (node (lf 516157) (lf 98967321215016) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 954875277631717452) (lf 1827031) (lf 1827031)) (node (lf 66528440148023) (lf 1044949469739221014) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351843) (lf 819747502097350696) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 138001997414420) (lf 16577798375) (lf 16577798375)) (node (lf 141304224719069) (lf 140753327489132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128104984289445) (lf 1144014371850010678) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 1116985074618204200) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1130537660042870852) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277079)) (node (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832804037) (lf 7896026217641687826484) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363505) (lf 140750776483848) (lf 141303419363505) (lf 141303419363505)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 918826688060915728) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 918834384642506806) (lf 1761481) (lf 1761481)) (node (lf 111830139851395719213236274) (lf 1098956382188781582) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 81000834017446539126980612) (lf 11543273516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004373065187498) (lf 136350985551916) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876131) (lf 1135043453861691488) (lf 1876131) (lf 1876131)) (node (lf 135805189939383) (lf 7674737337554715590692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229436549) (lf 954857684640227372) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 139652204838996) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 138000521789476) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099733975230) (lf 140753326932024) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11068316684945203691532) (lf 1144024264971190307) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040845511) (lf 9150548923247225389096) (lf 16040845511) (lf 16040845511)) (node (lf 9298240007367613317292) (lf 140754334580840) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359023))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 1116991671687872528) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 9150666024534118629430) (lf 1827037) (lf 1827037)) (node (lf 68727329169461) (lf 11811618836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 13422362691) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 138005084798984) (lf 7852630117) (lf 7852630117)) (node (lf 1693419988130267192) (lf 1044926379994841126) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 100616656707719) (lf 107214061436974) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 6715389554328785485864) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 11811618843) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293443) (lf 1153049061915164752) (lf 3293443) (lf 3293443))) (node (node (lf 8707709976289488486564) (lf 963886874261880899) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 1116987273641459756) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 96768029392904) (lf 132507192058031) (lf 132507192058031)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558581) (lf 112156629106704) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1144050653250650176) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618513108) (lf 108856349229078) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243039680132456452) (lf 16107724912) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455)) (node (lf 2072827) (lf 140750643134532) (lf 2072827) (lf 2072827))) (node (node (lf 31338833174537) (lf 1144013272338382900) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 7379517376979811090472) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 138004279394360) (lf 68726792478797) (lf 68726792478797)) (lf 3244303)) (node (node (lf 105015240155279) (lf 139648916504672) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309199059) (lf 9150404811357684154414) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 129754184122376) (lf 62129722695761) (lf 62129722695761)) (lf 3391821))) (node (node (node (lf 9740205138888510980100) (lf 10939269136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 516147) (lf 112161460944936) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 963882476886474828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 792724804888477732) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351717) (lf 900827139132686376) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 131954818023496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 138004682096660) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513900345000124) (lf 140753998577782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127555161366694) (lf 112161125400640) (lf 127555161366694) (lf 127555161366694)) (node (lf 8117504253868195217548) (lf 900812290893873192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 1130531063107223622) (lf 139104127639757) (lf 139104127639757)) (lf 3195173)) (node (node (lf 132503030833321) (lf 11677319184) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426781003799) (lf 98962489475124) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507057856689) (lf 140753058463752) (lf 132507057856689) (lf 132507057856689)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 1135001672419213328) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040021) (lf 900819987475267638) (lf 2040021) (lf 2040021)) (node (lf 16577880275) (lf 1153011674090078222) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 13087653934) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 100067235512366) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 16844488712) (lf 1892515) (lf 1892515)) (node (lf 9150697582724241866934) (lf 9002947946860493013028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526037914533249156) (lf 1116987276527599660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 138552827412566) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 140754334023716) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002353) (lf 140753998102584) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11068532865973856010252) (lf 954875284275494988) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1071978771065159878) (lf 1134999473396383784) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574823) (lf 140754334613612) (lf 69826572574823) (lf 69826572574823)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 65424633258023) (lf 100062001020944) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 954875276826345536) (lf 1827027) (lf 1827027)) (node (lf 139104664576213) (lf 17180327956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023080250851340) (lf 13691805772) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292335) (lf 12080382004) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 137998104690700) (lf 6778560549) (lf 6778560549)) (node (lf 141303956300009) (lf 9076861025044543668262) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 127005875364007) (lf 819754092724666420) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 774711501327269928) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 138001998282822) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3416479) (lf 9076861061328427384936) (lf 3416479) (lf 3416479))) (node (node (lf 8707709976289488437388) (lf 1135023667417153620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 918828888426643500) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 1062939679260966920) (lf 17114718443) (lf 17114718443)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 66524816023607) (lf 1117009263874179088) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810645) (lf 9298077857433082495048) (lf 1810645) (lf 1810645)) (node (lf 9298262528114529304756) (lf 891820483057057814) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044238822162438) (lf 16912769148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663171) (lf 13690830912) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1130533258372415502) (lf 7047274535) (lf 7047274535)) (node (lf 2072701) (lf 1107999869354557520) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999397) (lf 963877534855512118) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 8855256902879259574312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662957) (lf 138005219033144) (lf 62129722662957) (lf 62129722662957)) (lf 3522833)) (node (node (lf 131403384971431) (lf 1135039055815114819) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1116988373153087534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792527921232) (lf 108856349229064) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3178833))) (node (node (node (lf 9740205152083120300036) (lf 116561319460880) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 417835) (lf 138549740404776) (lf 417835) (lf 417835)) (node (lf 193520556802128) (lf 1144026463994642508) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204444672231) (lf 1153012775078117412) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 116561923440716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 137999849668630) (lf 15503777959) (lf 15503777959)) (node (lf 14093884496544902529086) (lf 1098986069003108408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3020251147) (lf 13087014976) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898083468) (lf 9371846801737359360040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 1130538759688732742) (lf 132507057823917) (lf 132507057823917)) (lf 3162407)) (node (node (lf 131953275011240) (lf 13422362640) (lf 131953275011240) (lf 131953275011240)) (node (lf 12617996332616565440534) (lf 7896107282434980642868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419314385) (lf 140746884055052) (lf 141303419314385) (lf 141303419314385)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 1116988373152940048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 9371846809433940754486) (lf 761931) (lf 761931)) (node (lf 68727597867123) (lf 140749300678670) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 25839664226315) (lf 13087703092) (lf 25839664226315) (lf 25839664226315)) (node (lf 1548469) (lf 117659421818926) (lf 1548469) (lf 1548469)) (node (lf 1990851) (lf 16845766664) (lf 1990851) (lf 1990851)) (node (lf 66528440393833) (lf 1153049058962374692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88858040197222780681601030) (lf 1144021519279570988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532530700077023300) (lf 16912449632) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157564759124410608) (lf 1153035866970128452) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 95119232770189) (lf 1080976071694614604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065127054) (lf 9372080988917983051816) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13503584177088541573166) (lf 1130538762775740532) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309881))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 116553870213136) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1135019264605519936) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 891802890870751254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702584) (lf 139650057355316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1130511268005314572) (lf 15638241445) (lf 15638241445)) (node (lf 17249018101) (lf 114361021104184) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486322024707362447522) (lf 918833285130903604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679563) (lf 783718698434543656) (lf 1679563) (lf 1679563)) (node (lf 7449960523) (lf 138004682637422) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 9076897092324469669996) (lf 3547567) (lf 3547567))) (node (node (lf 11142112669538808283150) (lf 1117010366271782998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16174948557) (lf 1080958476085887020) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452463) (lf 891803990382395400) (lf 140203773452463) (lf 140203773452463)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 131952334995523) (lf 13355835527) (lf 13355835527)) (node (lf 66524279119913) (lf 1117024657037197328) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 1080973869248675912) (lf 1826911) (lf 1826911)) (node (lf 66528440377399) (lf 1071965570347876374) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14765490316) (lf 17046683715) (lf 14765490316) (lf 14765490316)) (node (lf 46734412128261) (lf 16107044928) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 137999849668628) (lf 7986798663) (lf 7986798663)) (node (lf 14020088513050675216444) (lf 1099005864239333480) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10920940896786378424328) (lf 1080963973643788342) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912724082885) (lf 900812289283194920) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 1130517868833275972) (lf 68726792429613) (lf 68726792429613)) (lf 3293461)) (node (node (lf 8781505959783715651750) (lf 1135043458626453624) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 1080959575597514798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363561) (lf 17180327944) (lf 141303419363561) (lf 141303419363561)) (lf 3424597))) (node (node (node (lf 13624254603) (lf 136350381572112) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 1080980466318442580) (lf 942183) (lf 942183)) (node (lf 136905775440055) (lf 1098975077108449316) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 136353133035596) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 138001997414422) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358953151) (lf 1044949469739221048) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15772000427) (lf 138549404860480) (lf 15772000427) (lf 15772000427)) (node (lf 16040730823) (lf 8855355982071061905448) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605)) (lf 3309863)) (node (node (lf 7717969971) (lf 786448) (lf 7717969971) (lf 7717969971)) (node (lf 14967038151) (lf 918833286473154612) (lf 14967038151) (lf 14967038151)) (node (lf 9445818464107210014928) (lf 96766552883214) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3309923))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 16308953267) (lf 819747494782369808) (lf 16308953267) (lf 16308953267)) (node (lf 16711868629) (lf 1080962874132398132) (lf 16711868629) (lf 16711868629)) (node (lf 9445818463007429755056) (lf 1044913185855029262) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 24740152582155) (lf 11275624488) (lf 24740152582155) (lf 24740152582155)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1117024657037197408) (lf 1925349) (lf 1925349)) (node (lf 140204310323415) (lf 1062939679261130788) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229469349) (lf 94568939257900) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 131955623329876) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 138005219033110) (lf 66528037642281) (lf 66528037642281)) (node (lf 140204310388927) (lf 140753058463800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59926403964965) (lf 109964249792584) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040681671) (lf 8855392010868080934952) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 1130534363923857512) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457325))) (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 134152566751396) (lf 954862082686615568) (lf 134152566751396) (lf 134152566751396)) (node (lf 778267) (lf 1080963973644025910) (lf 778267) (lf 778267)) (node (lf 68727597867061) (lf 1153055654555844622) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 1335360) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 138004279394312) (lf 7852597349) (lf 7852597349)) (node (lf 13872496543863466164280) (lf 1044931881714122790) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100617059377319) (lf 900815587817930787) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 138555109113976) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 1130537658029604902) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 1153035867104346182) (lf 3187075) (lf 3187075))) (node (node (lf 130304007577741) (lf 1144026466477916236) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388905489) (lf 819749694476828716) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 91262015422472) (lf 132507192090799) (lf 132507192090799)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 135252212596902) (lf 109957605818384) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510321741) (lf 136347495694400) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461493) (lf 108863462883350) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243022085866012676) (lf 1597536) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 175926223011896) (lf 117659958689846) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547813) (lf 1130537656284774412) (lf 16443547813) (lf 16443547813)) (node (lf 1040507) (lf 17181311032) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174565) (lf 98962489499700) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 7527082322370501181480) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 138001863180344) (lf 1941613) (lf 1941613)) (lf 3326217)) (node (node (lf 105015240155303) (lf 136350381572192) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 7379517380278345973806) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 108863462883336) (lf 62129856946281) (lf 62129856946281)) (lf 3293511))) (node (node (node (lf 40133315338245) (lf 94562496643088) (lf 40133315338245) (lf 40133315338245)) (node (lf 499755) (lf 100066832859176) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 8855392030659290234956) (lf 17114587351) (lf 17114587351)) (node (lf 69826975260727) (lf 140751447654422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368227) (lf 92369916002344) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 138002668584980) (lf 15638257863) (lf 15638257863)) (node (lf 141304224653533) (lf 140753461706862) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 96768366002340) (lf 1144021519950659638) (lf 96768366002340) (lf 96768366002340)) (node (lf 130306155323533) (lf 1134999473396121640) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 1130538759554515012) (lf 139104396091627) (lf 139104396091627)) (lf 3293463)) (node (node (lf 97318524526761) (lf 1144052856904466556) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416773) (lf 819754094670823476) (lf 16443416773) (lf 16443416773)) (node (lf 132507191877809) (lf 1044949469739221000) (lf 132507191877809) (lf 132507191877809)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 92365419511824) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040023) (lf 100062001102902) (lf 2040023) (lf 2040023)) (node (lf 16577896691) (lf 1107963581577740302) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 13087637548) (lf 11610988683) (lf 11610988683)) (node (lf 4362575925) (lf 138550008840236) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1144052852273938528) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968363734) (lf 8560226089090658467876) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6641602578041397330052) (lf 94568939520044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 14362083414) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 137999715598372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9445881521099197104318) (lf 1099009158747635768) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11068532865973856059428) (lf 1144024264971190339) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14966907023) (lf 9371909852132142661672) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 1130534364192292972) (lf 1957999) (lf 1957999)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 1135006070465789968) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 918844280247222336) (lf 1810643) (lf 1810643)) (node (lf 112434528969722038816768052) (lf 127555160834068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898505) (lf 13423370312) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 138005219033096) (lf 7315693637) (lf 7315693637)) (node (lf 141303956300021) (lf 140748628885542) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005875314855) (lf 1116999921649516590) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 774711499179786280) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 11812167736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3318163) (lf 9076861048134287851600) (lf 3318163) (lf 3318163))) (node (node (lf 8707655931444491223180) (lf 116554675683395) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 1144008871808335916) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 90163711868936) (lf 17114734831) (lf 17114734831)) (lf 3522881))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 31339772813353) (lf 1080976068271767568) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369933) (lf 1144052852273938496) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 114354578456598) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832446984211) (lf 16644333688) (lf 47832446984211) (lf 47832446984211)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 138000521609230) (lf 7449944167) (lf 7449944167)) (node (lf 2089211) (lf 1044943977013116998) (lf 2089211) (lf 2089211))) (node (node (lf 57728185999399) (lf 100066497396790) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 7822239234749645635624) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 138004547862584) (lf 68726792478765) (lf 68726792478765)) (lf 3408145)) (node (node (lf 131404458762415) (lf 139646433230915) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 9371765740242601426990) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171752) (lf 130853695766536) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 109964249595920) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 516139) (lf 117659019165736) (lf 516139) (lf 516139)) (node (lf 193520556818524) (lf 9371909871923351961676) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672243) (lf 747687701855387684) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078370853) (lf 918826688060915747) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 136352864600136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 138005084798996) (lf 16040911015) (lf 16040911015)) (node (lf 9445872513899808129212) (lf 891820483057057848) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127555161366692) (lf 112163272884288) (lf 127555161366692) (lf 127555161366692)) (node (lf 8707800064226900869260) (lf 8855337967672552390696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1130533262130511942) (lf 139104127639725) (lf 139104127639725)) (lf 3260709)) (node (node (lf 97318457409704) (lf 12080021520) (lf 97318457409704) (lf 97318457409704)) (node (lf 65427317907479) (lf 1116991671687970868) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419347153) (lf 1108015258624950280) (lf 141303419347153) (lf 141303419347153)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 819750793317302288) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040009) (lf 8855337975369133785142) (lf 2040009) (lf 2040009)) (node (lf 16577880243) (lf 1153012773601722382) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 12080021539) (lf 13758734477) (lf 13758734477)) (node (lf 8389107765) (lf 11677466670) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 16844505096) (lf 1990891) (lf 1990891)) (node (lf 9372063017957162926262) (lf 9076734923155465437220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412526040113556504708) (lf 1116987273641484332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 139652339056726) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 138000521805862) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358969585) (lf 7674737355146901635140) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 97318390292645) (lf 112161125564492) (lf 97318390292645) (lf 97318390292645)) (node (lf 999913480043151502) (lf 1144006672785342504) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856897071) (lf 1130537662861443182) (lf 62129856897071) (lf 62129856897071)) (lf 3178809))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 1116992771199516688) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 112156629106752) (lf 1827019) (lf 1827019)) (node (lf 139104664576181) (lf 140751447654420) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250851336) (lf 14228414548) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 17114325175) (lf 131953475846196) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1130494775330652172) (lf 15906709733) (lf 15906709733)) (node (lf 17249018103) (lf 1153055656166457382) (lf 17249018103) (lf 17249018103))) (node (node (lf 127005338427527) (lf 98966985769012) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 9150359772062875484200) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 138002669371472) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3449251) (lf 1153055660595642472) (lf 3449251) (lf 3449251))) (node (node (lf 1433647) (lf 1144030864524427348) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755400) (lf 954857685445673004) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 140748494503944) (lf 140203773485231) (lf 140203773485231)) (lf 3227973))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 66524279136297) (lf 1135023662652096528) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 9371864833728054919240) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040562678857908) (lf 936857579513495574) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1548429) (lf 16912449603) (lf 1548429) (lf 1548429)) (node (lf 1728707) (lf 14227767360) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 140754333843470) (lf 7986864231) (lf 7986864231)) (node (lf 68727329366077) (lf 140751448440912) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112224777) (lf 100066497658934) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 9150404808059149271080) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 17180327963) (lf 68727060930637) (lf 68727060930637)) (lf 3178773)) (node (node (lf 131403384971407) (lf 1144046257687216240) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 1135002771931004974) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 127550328602632) (lf 132507192107241) (lf 132507192107241)) (lf 3211601))) (node (node (node (lf 1006739467) (lf 10939531280) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558540946620442) (lf 139649252048936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 9150666036628746534988) (lf 843877) (lf 843877)) (node (lf 140204444672215) (lf 96768029556772) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88253503491431971867082756) (lf 92369916264488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 16845766678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544902398014) (lf 140750642249784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7181017131) (lf 131952334995520) (lf 7181017131) (lf 7181017131)) (node (lf 14027415751) (lf 7822338313941447966760) (lf 14027415751) (lf 14027415751)) (node (lf 139104396091597) (lf 140754334302278) (lf 139104396091597) (lf 139104396091597)) (lf 3211559)) (node (node (lf 1466419) (lf 13690830864) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 900818887963639860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314353) (lf 9076861010750892507148) (lf 141303419314353) (lf 141303419314353)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 134702322573477) (lf 1135002771930857488) (lf 134702322573477) (lf 134702322573477)) (node (lf 761883) (lf 918834385984782390) (lf 761883) (lf 761883)) (node (lf 66528306159701) (lf 140747018272782) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 25839664226311) (lf 12215148598) (lf 25839664226311) (lf 25839664226311)) (node (lf 16980091061) (lf 11677728814) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 16844783624) (lf 1990819) (lf 1990819)) (node (lf 66528440393785) (lf 9076861023945032040484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120685952419553314) (lf 810743601377476654) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532530700077006856) (lf 17046683744) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915945) (lf 1130517866820010022) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304291885304) (lf 1153049061109858372) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 130303739125901) (lf 1080976068271767619) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770662473870) (lf 783720897457799212) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541540398) (lf 140754334679156) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 6442975248) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1117009263874179136) (lf 2056395) (lf 2056395)) (node (lf 139104933028021) (lf 936838887815544854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (node (lf 1441187619047702584) (lf 12214337590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1130512367516958732) (lf 16443613413) (lf 16443613413)) (node (lf 16712114409) (lf 127555160834104) (lf 16712114409) (lf 16712114409))) (node (node (lf 8486285992611741450374) (lf 918841538447507508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 7379481348182792060968) (lf 15772262603) (lf 15772262603)) (node (lf 109412288176133265261412394) (lf 138005085290612) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178761) (lf 1153056760375722092) (lf 3178761) (lf 3178761))) (node (node (lf 11142328850567594852390) (lf 1144031964036055126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174948553) (lf 1116987273641721900) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 1044926379994693640) (lf 16040911023) (lf 16040911023)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 1335312) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023593) (lf 1135043453861691408) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338135) (lf 1117002666804510792) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511271) (lf 1098987168514752534) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1335331) (lf 17047249022) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 16643981376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 16845766676) (lf 7986798631) (lf 7986798631)) (node (lf 14020088513050138345532) (lf 1108013063494090856) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318121824421) (lf 1116992774085738550) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 918826688061112360) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130531062973005892) (lf 68726792233005) (lf 68726792233005)) (lf 3326229)) (node (node (lf 8781442908838841073806) (lf 1144050655733727352) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509879316) (lf 1116988373153349678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074449) (lf 936856480001851400) (lf 132507192074449) (lf 132507192074449)) (lf 3473749))) (node (node (node (lf 11476787339) (lf 136347495456784) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 11543248940) (lf 2056381) (lf 2056381)) (node (lf 876611) (lf 1117009263874277460) (lf 876611) (lf 876611)) (node (lf 136905775308983) (lf 140749300858916) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 138552156323916) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 138004279394326) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304358887647) (lf 1098992666072973368) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745452171) (lf 138551552344128) (lf 11745452171) (lf 11745452171)) (node (lf 14027382927) (lf 9150503887250951602216) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573)) (lf 3326247)) (node (node (lf 12282405043) (lf 16107044880) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 8855355988668131672116) (lf 16577650887) (lf 16577650887)) (node (lf 9445818464107210014896) (lf 78069083848718) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p33275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16262c684870b113f7e362844f0112382c2af81931fbb212c3c3c8210f0d3f6e3138629188102061ce8395010202a23c5c7b10f153f6626985129faf05cc0e04fd58992045a7e9c60f0c9d3f4630784c50c9d3f3e15a82409f9b1e8c4044fcb80f202a241dc07901311a5e36786cd0e3d1a4e34984910d2d050e07384f302851e5641d87949f930f3430c4f4d809a3d327e3c23102453f1600f84a09f8713847e0c2cb05e93efe165805905ed20b640a882c9f7b07fc1464fbb81ce13bc2504a2f90b61cfa513cfbb145e18945134fbb8c4e18a452b4fab90861d027c4c85b10013d3616582f500de39963df88410e7d398e18d830f194539866a9821319dd397e1ed88490fbb20ec3ee4e5d8b8202a41cb4e5b89421b4430a84409cb3138c298484585560afa39ac8450e6a1fb4237483990921aa439bc7371071395e22486d885bf0b2416f4e5590821efa07cc0e101f11b6e36286da8db31b1436c4e4f8d8a0a5c36d46118da21842726c2c909520c5416f46118c2211023cbc213095600e407d477584c21dd442087969c9305ec03f80a89c8f1924376441d883a11ba721c45105c60db271ec6cf08ce1a2c3864e2985563eaa707c6450c6a1282705c2990abe1b7a704c2930892117c703c471083b0b0c1adc7f30fea1eb21abc357083a0d6a702c44508d5380e36684530c7a1bc26ffc44f0aae3d32377c4570ddd37f61a186d308d216d438782830a8937ee36686ed0dde183c25f84a08e571d04394c00f0e561ca21afc07d06be02626fcc4710df2332e7a487ea8edb0ae4388475d89760b9a0c5c4bd02c214ca004c4ab01f1001e0588049009a011c0038e571c0600241c28e5c80130124003804d008a012c7208e47008e380c0e48fb71cb2039c0588e5700ca0214004869b1c9a1a8c350818b1cbe398c73085fb0e4a1c8c27983c30dc6050c1bc868b1efa0f9c20c418b8d3601240268045009639040238e0303923edc72c86a31cbe398c19685fb0e4a395436a86e31cb60d4429d85c71f1100260248007009a01140258e411c8e011c70181c91f6e396426780b11cae00240c58e628e670adc385418b8bf607ca004c049000e0134022804b1c82391c0238e0303923edc72c80b11cae018c03280090002057c71e84ab0a26200c395876d01f206140c581f10be6396a003c0b100c601240258047008a1ccc7248e431c0a039c27a8fb7027e39940af8e3f1c9e12ac7148009000e000410980fb0ee2031c397c72f0eb91cce024804b008e37ec3998049008e0dfc1be8e0a8e6713d40248047008a37f43998fb719960dfc6ff4ccb9bfa011407384f50e6604fc0af8fb700c601940248047001200041bf8e071bf2133c255851310061cac3b680f9030a062c0f885f31c111cce6fe84f50092011c02281c90e661a6c66581271f7237fe7038e0f1bfd3ee62fc83290a6d383e16986a11c1e0c9c706c3ff0609332e34d84f501ce05040b18e071c1a37fa399cdfd039213d40318065008a1ccc09382d3064e0c142078b708e6737f427a80e700c601940248047008a332c0a0816302be381c3998df89f6f039c2748163027d074e03f81d3015111e633684790a253ed6103828c9f6707fc1214fab85260b0a3cccf7b0f313e9610b8e949c0306140f847118d9e1c423cdc8150f35332e1698049009a011c02280e709ea3e640a08e0106420c141bb837f06f63e9466581eb1f5639161fc84409c0338047224fb185a20394021802a9f5f11442204fad90861d627d5c36107853ea6264804305d51eee3f487ba9bf70dfc6fd4f7b90861db2706c6a10d46383c706860f0ee70ffc34a4733899e12a400480011ef6144c044880901f2071e39987728387071c0e1828c9c0b38140e48e429f4f13b427a81dc9f470dfc7d14dfd8092011c6fe8049009a391a7d2ce471bfb0dfc6fe4fa386fa0782700c1c91c013e8607381429f3f05ec0f04f9d9f0611c27cdc6cf08d217043874f9981ce13d40a14f978a8e063a7bdc4cf1ef51d6e3ad80ca9f2b12a425785d49f2720543ad4f898016000425782df1f121582408c83310213e46307864c9f1f1b343774f8d90861ed27c5c4f502813e2640888330f6d3e1e3f587e190a61f827c2c7ed0f0b211c3c24f839e961fb23f1c7f50fc53e0638a871718953dfe3dd87e90ee13df622b83728e171b3c3854f7b8016000425482df0a263de63da884310052f4615682b317a13dde31382970db93dd628380ef1cf53dce2a085849037206c2e847918f2220ec424485182f6077229cc4850d2114de29b84850a71207e275869090372144429881a8e731ce440f4f7184963dbe14381e49edb03a4075828c9ed705ec0d84f69813607927b3c6cd054616043784f658a0e174a11dc2a904751d4e7a982be8e77026c3d680b50e761d4a7b1c0ff053606aa5d9c29305222eca7b0c7a70f1f211c3c74f5f85aa0b5c2204f5d878e0f7a1fbc3c707ed207640e85d49eb715640c94f5983fe3d5e0bd829b05193d56362825b0c4e0afc36d8f539e961e9a7a8c0ff03e508ee0fc823a90b721043ba47f9810a02d23d7c85b057e1cf639e87ae8e4f1c9c3fc84828f1b214c3c64f4f820a05aa7a6c5d10dbe207640e8f4b908e21127a4c85310a13d1e14d81ac88eb0b0c163c85110a61e92162c2c704ca0b12239c475083611ca7a2c3430729) (ReplayFast.packedGroup 6 0x1d3402e806309723a542448e97200a38aa244ce8f096e3a442448e831c7e08fc738822f1c260534025839d09ce0ffc34786f3204e038c26d81bb0a76048c3ad85a080c73a0c6d8839d0e9a38fc11f8e71045e0174709814d0096038c74784e700c60c1c29a852f02ce17142f085ed1d263a4426d81bb0a7620c4091474d847e39c47418db11d1e0e7427382d300c60c1c18283eb205a1d3474a8fa51c1a3a5a7d2c14d0096137c34f903e8e9b0e7403183071d1e139c11f84b90a6a14bc3a681669bf311846fc423f9f4a36c4747839d00be3a0c2738063060e0b4c18283eb1c1a3a5c71f8233009239e411f8163203e40e429b8ff31d263a2c2f68e9505923a44305869f001b135c0065005842e1a7c3ba480f9086203a3acc33d08810e767d2875887330e6421b839c9f4b40d47474775829a08c43ba80749083028c3a5c8410e951d663ac8db09063166c3adc77f0f4620623acce8d106239c471f8e8f00c60c347458e83029a408c270805920a21ddc42187590eb638ac7f280bd07d60fc474b84e520163e94063482f8efe18bc3d1882e9fd311a47af48319d1e13a403183071cf2058c29a84bb1d160c346d8479f90a61e7c13b400d8a7619b4418883710861e8c3fd87690906003406a475f84660f9c3ad8e950ebe182c34f87a3106e19b23adc3d707ce38ac74a80bd200d018e74780630eb6017c7388db1008a3a0c7f4814d20461ae40388e970e8a405403a4fe99ce23a0c71f8e791fd2137c26d8e971d261784273832b07fe14bc24490050d1d3fa60a6822f01c63fa4091475b80c61d6c747505b853608a2815c60f0d1d2fd623b8fc08f8b1d1c3d187c905e51d6e6d88e8d1c7e2fd4741804520460cc420b840d08263a2c81590231d060b2c02284e91c5602f43ad8e9707e208cc3e2475b9c563a0c82d900b0f723a5440a821707b21d6a82dce2b20163a5425883d905c1402e25c860f0ca6193434a81ff053e08825face3f1b623a348058e83008a408c5fa902b9ce205340388a2f20a12fd674184e91fe63a5473c8e2b044e085c81586b9081e3a5c1f88bf4a017051471f8db11d06011481180710e8a1fa43be900b20a308bc814406380c636c27c5c0e71f1540fe03a860b0cda40fc3bf47c38cfe091a176c2d105d91ed627285308ec31ed442180590f850bd6420876080c73a3c03182f4847f139c2518163047e40e48285059845e048a825c2d10082412a828d0511d21415e0db859aa0a312bc7455045867a0e6a031d03500c501d60718074a06f01348244fe9a0463fa2816c22f1c7d408629d856480c7408481b902100c6051473c902d065640aa816d01f1d2613a40738145027e06dc746902d208a13648288e90a0434084025804720ae39c2815c74d0a6d4086811902120563a3282bce7920aa384a815d02b00e141560e48fb6a043408c8105053859608dc7fb9029209b40543e35021a0423a5c02687bf209941463e3853b0fd2205c2d0859b0de617143918e98a09f0134038504d89ba3f02825c36905d54086810904aa08f11942205021a08e39c402590212091405e7e187bfa02e1efa823d04720973a34706c2d309ca0cac7065047809a411c824d02300e1411e02687470f461f2473c9045a03e3a4c821c4d91f81410633784a0a04b184c146423f82c617b4298423d847a08fc146500ba01639c217ace8f05ea409281fc7a3106d40f642187fb090540ee3718724a05b12dc0a2902c8283039c0a042f5a06a0bd281cc4e7064a12ec29a42f585ea051419585370e9a39e281bce71029a3a0a001c003014540d63608e9885eb0bd474147c38f823f0a3a6c5f71d310bd6746804d059605140a68e711cf2039c274813f203e07240db8e931c26136417a87bf0f862104419873f0e9a028c001806c9f8f038c025807589be3f1a039c073000201d2819c2c9006a0b82818ce95042e38aa816c5310bd23a62812ce8f205a4092817c18105193eae7d587b4a05b38fc024807320571cfc420876109ce0b4c195830507fe3a5c71f902b04663a0a815c4e705a60cac1828e3f00920fac06a80bd1c55409674690251d1d40a607184e10245409e8028e92a04b408c8128e9709ba3d32812c6b9204a13647498e990df6177439150259e9a408e0188e2aa0431d1c3d187c91f85407e0e58fb69ff73fec3bf501d845e1a8c10b87751fcd406e0088021098a0f9c1765019a01201c280bc8410e7e01c20d2c1a503320a3280ac7e90ef9404e2528512a023144c807cfc1201b3954400500b82c639e2804c7470f461f247e05007842e032a802c6fb1d310bce16582f28c1313440ac866d04c218241068652a007183c26284a08f8b3fdc3e280d4a003012406a800500e13ffe01a80709ffb08dc7f34ffb8f4620242874ff9860e0c8c28984a91d151f163b287c49fef13741f882f69feb3f64026880700e209263f48744848f091c14082489fe712e435f85348f2f03843cb4ff18c9a080c2c64fe781c63f9a7f7c0e30462053c0918f890a293fb6419874c9fd7038c0a681211fd328bc0384fe789aa01540914fe581c602f4117812301aa1dec3b2c8150ec908ae0828227845609ec1134f8b80be3e2a7f1c4690b5e1c227cdc2b91f352e96149828f05222e927f0c433085a0adc38646578cf21cca087c0e5007e043a328c33d072d163632b84890ca1)) (q (ReplayFast.packedGroup 6 0x3e64732806ca0e300ec10980faa0df01541178808a0db131c08a506b83fe0ad4122506985363daa833c4bd022541961e59046838f1ef40e380faa0c73cbc79084bb0c11418627484bd20bf050409f81151c26044a82ec4c9022941662648112a0ab068408950538bca3cfa828cf930edd41361b283c2a0970c1c19183271e423cbc2e58fc286eb13540a8812086df0dbc2188374906312a44188fa883b307642778fa09c8f07647234fd59faa3ea25fac63109411f5601b834d0fa91cb6237872d0fd91f561dc87d70faa3e3472a8bf4a09307fc110504389e604fa81fc66d0fca20127acc2071eb140ee0c084a0a06f10d421d839aa023134c2549010a063150c03d8182a05b0d2c726502b867a0daa814c2b70519409e25285cd0a1936c602a8db09c7f12a471f44799f82172c23c479d8c1e1abc3ce501d894a1734288500b867a390a802c4a70d46144a7d4c0371f51400e25882e09fd71b047f54fab845e3eaa7fcc3b515d91ac627286b120553fde14382409feb0cf41b645178fb21eda28ac51708ee14527f7c4c1106d211e35088469fd717dc29b4fe78682020a7b8c2b51ee13f961a682de97eb2fd416f4fe38d7e0fa27efc3a916dd3f567bc8fc29f933f0c254803b10063e341704fc3895214427d5ce97209a3e227d4c34d1c991f263e48e969f4b149435c86bf0c3212827bbc43508760e5a3e4c7c90efe04827adc1cb1c8f13bc09f4853885a214a705c4f5060937fe273830490a710c41cb484789aa3fba421c04b1fd520d61898ff490671b146ff474589aa1d123bac04b0ee9209e14c8fde90431b4c220481585323d6a304c2d10c11202e1188fa48fff0b4480147fd80b2414a3fac2cb1fed1fce02c90508013038400447e98d8a382a3f3c6cd1c8d1b8636286e081fb038407e40f781c203da07dc0e101f508ee126823a824b038c092411d81c6047217bc2cb05ed04860718120823f038c08f46f58d8e1bd237bc6c70ded1ec63628f768dbb1b1436e42f985960be236fc6c50dbd1be636386f88f071ec43c147558f621d523e8c7f50fe51e8e3fa87d08e631e8c39847478f461d1a007c7e9001d1f1e3f487c68f9f20843e747cb90421f2a3c0c8210f011d4641087508e5b211c3964277908e09da3e6c8470f9914fe429853e8857214c215479390a61e4a3f2c81510691f6641987d88e93210c3a4460d904e183229fc80b0a7d120e3ff84828f431ff4241442b8fca10aa396c7e7085509de3d08276801f1cb400747318e62003a7ccc05320853e2602c90289ecf03947ea4f598da23f2274cc6cf1fc53a5e02c8fc28ddf1b34377479782aa1e5a3aec2d10eb9062e274818a83a7016c0e946198da218620c1c0e903051c2636787088e1b1b3c386470f8d9e1c3a09fc0e7027d04f6073813c822f039408b411581ca0452088c0e50221044e07281128277039c09d42e985a20ba2177c2d105dd151636985448ddb1b3437646eb8d9a1baa374c6cd0dd10c161698304841703ac10543d585ae0f52378c6cd0de10bae16882ea85cf0b44173475b88d21d6a74ac05b20a938f615b8e3c9d1f017c7cc4e8d85a23ea2745c4571ecd18261b282ea836b0a1c1418242824713540718609024506be0d7827d03693a0e218839a9cf316cc3004e718b8e143271fc4d10c123ff2715c4c12095384e15a8f588eff1e8c3bf4db1829e39e241bc33d06e11e7627590368ed33e24288476788ce1db23afc14f20391d160a786a100ea18267c4851288f3403428843ed8876100a031c0631b620fb40ac8e8287df06dc05143ed9b62384c7418db11c5600c423c830700c60c6474583131d1a1d1471f80bd07da0fac1ff8e9709a208cc3af80d50ed21d9c3d187e9106e1e74336860b1d2a131474c86bd0c110fb623c830700c636c41898e8d1d0638ac18c8e8b1c7e3a3c16884f9060a133427884f51d2e091c738816b046640147f28fab07da0fbc20a8b53169e11142368e9387b63a463f687db908e1f6a3a2c2d100c61a8c3508e951d2e406c1ff84f1060911e66d88063204e1d141f583ff1d2e38fc74186a10466402c268847885c30b2417047458e8a384c6d847459d061d148248db08e8b36c43a28e13809238fa404c0e302451d163a287e90efa1d1c3d18809204e0b4c0318e3f1d2239e4738805f09ea384c1828e9709a23fe273cc0e309aa4162709d02709e238fc74887450fd21e743a387a310120b4c73c806300be0c147fc84cf1d26072c7cc822d04c2384c81f90309d231d143f4877d0e8e1e8c40482d300c61a6c35186a11d2a3a5c74c84f1205a41741168e931fce133c738805f060a0c8c74584a90a2217142e3903b1d21409e8138e8ca0bb018c34d86a31d2a40fe74c860f206f1bec34750279b62013481387a30e8e40da81ac0ab00dd40b6031869b0d461a543078e94a04f1f24031902389a63f0280ac4d501c6048c3bf87a308f3202441b8478a0171e8c3a387692001401e01880709f9b02940154fab9d060b4c0318e3f1d1e0c1427884f51d2e091c350823316ad3a3e031805f203639c480e8e949c271adc74c4e0d89a6403a418cf791fb11fee3a38fcd0a211d6e2e0876c8e9b3eac03845a18efe120c3d187fe89130e3c2204003800601aa1cec59b0906204c42187fa847f01547f240639d1e40d411f8e711d0636c4025839d1d1e) (ReplayFast.packedGroup 6 0xc79a84ab1bde01241ae80cb1bee00bc79d84cf011a01bc3a0873f04923dec3a58807001214440c28ee30b8a0dfc7128077014606dc0f8435d80063cd4735835d1d3e12ac1f2435d9bde0c1c0018f3506363cbc1898f2b06323c846c984c91d1a010c1ae836105da0f841bd844087cb032c6fb80031e6a37bc18d8f2f06263cac517802f011a01240358def00063cd418c8f2106263cac18d8f2f060e032c6fb802f011a364c3a0873f1ef6216c07d8e451f6e0f9480cc37707f90f961b083e505ce13147f6ce3904323cf2722c0031e6a3cec6f7805f00ba39127dbcdef00063cd41898f2b06363cbc1838f3b1c160dfc722ceb520c238921fec3fd1c8928be6f7836581563eda065c0031e6a02346f78a2f060e0c6c18983191e5e3cac790804106ca414474682e90946131474f83d71e7a00cc71c8e6b043202f406580fa945f37bc51780491cd528be0018f35145e3a7c2558fed011a37bc03887411ef603ec78582131c7128be7f6808d1bde28bc712804700e228bc71290191dc528be01f8a2f1e560b4c072805d00f200ac05d8e391fda02346f7837f07123b8c0d0883b08b20dac7b3820d1cd6012403880c70e873e4c3a150199bde011c01f80031e6a3cec39f824910b6201c80c8eb520c306ec1ba50518642182280ccf3b00063cd4267808d0342057c08984a3098e3c2c28986a31e793fb67f28dee945f37bc5178fe5806238e223cc4cf08f128be0018f351bde013479d84cf145d000e0018ee2945f023480c460980821822420c16120c112261c48488865f0854197459f89721aec297459d8b3a11ec2cf432580d637ba001c08d1e76000c6fb832502ca058c74f8f0b1d6a136c71c8213210a37bc0178757018e02f473544b3896a0b7a1b7c4db005e02ac517432f896603ea192c32510810ca61868fc0864b0cbc74f8329060e37bc0018df7005e41440468f3b016201bc3a08f8d06de0c94790436f896a3f92197cdef000637dc017808d1fda0cbc26684e71e56414480c8dee865f12f41978f2f0bf214cc19783299e5e3fb46f780031bee00bc828808d1e760ca479584d920310cbe1978f211bde000c6fb808d07420dba197cfed097a000c6fb808d1e7637bc831832f1e5e02c45058325864a3cac838c4d91e990cbe2fc832f0a65418e7f680031bee02346f784cd09ce13a47958eb51e9a3cbc197907a9e9b00bc0588f4c9fdb0c1c4204fb9867e1512700c1ff04890dbe1b780b1069a2832001cdef1fda000c016803320e63a7a001cf0b00063fb42fc9051011a3cec6f78fb91d6a136c831873f00e20c1c7328f2b09ce0dfc2998e25097a06ec74f8e010241418e79d84db00064144046885b1caa04840dd8e2506fe3cac7328fc09f733c2c0018fed0bf241440468f3b1bde13a474a8e2520c601c439f87431caa1e6c7cc8f2b06523ee47c5818b0a661a6c1168e9f0972098410a8f3ca0c713a41838e650a6e062c2998f2b0d363a7c25184b91f163cf4116821501f61e663cc8260a0a337bc02580471d6a3a5471240cba0a2032a7f6cf3b02c63ad426d8def0096059474f80331e16000c2fc808d1c0204840dd8e2506fe3cac73290169c0337bc01987770efa3dec1248071060e3802732cdef20c60c340208f209c030f0c1b28f21096a41c471c4003811a3cec6f78f2f000605940b18e9f1e163ad401984db1c020c1c18b8f21008212ec1768e3907ae39ac05e821320de032c7c9877a9c033cec00181631d6a136c6f7804b02ca3a7c0198f0b011a42223bcce0101ed000e7978def00063ad474a8e25015e1de46f78e951c4a011c274808d1e763994790803500de1cfc72a8f991e560cac4204e65808212ec19882ed082a14d23bccdef060e0c5c1888f211e56010425d82ed2072017c83b4003811a3cec6f7804b09b6399471280af037604843bc877d1fda09240014e659e76136c6f7804b1e160234732907b21023cac1928f21006a4226038873f210b216c8378e6aa10302347d58e6aa0ff06dc421507b82323c2c735824720f308bc5a64e659bde0c1c18b83111e423cac02084bb05da399402e9077880e37fa7d8c4bb1e413cfe26d804b015e28be0dd806f145e0482420cfeb1e7d02366f7808d20ee3cd47d888411bee00fc83d4fb1802200540098def1dc63ec4790831720f217e47974fb19bde3ec483d5079860e05146f7830d1e56139c2998f0b097a054c74f48419dc641dc79a802d002237bc420907e9f6f0dfc71248419bde3a547db8e25036e011c03b80ab00da210439f5077a10a37ba046cf3b1bde41dc6fb808d210e41e474f8307028a37bc6c98f0b029a3b8c75a90610316017c2fc8f2b06223cba83cd0791bdd39966f790391f723c8418b8f2e811b37bc0178e651e5642047128047015601b43a0873f0e921d2c8438def015601dc023808d1d3e052475a8ee300be0fbc7db408d89ce37bc0178145097a044c0c2808d068e4224790834d1e5e0ca429985f91dc5422619282eaa10337bc84490811e69422602e81451bde054475a8ee30392420e27a813e9ccb37bc7328e252106421e79a908582b23c2a841cdef21033b8c74a907f9d6a41f60a68f0a9ccb00bc0558e64a0ef37bc83b907b9d3e41e60a98f0aa0c737bc1838311061a418a732c0471cc941de7859075828a37bc0ac8ee31e6a41ce0d090669ccb))) (q (q (ReplayFast.packedGroup 6 0x426e33b875a8fd3111c7ce87e8a13315dc1b55097824e091a84ac61107a9424e2d8908e97f31a2c1224be3a1262fe412a8be2a127096c1268c18a123163477541b5824e06d40ee483384b620ca847c2b90e1d423616386f6a1171e340de5089898e044a843c4f30279421622487b0a10305cc413507d87a6030283dc05b027541de7c58398a013097480450759d821b8c7624083868a020a839c0ed20c702140c650538986044a045c4bf0116161a828c44f0dbd413630a83d4a09739fc77281118986044281ac6790e191e463c8821aa03f106c36f501786b2108c235500981de063c801c27504353fb626384c30de10f8623083e09fcb05cc0c94fb78abe113c3704fb1854a3e3a7a6c44f0fd13cbe3c2878f1e5d3cf6094802a9e771c5c2d886569e6b16347894f2f832609d410e4f2b8c7e1bb23d0c1331f9d003e00787a09e4315d42b584a0945f118c5174f0b855a1bda771c3ad0ba13ad614b862d0db920f623587d110793a7e0ff8e9581fe0882735c5990df1399607f81669c8f07fc1124e459ea61b72720c7530db938e67a986de86df0dbc1a94e25827a3a3c2dd83989bef13bc09e4def8b620ae40ee805b03c136f622786dc9b533d2437c4da782923a9a6c9c73d107d28be33086f690b3141c2ea485781fe088a419c6290d51206e08d82388ff7016c01547798b321de23f1c3ad10651e662bc8f8e8ef3206c37c474b89d61a3a3a4c6110ca5177e14381ac8a87113431286dc890f1aa439b885687df19ac37b43e585620f8633186f686f713a409e43758fc621621b7c7a310990d862638110864b212c3e783588147028c192805900ae369a192c0a31b7a01546d440a38092012c0268e4080130cbc10a8798800737bc7f2800300120e447958def070a3cbc1888ee306c2002474a8eb5064a028c0018def0722405c7954325800600241928dee86c300240018def06c20c96026832486c3002400183251bde3f946f78f350626134c804836083b3016c0ec4365878e0f6a1b0c0a300e237ba003c00700e10d762ef8532864b0e44795413f87b2400a051c0090006051408e80a31d69047602d8e46814741f46f7408b892e194a03bc03f0225002671c8def1e16002475a814d00623894023811d08ee028c79780af00d61d0439f8f7b10b6048477181b7011607c40c2807701ee3a7a045d053000501de6f78e390062002475a8f0b029a389402380af00d61d043a48185034237dc03b808a8147047423b8e391bde3c2c0048eb5029a00c4712804706ba3b8c051807110861d040db87491ef607c40c280f706c23a7a07bc21301ed028e7718e3906ba04742518def1e16002475a814d006238940018307027e3cd427180a30a661d0439f81651ef6216c74f8365042606dc3bc413f860e128c25484ab094e3c8474f836f1e79047671c8def1e16002475a814d00623894023811d1e5e0d741928f3506ea01ac03880ab063237dc09f8f2086eb002475a83251e6a04747978ee31c720d746f78f0b0062389402387410e7e1d247bd885b0f2e0dd474f81b703e206141b0c1a11bee01dc055808a864b04747978ee31c720d746f78f0b00123ad40a680311c4a028c3a0873f1ef6216c1b081b706c9028e6f7804700060c9403880ab1bee3994051436580123ad46f7814d1c4a011c001812109c2028a1aec0030bce3b8a08ece391bde3c2c0048eb5029a00c47128047000602bc0358249100e04742e28ee30bc23cd426a831b0a210476771835d1e6a37bc71c803100123ad4785814d1c4a011c057806b0e7e216c3a08f7b06c206dc08e822f1cd50d860f981f102ca061407c8e9e86bb37bc71c803100123ad4785814d1c4a011c057806b0492201c39f885b0e823dec26a879706360dd44048e9f1dc6144c0db81f303e2094412a80ff144504fe196904c819713241b240a182c20452004c0091dc501b6264804305dd00260018e251bde002403685e1210d01ce2a1818280db000c0e584ef028a04fc02f80111bde421c79581451bde011c0658f0b02a63a7c83a8df7005e01dc055806d0e7e1d2c0504009800613bc71280731e6a407c0b185e100be3cac06580090e823dec1b0835d082e39621aecdef094612f425c835d1d3d0d8600184ef02c617846f7818b0a663a7c25184b906bb00cc7f680fa819737bc183830d1f6214ca039c0031c4a37bc039800906360c4c79780a386fa3caa004cdef008e00246fb80a31d3e00cc03840a39bde057c0d0803f022613247ff8f2080e7000c0e584ef1bde3894023873f1caa028c74f815f00e5028e3a08f7b1e161e5c71c408d892e121c3294073827e017c79583132045000e0018e6a801300bc0239034800f001c039400386ba37bc0658df7005e0234024807100123a7c6f7804906ba032c6fb8f3b00063cd4267808d0e8209247c6880706c23cbc7a680a31f523cac25184a71e423cf4021904b07ce0bb21b0c3611dc50dbe1f3836580860bb21b0c73f0e96395442d80091d3e37bc024835d019637dc0468f3b06c238947cc807701560dbc7958eb51c8a13d40af83ef027d0d8639f8e5506ba3cec0018f35099e0dfc7e08f2a801337bc024835d019637dc79d80031e6a133c04684ab01463cbc0048f2b201202341ae8def019637dc024802f00e1028e01784cf0162172c3fd806e801337bc0658df706ca) (ReplayFast.packedGroup 6 0x5cc8b651bb807e419a8d7c2ab235d46e68db8827058a31cc63287a71e9644ea8dbc293177e2ea45db82a90ea644ea8dac05b028146ce59a882716f546c682c8228a35f0aa45e54f9f85723e7a8d6c203051946ae2278996a3531e9c7a58413163644ec582512ba2561b728bad1750451469e0d0806d234b115406e50f385aa43ca7ccc8011caa3e628d1c04105dd466630a84a0a32f11a438451958b1e1c428c9c2e306d5460e14d845501ba069410184050d29402e2de84a081432c7c6058bed0526105c60480a10a8e460c8c98ba3104e2ff41e09195178638a43d387851e9642a42a180852016300a8cacbed232a213c39e82c504be468c5a5852b03d605b28cacbed052646528c9c547052615ec5fe844f0dbe213c39e91931c522f0a8c9c2b90b6207a442891a30589460e5f68c0b18121c941498f9b232d0cb634184a08143302c58f84171812464c5f68293232e0a4c0508ba3104e2ff41e091991696097c16291830f4d02862d882b9052607a40bd885123460b143d38f4b0a86300c050918f17f902860bd81e910a225144a4844f0dba186c15084551ed606b404987fb01420f3c300832d07d1468e12f825517ce049c5a551939816105c603872523262e8c2ac8ee523433e6c0f8519397da301c7cd8bc31c521e9c7a58293232545b62af916ca33f1c5c7cd5193a0a2464c5fe519d8cf21d6a8cdc2a90ea5460e7a58543180611648c151998b6214ac0f58600a32f2f0c71487a71e9646562a184131805390e1dd8e42a327116404b9191877620da8c7c2a1012e06c28c6c5b71f71462e2d881e90bfd209e1498f4d104e213c13791898e7a0b0a8c3c17d0a8946162959166a0ab00fc82a518385c640aa40ec557075a2074828518183fe4562828c55720a145fe0428836a2fb041c0b7513d83da44f28bdc58f037d45e61d08e78a2ef12848b78135048545d614381b2a2e706bc0d9817b03e545a630d864322d21b728b8c0ed032145be339867d094145b60448192a2d716942d584a0a2d31134641516783da459607f816ea2c711941cd5161853607a408585ad82f606b22d3c5a70b5a12823bcc2b30ef11f5618487d49bf31b1c6fc51198d7a446202cc30f00b143e626a90f888f30c3c23c4831861e20c27eac3151fa940461859010a2bf190c72350c1898a4302735c2b31cd53fbe19e8feea22f117c1fb4e71899e39c2830c4a7222d0ca6026832897f30adc5fc4857853a0892365c29b10ad03de01c80f68d93012c830453f8d9614fa306c6c90c190fbe0f3915e85630ac41f75141853e450289cc469227112ce01e84b29f63116c7d84eb5889a3ad209fc03b027d3ede14c8fb6814312f405047f580ae1fd27aac2931ea944862619120a0b3010c82c50af88b642ba705c05f1c153d9e0218f66a2bf0ae42de812b10a1457622383a908e1400e801818ca2b70a7c3248224a2b3049c7e743ef88c60fba8abc2910579430617384592181455627884010609454e230846e9fdf3fbc1b6515184021fea8a7c2210bd244fa8a6d09b22971c947cd514983fe0a6c7098f519ea2088211acf490df21bd421382350f3d451e12982c4a28b11bc8a1cccb0ded450631f86eaa27f0a1c13d80ff03591fee0ee81e100f21fea2efc29b0bbe088a89ec29b01fe177c42b513b8526150a89cc5bb0cea1c2289bc3a1016944d61d680b4a267016c0a15127a24e0e6a898c45901b944be2c086eea25b16d4250512b88860372894c3bd106d449e7e5805d072944962a38602a2470ae42d8870aa08319d48205121807e06a408b511f80be0c8c1ff8e0aa23b00cc25588349ce31294738511b88a20cf483251198dc61c6a88bc4d10d3a144a02cc05908f11da63b48120a22b0eec3285113845e048a888c63d0dd90d8e1b185829eff12d47bf510f848a3a3a3e4c0590f913dfe01e8f7e9f8b00847e24f7f85be3dfc07c47c989c21f22886d00f2009442e25482dea20f1a2c20143218642441a884cf9d0dbd441e1b18e8ca1ff00fc87f5105a1a20892829c04320a5440e345824aa20313d47c5805f21ba0c1287fc4c30352044a829c1a320a543f604d8396a1f7104c03650f9894a054428850f78a1a3de47d4508380be420a87ac7870f5541c61889070a1e70b4c1ca50f18b660772877c6310c3143b6072802a800f00bc00350eb8a823eea874c4c1065a0d8c17550e7866a260a872c15300e1438e247858aa1c308c45a150df86a20c6416f50dd87fe091286dc2d3073d1f9e229829f0fcd4366093816c8ae715a42b984a09f631c647d850d78e320a9422d90af1f1e18c486947958f2a1ea286ac2d105aa0daa869c5710ace1282868c6370c8e1282867c46107c2332c23750cd8cba187c35450cb8922121432950c983d6049c7e7816d050e17740ee43e185620f82863c33d21820daa862c473016a1d563aa87f6a18701a405c50c1898a0bb40cac09501b906460ca8267032142ce0f590b2a17f026c1cf50bd88ca0fb41cf50bb877a411278dc46115c5379e78d8de7061a3c9285cc309062e375285bc317062a37b285acf1d1bc20c6c78f50b3824e077a858c12d048d42be15286eca15b116c7d850ab9fe20882854c2911fc9429e2638116a14b04a40b350a3825a059a850c46506020e7a0f1c67708ce1c320efc1e30506077a84fc4f902dd427638b86771d31)) (q (ReplayFast.packedGroup 6 0x3747a58751010a44dc8ee51bd88d21c3a8c2c1bd11ee1b548c248f78e2e195a0dec8f7037a37fe04d846921762a244138af8837b1b5410686f3014223dc8d78293053a06f45d48dff058546e61108459236f03b483180dc9bff2f2c0b987a70f0a45b42348dff183d06f68d78293058606f490587ab0ea20a7414991b704aa47cc06e8085016a0e842348711224e0a0419e8345044200fc04c41bda35e0a4c0de82c29f2f021489841bd953e06f438b87a70f0a0a7414984690e1e0a0442b82210c82039407688c7151241040b98f971bf906f614e8293236e06f454f51b78f4e1e148de84691bff0ef419e8459236d06f68d786590f4a06f43d58751053a09548f980dd010a02d41d08469224e0cf41a291b3237202640088105028602042048dff02d523de47b91f524171c5c74c51f5953e0a4c47b920b23ea2b22905d1af058547d614d91af05261e9c7a591f90dbe1b742a3861b227a452442b91f505021c442338b1b0cca2c3a8f4c221182b089c89f861b0a8e1b6a47bcc150e2e19d433788f7013611a438790db05021c5c4618f211bfa12843ffc6410ffd23de60a920b0cde19d438b8659153e46bc149920d0f4a0af447c8ac905260af414d825311ee3c842348dfd0e1e128414091e8a41b29c40de8ac8a41714a48b341bd8f261e3408d8253037948266fe9040a40f03fc0b44c158daa083437980a1153e46bc14982c30f561e043d38f4b0cb20a6c8fc86df0dba151c30d8227227a03b48a491f516a63054614920580d2142c0ae51f590ae07dc3d28793047204648fa51f98886113c06e809715f147d63d38f4b0f4a1e4c14d82930d8a215c11381f723ea206c0d091a523f1480e0f6913e84eb07dc3cf41b984ea06e411c519da33a452a7e6c0a71f9948061008f56a3cf042411351d39d62399c1178f00a353386483d8ea29c4b07fc14e88570442131c8e181130eda00fc8e9455181da08820cdd07b1c4902860508b1f033615448f38417235e0a4c8d482c2a3ff2c6c12a8ac8a3fb10dc8c35149a3f645245c951fb84be094c61451f9972644ec5c241bd903609d40de51f79f96004441d51f59d8634b475181b90f3d47ce22c8455237147c632684551ebd47be14d91ed833a08828f5c29b0aea042c0d951e78526071c1df85af05861e9c7a591dd856e11a4879871103fe1b3c14e88571eda088430d84c70dba0cb42218343236f449c06e518585360adc0ff86cf10ae0a34110810b033a037422a864d0d060912845c2ab1c5205cc84587a4976f193411245518336028458f8551176e46fc149875b057216c48c282c30f4e3d2c1df91b7104e47642099182a3b311a419e845908020e528dbcba9177e095420991b6a0bf07a48b0905ea3a710b406e518583d205ec42884f3230a46d28a4c25516a5436630d86a8976f154458f80a10f6a11a43ad8a89104e2eda844c45123253dce2958f5183d643625dbc68303fe1b3c14e88570442131c8e1864d23ce266a5a0c29d10ae0374110809521111ed60ff82b90d9e3d5a2a8c19b233e2c7a0cdc29301422c7c8ec84170e4a066c8cb81c708d20b0c38787a7050209e415b8f4b0aa21ed47a881f08f6b0a4c77388570442186c26386db0a8e171c8e98ee101fe1ed22a8c293038e0b0c3d38f4b190e44ec2098c7c838f0aac54f419b8e4a0a4c36791dd0e0e13ac5db91af05861e9c7a58f7320a2066c0f881c723a5066e36787070e0a13ac7b98293235e0b0c3d38f4b05363db42a881f32292069414686cb02fa066c3078b40a30731cc89d8c648aa30a6c7b69149051a05f42a8860f044945262758203081a1a527b9c293235e0b0c3d38f4b190e309c89d825518fa3b1c8c181f0976f477438287070e4a1b3c3418b19229207c45db884f0e7a38a45d088270ab2071c7724bb7852641440e38ee50ab22efc89d8413176d071e18385891ee6128c26182e5096e071a8a4c1ff05363db4146817d229215425a0c61b20a21b74221844d1ebe4644250864b18c915462758293060e3b1c3ff8551109e1cf4714892d17be128412f84b922fa2d023ffc29b04491546828861b0ffe1b6c36e855108863d7c250810b0972071a8f4c10b04414776392829323ba46bc16187a71e9611a4386828105062c6482891e903e2474c7b984bf10ad47a614d8f5105360a4c8d782c30f4e3d2c42b861b04421b6c07f85471bee463c8ef51e788a23d7a8f2c29310ae478e30d86430db61b742a3844d231e31928efcc1f17b2477c5bd51e18c36190c36e844d18f92f765ee8c271722477e08d82531d45477615b91db88d21c328eccb1f22962c7c7cd86b70eb5475e143827d2075436e16a90daa3ab0a1c13e8224a3a73b947638559175209545df4ecd84061862488c2a90585243e48789110941071e73f8ec71d9a3b84259803d02aa071a8e8cc71104e2ef28e7c6df2313462442751cd8c82089a3b3c6770ecd472e1a18544a0d32c648288af8a0bf05ec14d885103c241a40d680e700f2016c07f810920be3d5c24991c9840200aa47cc95904a623e28e3c08501b9471606e90ff04510cb6344832ca36b07748da81e086830a740ff91c2867f0cfc1a081828c2b13c434a44018d9e1db422084f10c2a100434a51c385721b3c344868320773db481d828ca38307dc1438239023207928dfc2a9159146f65ef8bbf18e6) (q (ReplayFast.packedGroup 6 0x66c8ac8113007e2a2406e882708b22be2002c29d0336001414980a1055a0b0c3d387851e962c6454485590dbe47cc0ae40a18daa0834050829d033600140ad8293237e0b0c3d387850f9a3d2c0648c6119162f044e8855923bd03267cd875b0d6e1c92002c19b02b60a7406482ad000a07fc42b82210c36131c8ac829302260b0c01f87a701ba3d2c22186dc800b0324156819b02b60a4c00281eb130e14a4544882705861e943d38f490f0a3d2c47c829d08b20ef406e8e79010a151c0ae498782b6066c00281eb0b66032415686f3053a0a4c36a871f1512209c16187a70f0a3d2c5d080dd010a05742a38603077a2be20aec6db18e20642002c00502b60324156819b05260b0c3d28f49138e2724413815d11f3307c158840f18d905762d98459077a2d040ae8281050e124c47c90d5236a17c44c349c997520ac42078bb8938f0a4c0cd80c9055a0b0c3d38f4b000a1bcc0ad86d50e3e4524544882717422be44c3c5b3077a057478082d105a6261c85c8ef6800b056c2d980c90de61b541df800503d614ac30287d7882e1c7a002c417000905765a080eb02b90016149819b01920ab416187a71e960efc183815b0b661bcc2e286d5041a1c7c8a48e351e022a2441383b70fae3eb400283d72276460c4e489c702b9032614e819b02b61b5410680a1019207fc42b82210c36131c6418c61178238b47dbc0dd1f2f00fc8ac81129c5b11644e88c750f9e212c7db4c838b661b3c234875b11ee1a0c8f891c293a3116422a8c751906157c04483a705b60d5a064c15b03361b5410680a1237e0a7414980c9139a27445e08827058631d43d384591e96037404a85b3077a05740f58dbd10ae186c8b486db0e3e44926dec281050e45420aec29d08b2037404a8b4105020a1c1008fcd019b0e647c581e4819346fc2e281b7041a16c40ae81eb1f363bc438b829305861e9c7a580cd104e31cc0648c1e819b2ea45df80c984aa44ec7618e2d0b3a204c7d68005819a0014064415da37e0a4c16187ab0f521e0439b8f9b0eb61c5c32c91491b7a209c77891b318e605746284ef19f361c5c2d883bd23b136f659a8bb1177e0576034850b02ba1a9c638c0ed2399305629485fe971703b411347b58f4e0b0a175c0eb239106f60f4817b057216c489191b509e621420cdc2eb03360ab48ee419b82b607a417582ad02f60a4c16187a71e96066c0ff8e1310ae351430d86970dba113c8f1419b85260ab416187a71e9606f40f486f302f61b545c58dff0f6a0a04144819a8f6b0a4c42b91e50c3636f20cdc29b1eae3db4101819b118e169a0cdc29b20be151c0cd42eb8536056c14986d5041a02843da82eb18c21c8464583b317ba0f0c63a8ed7103a079c2848b9685d71b5410680a10f6a0a6c5ee83c302b60ae43678f571c260a4c63891bf05861e9c3d58f4b0ea230547cb8dff05d6414460f8b7b18a2094c1d98ebc98e31b3c0ad8e13052631c48df82c298e31b540ad87b505362f743678e1303ce083405083c305261e9c3d58f4b0ea2452c6ff82eb20a2307c5bd8c5104a614241d98f9b0eb61ad477e42eb87860a4c62e8b91184e31c48f0825300d2113c1d391e701721b7c17583511de13e5e3929136982b03fc60a47b582b62c7c36782b90b621ed482f8547237e0a6c14982c30f4e3d2c0cdd1f90dbd056e54f815b033638a43d387851e960a747cb8b1897c308cc725419b82b60a4c0cd82ad05861e9c7a5829b2309066e14d815b03360a4c5f08c8b1c521e9c7a5905117ba31d20adc19b02b647a40ff91b9153e0a4c15682c30f4e3d2c3c281ff053a215c110861b151203b436e8173031a47ce22191c6a3730a4c5f08bc11c52209c0b987a718ea1e1414e91b8a3d3056c0ff819b10ae186c14d8bdd052647a415682c30f4e3d2c8fc86dca3d30a4c5f08c751c5239162278e44a34f1b4c0be828c98cb0b6c3d1835682b7056c54f423588ca42ea0add1af02b60a4c16187a50f1a3d240cd86c5053a319404d8b1f15922a24158882702e62c3c57c8465046931968d7829305861e943c68f49163e2a24413817315f2070422c83bd067a163c06e9127159211941588b0e9743116422a9182846b42ec2c78235037d2e2e38f913682b72a7c1498e290f4e3d2c0de829b03361b548fc86df0dba186c1138b1f17162b240768e290f561e043d28f49082e103c0ad4b8b97ba1c7c8a48e351d8e06848d380dd1bea3bdc22a83d906a231920adc2b11716046c62c8b8b04a601a40ad41bd853607b407f91e8833706f40cd91f31741476e33c91daa3e707fc15b86cf0526071c16187a70f0a3d2c14e8857051a186c0b886dd088603740428b19102a2a225d0d1af033606f414982c30f4e1e147a5829d163241447cb8ba117b2156422c91df8db6037430d808522e345c41134f9785262a2483485591f2e42a2895c2551d8d066e367819b03fe0adc0e3829b05260b0c3d38f4b10ae0a34110861b033a44aa8eec29b05260b0c3d38f4b230b41a45eec0972261066e8d7829b037a1b5410686f301420a4c16187a71e9647e436f86dd0a8e186c42b8227050e03fc0f9918f0786066c8c28bdca39b186c1135185a0a2477a89bd1491d8d06f62d781bc9bff042c8e641bd837a23dc8c28dff038e07fc42b829d0442131c15b82930daa11a438886830c9a0b0c22a87a70f56) (ReplayFast.packedGroup 6 0x12e42fe4dab9b7636ac0aa8dbea37b138c8de520d82f6079c0d651fb8b6a47ea6d3d20d1cf6369c6e5520da41a05440ab8e6ca42b0a1c10f81aca4270a6c06e47fb8c7e1fea908c29b035203724e8c9d10359483e7e28fa0a41b36b40a58db8a1730a6c08490b8a417069c06e44ef89de170a901cea303763b0a8ffc4690e1e1c342da832ca3f716ec86851f98346089a8fac281044947ce17e83988ce30f4433891f18c663b328f4cf2123cb472c25051e385362f728f0c5c10eb613cc8da4de38616378a70dc5f50bba0e626d1cda31c3638628efcc9d1a62056469c51dd8c9a088a8e6c33d073d386e0ac8e1aa387146c25051c19a62345c0a68c9ca37b139438851b99c923f2c0d851b385f646be23283949f273e4c6e051859ab236340ac8cb0a307046c757517f89ca1a428b4c3d5088144b62349139225a1c3a8b0c2b3145d384670f822f1c2145467578dc102a639d2002c00515b54526296816aa257024c895513783fe0902895c29b011e472411051258d76089a861c4631cd542fe2ba9160a173024c0d54ba188ca0adc3458ba09f2f0adc47c4837812e116441b4f939b6e052c6f64bdf8e2e23e23ffc1ff0ffe384c3688bde9dcf0a1c1144c8f85261b72645c68b0e212e862d78710971718fc3b7c719215d00e60f5812b0a3605b2002c039000a0ab45d0803919160a7c22d87a70f0a1dbc31f90af17161bc25dcc1e502be07823b7c76f0072322c14f845b01ba00143798bb90c8e323c0ff8f970441323e64580050de600e43b78bb90c361ea439b8b1b1592095485c4bb9853e116c06e8857044e42bc3788281050e00fc39185770be2176441d81e08edf00e4645845b053e0014156876f0c7e42bc3788ba10f4e1e145c5cb8b15111dbe01c80050ede0ab45d0c2c305222a223b7c03919160a7c22d80dd010a1e943d3878516362a243b7829103fe0884076818d02e62a7a3b7c005055a322c01c8a8905220a7c22d80dd010a1b3437982bb01ee07dc7a486c7153e2b240b986630f3e09d621386f681ef0a4413a403999160a7c22d80dd030a1b3400286f3041a1fec30d863f1742384c5dc8723215a069c0d48e311d8e39fc01c91fb01ee1dbc7c980c7017a392a5dcc6cd1c2605ec14f857903d206b407f9149058a1ea439b8ac921722c6a5d0cc8b0ff618fc0028c8f17411fee14f87fa97430a7c22d80dd0de61c8c856856f034e06a4763822103fe2e845dc91490b323b9c2e184e302dd323e645829f08b603740498bdd0af2417c85686f10c36192432382ef191e07fc11080ff03422c6c85f825f14e142fe83a8eb915f22c141a582db1d7a0efc5754c8f9916417c14f845b01ba1b3400282ad0de60aec85f81f71c4a452464787a50589323e58d8ac90cc61e4c6478238a17f47bc1464c65874e319285cc6630d51417e2bc871922813ede1de917e9c5b055c3534e258af2480a0dcc1b90de9323e54f811b14e12f7e0ff8e13056a1b4c8bb4ba9882e0f0a4acd059044d244614889108ff7116c11380dd03521bc23dac7131f35075631f8856826f0adc33c8244800b0014645863f215e1c4c58f407d8a8e064a002c005130e0a7403e81ff10ae088426381371c26075422d8fb683ab07fc14e8987056a0a34709822110ae131c64789cb2386090c09381d51c4905c685482910f0a1ed209bc00500fa2c744c38b1f03fe0a74110845b01ba00fc15b8bf9051a47bc03d903101320cfc23491270776090470581d3073d01f658f81371f3601f209bcbdf053a116c06e8085000a01f44ac89870e4604dc3ad86590b820ae48df8b1b15922c6454487fb04aa0a443d287a70f561e4c3c2875117522be41d6855b016a064c04d817123820a325d4c4690b82476419e83a1080242fc05a47fb858a0b0c12a8291175104de14e845b01ba024c04782b9240205ec14e8f6d08b617042348f5f00563f343fd81e5034e04dc697c6f10aa243425efc00500fa2f7c4acc9591f362c7a4acce2d163915460c091ca86f70e9c8614275851a05c42a8818c80fb2c6c8ff8c8b00fa09d41bd81f11d8d0dee645807d04ea42bc856829d08b6037404780930ade069c0d48ec722920954110895912ae30ac140820121a22f04015427596360dec0f891ff053a116c06e8085058a1e943d3878504e934b62ad885897170a7422d80dd010a151c5c54275a35e2a7c544829102e606340768d2f1a5a09d4110437b8e460a7422d80dd011e024c1bd914904aa03fc4ac895720bd0dee46188c7053a116c06e8093011e0dec07f905f8442089c14082870406080432386e300562f047e28e35868616d42a24bc188d216ec0988bc10e210dee58c8a9f159207cc1bd8a709917001458e407d853a001458e845b01ba38d471690af02b642b431b86470ace2c7c645822101ca00fc41d8099004e01f425085a908d23a64278839e9c6b2c742bc90ad1c5b1c5458f4c8b850223e2372c6e51ebe4342641cf5f1bf531c63ad91b518c313cc0ee4bdfa296323a5e5c10504412e2e0c886e317152f06272816a97732f7c8958bca9743309c12a8c86968307cc76349d18dc6089a4e4c0ff044d0dee08d85071d460dec75f49c78cb23a624c3c6cf0d9a323a47cc5af2379066e38a8f9a82bb11a485d415b8aee1bba064c4690b5e449a050d1c70171001600281ff10ae0a7411084c702b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1be4695865f0b2206fa0c3cadb025e047c1568a89163a15647aa8b1a823f07c416287a71e961e947a48005180e322464387b108360f9408f8c26825f2c7c56d8187025e0014939412f83f6061c0978adb1d8e42bc85682a50c76079c58c82c50f4a3d2422d8ac90562037426d85870a823c4435f84171e0e0f0c2e58f0089b70d9c78083b3082e103c62c41fb830e2b6c002927315b6061c00282c50f4a1e9c7a48f4b03f62f9c158840f180907ee0bb8eb51639063e0f381cb0392058c7888e1f1e0e37742e580ab0b8e3c046fa85891e19061e0978adb030e42bc0fd81e7031d07ee58c800503f60a3c1488ba283f70ab416187ab0ea242bc318863b056a1b341528f6d215a049c4638a890b7e49fc57c85870b9e489a0c7c127212e19fc358816c830f4a0c56d8b1d055a0a3c16187a71e963ad40bbc4151609047e002811f1d8e0b140f387a50f4e2e947a48f4b02ee302c5d18559203e061a0bbc2ad024e3abc16287a51e9207ec3d38f4b1d8e079c6ab822d036e1b1c58e88c5151215640bb4187a4ea3c2a08fc1271d5e08b415686c7000a301c644828f05821e943d38f4903f606dc08f87771e961e3c4e180e31aae3b1c0f38bbd030e05de727862b0c42063c0bb81be830f15742a78187207907ee26d84df0de906fe07185a1023d061e0fd8621030e1e7a097cadb000a04bc93981be925b069c0f841bfa0d204bc56d800524e606fa13ac2930fc506fe16287a50f4e3d2c58e92831d6a2a7c7a48c7883733d243638275037104be56d82ad000a2f6c85685471dca04bc3ca8b19037e0b0c1478ab4837f1eac39c8a9f0b323b8c57c412f845a0ab40978b19037e4a0c14782c2837f42b42a382a50d3600143d287ab1e921e3439c8a89037e24ac4968bf517b20eb404485d51be613e4890816e837f05cc0df50699d8e3b9685682a508b6482c0f84bdb95b62f6c772854724ba2c74941829324361e9c7a586db042e38c2772cadb24ba3b949558b1d0526486c3d38f4b225e41a2955cb1d1512156458c525d95b64a0c0f88c85855a0a3c16187a71e9644bc8348b1c97b72b6c15682c5247a1e943d381f11e923d2c1508bdb0cb22f746428547034e03742218b1d231f0a4c36f4c859e1a0a846428f070d86105420b90c10786377477b8f01063617341a58c52990b058c1234bdb9e2a19fc6428bdaa1870f4c06082890881396e2788e5aa02b14a47a84f698af6463a2e7c1811ed1083e832911b0686161a0e0c46524ba458a097c51f025e05b20c7c78504ee083c0c741bf8b32430c37a81bf038217442e7809f07664052897c2a117b91e56151912e847307e415492430f2a08e2954c2a30c621bb2953c2a305194a962628652a547040c0b451c38a46470a950c52902d94a7e26185828ba7009400f80a88b2f165c27d85d2a53b1994354529b8ade15fc19652878cf21c42640c62919014a1623484a1065a16ec3884c0f981e2fb49438be6981f303c9439284981f311c1288c0ea533081c121529783f2086a741c42d1d054a560f38127056a2142949c2db06394a46147928aa51f449c89442bd83f2093415e4c79882a103c63e90c318f12f6e32c867f0dee118c5ed511188a64442946c2050489321615986f70dea118c2cc8c84a5170ab4944c25b05814a1e126825518114a1612d8c28a507001455a473b8e760b1293dd04108ae49ea940cb1b04b62b6a93fd159212e09ec33e8bf4a4fb151c30d86f080fb1e1403e527b8afa18ec3744c8b856e322a5fac4570dde1bb42b6857d17e949e627384a0a4ef106c7354f71824e3dc293ac659212d49ce55a824d1591476e15b91da830f061c10d41d7840a4562039c1d700e549c601f84bd022949be11e875aa4db37cc0878e7ea4d705ec8f085c110a141768438df70e213d86021905c857b0af47b0821aa4d312e43275267a4ce2f9c12c8c0ea4cf093c1298beca4cb06c40d6803f20d9498e01f8220a4c31924928924c825704ac0f2525f8522063a805c5b72015121e3318486a4bb0e7c17d83c2a4b70a440c9525982be079292bc6e321a6080c42b5255853e0892929c33d0b0d441614f80192209494687f82268037006c0088098a49f07fc03b524d853e192422986f0a4970efc28c82fd06694926228837308760fa28ecc5c123b1491e2d990baa3630a748d883e89b83053c6e05245875a022405c4fe782fe02447f3524385520af2920c1870db548fe25e84b9044d16261b38588a0ef41dc0ef523d8e423b1a086c10d044d48ee2798694a4730a7403b91a4a46f088491181129e7b3f340ed80831e7946b62618584a2ef07fc320863322ed40be369902e904b1e2c41245bf8b7216fc25045178da246b203fc03f044d01ce03f8072876f145c1db52358c7e1c4c857523388b20a740ca45398c1e14e4326437586ea0fca918c3d3088148be14e8bcaa45b0b1c915c291058545ee08c917aa453089491186110c99489e04491349337265c4cd802aa44b3d7c22c899a80ef488c03b8220a06b0adc81a52238442131c11252218986089a90fc4690b5e0cf41de91269fbb1f343ed842986aa10a41ed46e18532064c7ee86e0a43b115c2bb86f0a4370ab416141b9855e3d243c981b90f3d48660b9818c89670d2c25952178a0a17528d4c4f30d212fe60ff8bf88e571cac0384dbf8236095c8d44dbb897e) (ReplayFast.packedGroup 6 0x11146354183853a16bc23486cf03fe0adc1468f6d0e221a0c34489cb03a6060c8d38944830711a42d790bb053a46940c1801b1389060e23486cf08aa3d7c14e82b703fe0a348d2807b0b5e1c447b6843b06860cb40c1864b216646c20e9c1ff03a609024e5c5af08d20adc38887150e2e07fc14e8948938b16bc23482b70e221a245d0839f07360efc182497588760e7a4a4c2250c1e488c5db4945853a469422a819d1ebe08a432584a092871f44239485388be107240ec291052628523f1c7150e2e16bc29185e9094219341a18ee70a891ebe22f83f28f2b00fc0b747078e2e3e045d68a4117aa420461d470596ce0a6459746f5943a287c89d8a1a8db7127424986948d0b2d945b0854316cd18ae5e28c11146230348408ba6874b0e9490b4623855a1ebc51745cfa27211a42e7856d1bf918761568b1e8b9f2fd493d82790e19044625f85868143001430e862324ce028408885ce8c47187405081111f3611a40f990351d8e106c55a461d822229c22e7cf9b16811656099824684eb12dc25f86c282870d9c76b41118286044413a80050a4b303c7634275814211a436782b70e1a1c3c34485b504ea0a9422d8f6d190509d60508469056e1c3c2c7811102861b3c13a8ec711864a048ff8ab5053a07fc91141118a4a028408891a08a4b00140508f9b03e20a8429280a116322c7455a8469052e1c242c787e317ba2be2292c5251f3602822c4c4c70c9d06fe0df8c81181506fe31381be8a4b050c0f8800516322c6c4618b1d156a0a5c31392811e261634292860f0c9e121420486948a4b050c78980a108d206140a286cf056e1a0c387858f0b6a09d43f1832d020649a47838f131d1214147e88f7f1ded074e0e9823c84ef174c13b84a0892f128400c8116841703641b5883a828702847cd81431d8e125c776820b17c22b2224bc14301423b1c36786790cea165458c88c308d2173c296852515d60ecc76b83c308b20cf424b85b5239a3a3c2c445cf9dc205b47478ed11ba20c4c20b8aea8b2b44cc5648ea9045e392a2c4c6b902d9050e0508f9b0286082c5648b1903e20a842c4852d02c62bac1d98bdd07863c0479982311d61162658c82a10d86105c20a8aeb17ba43041d983c31e5a37a418c8f1c828716242c7800503e20a8410580a10d9e1c1c33787051eda044413a85cf0b2a44b4292816b01421b3c150870702863a3c00e8187225e069406e84170786214a2e7c6cf0e0e3db433781d90b2a44b4292816a8b1302848cb81f1041602842c4809b08d2436c2ca86b902d63a3c8e68ba9073116861e183988b2b039408181a324111626105869b028a2b242c48e111c2e058c0af8e8f1c46369470a911d1c411626050820b03e2174c899912f0d7211a40b581030346105c6fe83c321e6410213ad2251396271413a8974831f3a8c0c78e768abb008c00e80a889b73f2c0d286171f89125e7af91990881106e12c825d188d0d8675681491bad09de7e28027015108462bf820f8c761baa105d1db014107ee0778e76831f05246e141878c2e082a079c293049a3ad47a9884481e3190c11240a1963e001455a80f101e60a840c386cd0f2a116c85790ad0c36151c0c78adb055a0a3c16187a70f561e3c3a88739163207ec56481f9014107ee156828f05861eac39c87510f4e1e3c0bd854705420ad414681f701430a3c5388af904b20eb42ea821b02ae02820c7c1f314e207ec56d418781e603c46428b1916c6312414b912f186e20742838509188e105c618412f88aa0a8404980dc822342b422d82a3241503c60798005031e0ab40fa8111180e2d2c5d18d4524561e943d58f490ea203c4605845b054a42bc85681871cfe083c604812f145e3012107cec7000a25144a4815302aa051c9228ee11d522ff42748bf481e30ab40028ba324561e9c7a587a51e920a446a28b4b128e250c413855917fa412c36f86db01e2106c2268f0b0df2300c30585910b2a446c3938c05105219843174111831e03cc0fa800502220a940c38e7f041e06260778a7082230a3c15682c30f4e3d2c0fa86c7000a04440c4820f966a07ee12c8ec68313350c0fd8b9501de39fc825926d06c206247758e31042209da0fdcf4b0ab2412c36d82191c6104460fa800517222ef464480ef23a23ad473f8c7d06c204440878f672491063e002818f17d906fe3128c02825f12fc097418f81e600145b181f5188a2eac077904b0a8e15648568c48830f0d8408886ea81e703cc58f412f88ca083c329849724a61842079c145000a04bc079811fa5022ad2079c11f01e642b4152845b24163b1a0bac28f043903ce7638b1915b604bc08f800503e22ad48568547215e186c152845b02ea2a2458d91c7058a1e9c3c2828f010e1ea439b87ab0ea21e3c3d287931e920ab48018f2f01c203cc5648663047208ec35386f500aa02f42e58505118a1cac05c4175855a42b416287a51e9242bc25f8005163628bc58790970d0a1024329408782ea021c0c9411f95b604bc08f923d058a2c643d38f4b054200140c38c0b052641445ee8bfc830f0b143d28f4916321e9c7a581e7051e0a8458e905117ba31cc5ec92770f61047e91e8adb025e0b143d38f4b0f4a3d240028ba5055a07c40db811f031e061c4a38c0b18122e8c8288559145e44ec5fe86db0dbe3014601861d0c46106c88d83e51e16)) (q (ReplayFast.packedGroup 6 0x1006047829d08020a0411080c121d91006047829d1eda2fd40ce912a8353060c040810d053a067c2fa84690b5e42ec8d287150e2e06a4200879506bd10062d787170e2a060c040810d08d242ec0cf85f5035211541cf840117cd06a61d0923905020a1c0f084730fee1cf45b08772833f11a42d790bb053a469438b839b07320d1409780991f3e3a3c0cf920701fe453a0cfc4690b5e0a748d2840917a618040d4819f0a2f08841408516825f0a748d2926308120a041438516821b11a4367808108aa3d7c14e91a503061c5c2d78bbd088204341e783bd180e04bc5d682b91809301e41d83e300fd2ef614e91a508d21b3c22a8f5f067a2ef40978bad05724804602cf6d1f992eb604d80851f96016c5d64bbd867a20ec8fb840924c60ae43ad82870406318434a45758892111c61e410d88d20e5423483890802449a040c5af08d202042ba85fb07360d1421883990bee42ec0c1829d021a07b40f58e8f01ba3d3c04c410d8b5e11a404085750bf60e6c218839921b6060c14e87150e2e03745de819903420434110912b05020c0428bc7110a2e18525dec3991f1607bc15c875b177a07925ecc2c50f4e1ea47a5873717b12fd614e8bd79eda47241464b3d9ea60b122bac29d0e2a1c5c59e8bd701fe089c110913f0aea3fc25ebc0810b5e2cf47cf871503061c5c5eb83a1077e2f8623987f70e7a2d8453489f315a6095c0348dc297af16bc234829d07360e6421880dd17ae2f4c3004bd7853a15d40d490ab24a12f4e273832b0a6a3fcc25e8226967b16bc040829d0e2a1c5c59e82b90eb62ef40f04b3d97c20e842fa83bf08d216bc040818317ce2cf25cfcb9f17ae1fa45e94be7853a05bc0b681051d1e0e7c218835f01b92cf623987f70e7a1c5423485af21761c5c5d18be704ae106459e8e8f210e42f259ecea31d86370c75f815103762cf25f3c37b05892f8623485af010242ec14e87150e2e0e6c218834501ba2d7c04c4bdb85021c425afd26300fe3fc425f84b90c01124624884850c99043607280eb16bd02060868081158315ec1de883694db10c41ca46fd8c36136e1499189191d02060868a6d03d2060c0f6907b0bf61c5c04089f315aa2a5c55f8a6904ae0eac08d8eaa8103060c38a81d3021a29b40f481ed0bf617dc2f8829d0e2e16bc23486cf16c21e9c3d487ad1e961cdc3e8847308de117c5608a19143a02040088301072a3d1421d8431081a100c06e82e90cb21bf434384db0342132c30d8bd9991e1aa45934081853a16bc2348e491f9602048e591eb01ba0bfc17d8277085e080c34086190c36323c5938af117ab142c3564a6d821a060c38a87170d9e29b415c926b1eae42fc07f8bc59fe2089a5dec287129129b638a810d0136060c14e871714da0e841df85ef2372016c7328ba388e61fc43fb87510e7a2d845cac9f314d22b4c03480b696c30b1450e87e31c5229d2536c10d0136060c14e87170b5e11a45368395010210c402d80dd1cca02145d14a6d81362d8408682830dfa060c14e8717041a0e2402e8e8f019246e47b185e914da2e541d58bb79daa37247528ed31d7a1a843ba4b61821a0a742d7846921e61c445b083950862037404281832266026c38b8bad9cca2e8e5368b67172b27b450089f11b7e27a25b3c3ab218929b654c8ac315fa36fc5364b618ba613c402e8e492372145c7904b5f893e12348ee4a15950a2a3454786f5103744ec1498752821b043415c82a70502060c14e87150e2e28540e982250c362d7c3b9881b13d60eac5414b5f88e61dcc3fb873d058a48ac37a481ba456206c3d389f714063d2c7a6481b852248ac3d387ad1e961f4436e847307562bfa3b9c81b152d18ae19e8ef108b2487c1b8410d8b5e11a4388829d0d9e3db40c187150e2e18ac2f885fb21e61dcc77881c503d6154428b828d040204347e6437b943a2902086c1d308d216bc87987110cb20a743678f6d0136286c5208a1d058a1e9c3d587a90f5a3d2c3a887370fa211bc22f8ac10d0e0ffc20684a1072a0434218861b01ba1aa40428afd14020dec5774ac196062c4c89d8b14948329b44f48a61104e29d250ec25f04a62b3250dca7f13e6287456a4a1994da0eac4f449c5958201a44f847738bf6060c14e87150e2e16bc2348a1523ee252406e820308620e542788772884b0aac14881732456109420e47e394c6094c54a425794d22b7c12b8abe8c5716bc2348711053a1b3c7b681830e2a27140fb82870402080c3f1862b1de23f3487983a108e61fb47a58a09916a223c7a688d88c571c5c2d78469226628548fb80dd0862290431587170b5e11a420c83ff02da17d41ca481b95c227cc56a8707a10229fa37aca7d04aa2a32315c65901361c5438b85af08d210641ff8395074211cc3f68f4b0c561bd450c462b88e61fdc39e87ef0e6e1fac3c98715168218ac383881b04ae2cbc5048a1b16bd206e157881b0d522d9c3128b6096cb0aa454a4427855605cc148922b1c0e10963d28425084e1e7a37ac6f51532287453c4b41855638a49158a8e966b2a6453c8827154929061df91b30c2a0e52518c3ab16d1286650c8bd3173e28761d58a1b8112431250ad21f2261272e157881a8fc716bc23487110026006400880a903ba478427981050fc605ba4e2c5af08d21c4414e87150e2e25224a2c7f70e7a0b120e9c449088e) (ReplayFast.packedGroup 6 0xa340728fcd21a20aec3468c8282130a6c08491e719120882484c0e9035904662238445186900e600981190be217ec01c8427867a02de61d829d08b2431c113403980721c640e980130232026c35e836508e6215c3fb81f703fe1cf405b81eb0ee62474915842716c9046601c8719002624241de85f503a60e8404d86bd1796215c11380eb03ee0a0414381ff040211cc3f68f4b14121fdc39e80b702da041408c8f3d14321dcc48e84271e9a2a9248eca791c522a3a05bc4730fee1cf43f887511236286c8a389f1138a02da48dca4114d1242601c8719002602045d1833d18ae17a42a3833d053a48cc22c80dd010a01e420786bd24a2215c113816d05020a1c1448c2701da016c5fa845d1212112422289b4921311bc3fb873d0fda1e140c8891b12122474642c2932435315e3008c3b22492e8e01c801318ae1c645d1829d190a029c14e840f0d7a0c145e58bb2976f2edc09781a8990b47dc06e8a6d00ba3206207830498b3130c2c54c5780721b043004c3b81963012617c2d309ea382c33884a086cb0d944fb83a313e92f460269010979701fc41d4bb394da0372572c3b1075630bc62b8bd11766082e230841c8073004c040820b007107167e18f79221500e662a8039038903061e980c094970aac9154a318522486a01cc29f08b6037441d91f70072006400b822b0dc634ba1b2c3b107562b920e2c08100260714105c71f077a082a0e2c1c50742026c040871f053e116c06e8085249e11cc3fb873d0fe21d4405a836513d12876223844514950d9650d8a1d05890716009809b18aa0d942f885f703de07340e281c9053e1b3422d80dd051a1bc4042821f0dcf0d840d486e69417095c16246e7a18a27a21b2cc55053e116c06e8077249e20ec8fb8281050e01fc0ee91b50dc613a430041a9835228c45054331898a089a105c29f08ae48742bb90c6821b12e425e822280270cc42959167082e004a07bc449088a3102009c3bf066214ac105840d0dce020438f829f0be229b437886470c361a5c19a82d903d6004c62c82ef010a3f2c19e805b072a05ac22e821f021a03dc2228ad7161a0ab45e58ac50cc62c2207bc2bb08de1fb43fb87850e7a03dc56f8ae3219e2afa07bc2c501ee1bd2086c05b021a091c153865906ca111456b8bcb961a3c2c9168a8486cb11bc8a287ed162e2c343ed83648417105c10547d788c20e3e156841c85fb0ab426d420b85f60bf41c7838906621b9c0f585f10a560efc040832305a61f5c7478f4f04151f5e38f829f03fe2f2c10546e7882e0efc198852b0dce0cd430080810e3e1f5c61d46e781020efc198852b0c020e241c782fb0e3e0a7c37386e318891f5e082816e8663105c198419980860662198c331053632041df87d714da020438f85790de2191c6428335106e0bba642c0810e3e15e41df86970bee146414d8a6d0de2322490988370c6e191c14d91ef23960a3464282b504ed322614d9214990b0a6c8f78221239603948688c85088e11144ca4c859146237c86788d299070a6c709824700b646e262cc29f18761bc48c8864705dd0cc664083bf0fae02041988335077e0b4414e871f187618040f780a7014a3162198c5e919020efc3eb829d14da037441d833d06620daa640c7d7002531f600b801918f30a7c5afd0d10de1004e00b8019077e29b414e80dd0082492c19a85f70bd2004c6978b5e94db10b45364c6b88c245123ebc4170fad318635e822698b30bac91b47d7853a1f5c2f882fb05fa0e3c1c482d30102315422d8be10de200a48688d2f0a8a05f40f74c5581021c7a5e2c113178931266139228988b309c1124c3d88ae0daa613c201184d30ee2b8857705dd309e144820322d11f5e17d82fd071e0e241df8081053a0b4c613860118761f5c22d85790aee20ec06e4c3b802e1f5c14e90d308b61b8c10191c4984f0a7416985270bd240e45f080150415301e14e82eb0449301622c836a978b2f1491b420b853a1c7c5f0845b0de200a406e90d1230e082a5f0c71f17b2116c84a86f097b31c7c34b845b08812f4e07280e702d5299e0728a66977b2a1c58a855f15ed2eb65308a69084a298a5d1c48521c52d9e224844714a5004e009801101512d861d58c2e8e0b1f6c1ed46858e0a1a12533c0e702cd28665418a9915fe422c56a44c187fa1062173c4c105cd283626091a284af095c50e8a7304aa299a315c2b70d064a6228bc6cf03fe40a21bdc45f08dd0d861b0851706f6052c0ab8daa8a2f0d840ac814f1b550dee6d781511cdd0d861bd8361028e054c6d5437b9d0a39cc0a68db283530ec41d18a0c83330a6c02091748307133c288412f825e3a8c75381591b7104be0978dcb029e370a097c151029a3afa060c2010181043602d913681031c5438b85af08d20a740c18081234a04342f885fb0c5604bc0cc81a103520e64204851683530a7404091a5021a1c5c38a81830bf617c4315812f034207b40f480850b5e11a404d82270442186c14084130e220dec32c8ba3143206a44f98b6715a906a650e8bd8825f0a748d285af08d206a41cd8399068a04bc04c41a9853a469404d883b23ee00fc3ad81eb044e196430d81a914350dee224844714a631541d890c483530dec5ec819f8892111c57f410d8b5e043404081830e2a1c5c0cf83a1077e17d40d48f9f22ca2f823cac449191d))) (q (q (ReplayFast.packedGroup 6 0x16960c0918c8aa30a748af44c18b721542213c2952011109628f8fa4880311248844393856a43221c8c8df06620d16159889486631184346846e86470a6436e420b88c229da0eccabf05622b8a084c41719010336230845f162d004e00980110bca17ec74185f103b21af420a8417019a263481540cd83b2105c00885e5002617ec20784150d7a1c640668e830102074c14e822710ae037401f81f7034202641a2839b08ba11bc3f68f4b04162b9408441d98022179400985fb073217c4040871f249a076419e8c3d22c60c8c20c41d980221794040871f0be2004c2fd8e830fae191c1cc82d3249a0764493829f01ba498c11080e5034231e404c834300f615120ecc39923e60bfc20c40cd802600442f285fb03d207ac14e8e8301ba0e4c9278281050e033209ec439072d004600885e30bba1764040829d03b21af435b8415082e08940ff82030662109c2d985ab027a08345db4331a54245f437241d9853a16942d585e30bb21c7c22d87d701ba31f432386371f8a076404890d505d61f8c63c41d98b56176438f85a508b631f414e80dd0d2e178c2ee81d908ca0e440128a0d0131076638f845b18fa493420c81d906610e361f3822480e71184502401180e6004c040838d0e321af420a8417081e215c0fb8281050e07fc0f0801122ca4a84705839907420ef45f3847303a611743f68f4b0212082e3258a4314763d34509410988e61fdc39e81090ee6109448e4109966a2e7a008c38d0d7a215c1008415081e080c1ea828100260a1c0f081ff051207dc14e8c6101ca105c35b87190d3601cc0408011025e0424741860121fe0372084c29d0e320e841de85ef03a62eb40848dff0362082c4298401060613da105c8e911fe23d447182ab1c11004606585c51c1604f409d8399099a121400883a1077a17bc089847303a606143fb873d0416298c53a8e2914d10e36039801301020e345e9916502de05b4082829d0e3e1a5c22d80dd106e13041cc860105a613d492b44c1877e0d7c20c84c108ca0e7a41bc409249a104c2f78e0b07310e3641b83a108e61fdc39e85ef077e01cc00980810e3e1a5c14e924d08b6106406e87d708ca4064323863721b60e342018a1b0716024c429840109e6018250dc45b0fae191c14e8393249e249c279812f141629a241bc0730026020474186010e3e0a7406e86e324a10ba6533853480e7004c04085f51c360cac74186c10bd20ba438f829d01ba01cc926846508310ba614d85f50bd2386c81b8a1907160b4c27382e9106e1c7a174c5210d6a1aec1744a19887210fc1cd48378bea177474184e70bd20b4c41b91fd18f1283614d897581ca03ac110438d886a25d20ecc38d070e07624e2c4f509410e4e14e8392924f03ac493498d8196089a4b4d16306090da61b48a0c924f0a1c10191e49213111c2228b768417082c484881c9237374c1858dd49213158c0ac86d786323ae22b1cecb061a3b3a105c9091b46082c6e58dcf1b9a371c7cc8e708417056476c8edf1d963b6c7678edd0c160b24257853b06521f04407903d0ac6249c4b4898d0dae0aac10549099d7e3b046e18ec31d723aec7388641a01a0ca2265c64109950ba676688528333066417444cb8216132a429c4a102fa47a241bc579053617d42fb84e707360e2c2188343072120766e58dc50616371a3f1c0e504411f5e14f86f08dcf450c23846e58c0239e42d585a5241d1a366d487ea8c9720743eb8a2114b20aac429463988c23c2a2efc461055a0a44703439380ee03721c8c29f0721076638f829f03b200a45f043918dca1bc21b2c461055a381a05bc94508e501ce85d85f507360e641a1834509ce31f404c4013802617642d985ab0b4a1794039829b06ca02dc2ef810b04ee080c11243658726004c2f285dd00e617641c885e3106e18e400985e50bba01cc8b285d90bc620dc38c829b0b660d948dc4639866a1af403685de8717039448441d98d1a1c7a0cbc45b0de101ce03980130bb2020420a8196816f192c31c827680e7004c2f285a50b560e2c2d985e30bba17641c98719082e02dc14e807323ee037421784330dce05b48be81d904ee08f48f846e7823a04bc48d4331866a01b419882ee8727004c1c985a50b560e2c2d985d901021c7c14f85d30d1b2f6422d82d716bd0aee1568df880270aec20a80128577004c15d803918a915ae21c843f07290aee009808105760ef42f781970c862f2c1bc42bb8026105400980810ad60aec30083790e3e19242bb8bca8ad7020400985e9032d0e0e14381ff23690de614e91a4857717c40cbd24d0e3d00e62bc924c80270aec38c80390536004c5ee81970bf60e0c2f785f506f245942b583658136029c02d83648ad70a6c72481b101b2103c35e8c44832f0aec38c8039002615ac2f881ed03d231842e9829b17ba37fc04d81a1032e03748e58a6d185e0d9635b836508e6091c3f887f70ea21cf45ca82c50fc638a453a9147159d15ae15d8c61007203fc07282bb05362f740098dff0d8218042b590ff01ba29b4617820d0d6e2eda15dc0390536004c040871f0af20aec19e83bd08ae487461e83710c8e010417642bb80720aec0f481ed0bee020438f829b0026026c22d80dd010a06847e5805b0dcd0aee01c80810e3e15e434b829b0026116c37880dd1912024c20c8465018247bc1108f5f2396) (ReplayFast.packedGroup 6 0x1a84268804b00ea216c400866d1a06340480985cd06320c4c3108cfc8cf71b4c366867a8cdb012c03a885b10021df412486a109a21dd4106866d0e8a01c40039013094600b408b81a303423312336c6a10eea083402580750efa09242c2830706360c4c18786211ac6032c1f38ced0ebe365a310c4ed188a3182187c659087210f42018d5b01960f5c1f3862080ab05946538c9b192e1354350866d00aa1a6465584ed19460fc41874055828a3ff442d880100aa1a8426a88470a1e0c1c25484a7194232b41f380ca8d331b4c36685c50b8e32a433dc1a3235919b60a28ffd10b6200426a86d30da203946228ca1095238fc5f3850f062a328c65282d30942130c65485c704c70df465540a385f2059414482850482051436886cf0146098c11f8cae84c71b4436782631a5208fe278823e84c7012c28f84f11b16341c6d8877d049216146b38263060e032c1f3866c8b0b0c647ff451f80960b4c36986d10d9e039462284a10946131c28f8585047e341c6ce86a32225161636886cf0b09147e36886cf0a3e161611f8d8a8a3f1b4436783191ace08fe1ff869881470be40b28289050a09040a286d10d9e08fc62280a317ca261461d8699187a0fac187812386260c646ad40a381461b44367867b0a3e329c64d8caf194208bc34884a90d36048a28fc67b0b0a147a33dc6d10d9e33fc6838cfd19f630f434c869107d61a6c17b900d17cd161611785850fe636c46b645858da21b3c3bd877d0eca0924800807107d600d434c8d668a3f1b443678d211a3a34a468d8691095200d434d8834847f028c17c816505120a1412081450d9e133411f8d211936347469483130a3e1cfc1248e55100e0bdc80283eb1a4e1acc349451f862601c40188cdc847f028c17c8165028a08fc2758d8b195e341c6ba83131b621df4124826380e200c4678423f899a028c17c816505120a1412081450d9e13dc11f822f192e33fc67e831304c61a4c706851e84c733f41898485099a1b4436683eb0cf60bdc3e087c71f1a201c8028d050c9a0f9c1eb8cfb095240ca11fc4cd02ca0514404877d0f8e098c1f5858519fa08fc6724585828a0bdc187831319fe08fc674430f828a325c11f8c9484c70514266880910b620043bd879b090a059436986cd0d9e1a4c34d8c5704c606dc0f381eb0b0a0c3c4b08ca7195632a4405c4a50b8e143a187c4cd028a0c3c653901319510c3e24284cd1086202c13042638d9e1a4c34d8145099a202442d88010efa09243bd879b0eca12140b2851f04c617140f6895512c2329c5f3830f0a1e328465284a5008643a46544961828a0c4c1308c3b041a3d9a4aac1450a2a329c13080711017083401681168a3f325c67f8313200a34243578d0484c7098c1838faa84c71b3c349869b0d9a202c28f8cab1b0e0c4c800826318362b9460e451f8d9e1a4c4aa851f1839255636786930b32147c60b480b8d9e1a4c5e3851f8d6e36341898cb085f30a241428241028a10e421e816d0fca202c266851f0a36138c273840305f225446d042f981460a1414482411a6234d4145828503ba1b3c17c8cf51a4a08cc1f88955184a166461042f980ea1df43e382f919ed25565e68bc90cc22f3a417cd69061a32c2405c0e505120a14120816d097a1f9436986d1087210f462284a105a6100c4b086bf0d8214b4417898517ca35dc4aa830d19f6351c6b283f11015255664f8c9704620fc44aa496182da10e421e82d308060a24142824112ce20bc4c2896117cb32bc6ba830d1acd25863678961046208dc67c4985993634741868d1a92cf0b4c144828504820514183852b0ffa25446958439087a0b4c20186cf1b4208c44b0c96712aa19844b049518d9a1b3c38d47fd9a3233e46a487fd1aa920be21c843d05a6100c144828504821b3c4a88985132219ac6aa8d29045e341a3f2c6d10d9e139435c86908cdb33c43af8d9c8c4330f43108cf51a3a3374693823307e2085c5f246218d4208c43108d0519b233f425382170c1620bc7c446218d4236c43bd87e50c420fc46b9875f19c9188611886cd047e308c5f2866d0c4233ba63ecd590d423682630c37d1ab9315e35b8d7698ab13b469e4c458da61b4407282d10992128261ec4d309aa347261dcd6d1abe0c346534c2f8952129c6b243b789660d2c1db4c278752155c2004be789520c2c7ec4be189aa144a17cc05707e20be23b4c4d50ed12966156844914b12f76222915297b316646fc4bcb853215642004bb784aa490a5d6c33d1f5d2e8e05e803b018d2e7e8a8814d028e36da5cac213042a38ea5b2c1a123752d7e2708fbe81fb00f407e4b35889a18b426d4ae5855a118c8468c84949f382c1204a4995ca29241d18a4e95cb0ec41d58c528dcf11843734a45875e0ed45224a598526454c63587ed0fee3d2c39e8c8f0d3e0b0241cc839191d2906312844f0d8a0f1c22f8e050fd61fb43ed8f4b07b61b7436c8269069210aa51dc2030b7e36f2510c2930ab238e491547d78c7e1f5a50dc5d10e721fc2509c25b016d173e38985ce931b24749154969855a0b0c48ec9430f5923fe15c870a91d311cc1ad928a91c716ec23483948c470a3c12d86228adb15b47dc483784aa02da3f1c57d0c8a1bc23b9c28f25111b964b483988d1b0acc63545638ac60c641898ec88c9717bc88c45b982ae4472108c2a30421)) (q (ReplayFast.packedGroup 6 0x13c34e860b001a08cc64f423f86c608fc653436381ca12f43a6423f862e00d46bc83070157353400386d1050a1b34367828919fe01248808d21048205341178b5b00b2362c7e3877d049201ac055823f0d361a7c3308d8916a2131c204864c847f0534366800716b22d5c3ba8415041a2d3c836862d1b11016636886cf047d001e14582850512001c0b0815f00b20c1c3e284f51c16311423b847d194e0c5c1b18d7888fb0c1c705828b050a0a2418c831506c6329223bc3071c160a2c14282891942357c18d8d5d06c73e8c1ff910e8147178c6bb405981461ee423e847706c6001c0af8161028a039423d84c3098e34e42c48058905b01242c240599a6234fc67b86a30092016428a45899a7634dc2e3837d1a7911f623e88428ac30dfc668447d8146001c0af80e50b1111de051800702be039423b84c708f911de1b1800702be05840a280e508ee15843e284f508f631142518d390b9a14444018f8d0cbe34ca3e2c0a30f73001c0af8d348cbf00d48164589899211f22b0c00702be15842618d3a8ac3028c003815f01ca11f669a847b8da61b4416989c488ef0d8c051800702be058436986d101ca1334622847708f635b46c282d30986128223dc00702c2057c0518363099a3114072847709a2028c003815f0da610fc21c843301ca34d46a08d3b05a6130c72d447788ee173469c4477887e0e84219854706d613340a286d30da234cc1a5847722fa128416990e688ef10fc1d084330a8e0dac23b847b006a0d2c16f87b70f723e34408882d1006158469c84d10a2a1a6c23e8d731b3a0ffc40f447d8c4a189c23e84770d9e18bc6008bfb17e61a6c32f8405103e362c3518d5486c7001c0af8c9c8147001c0af8c9d000e057c0b080a31a7109863e280708147001c0af81450da61b44269831301460b442648c451f7613cc41a8589200a0d8c35082611b390d8e80985150b8a211c36986cd1a760d8c69b48478b9634f241ac00702be34c2051c0a3000e057c4218d3f095200d402681450da21b342638585106a1d0434d8f8d0c9a0f5c3fe4843800e057c69940a38626134c0268145014644346a340a3828a0c4c269804d201e028a40fc6d10d9e207a051c4a709a63f647e190050d361714051481f89e61a3a402c4f107fe1a3a3fec4a9063240ca3cdcf7917c119ee2ed867a8ef71adc6c64765905e35da3a6c6d30da20b4c93c466d807e068441d45898626013470644f78be619ea26fc6d3087e10e42198d671ab60b4c72d42f98e9a40ca130c4c90da21b341f3864d0d7a36820b2c6a11ff63f1a051c9511ab1010e36686cf0d361c6a017c6d30d9e170c0db87c8800f0514142828904820be40b28007193e34646a6804b09aa00bc6aa82610086351c02c84a90da21b3c7e185130b8a1a6c33d881f0146353a02cc80704921612021cc9f02ca3534130804b0da610fc21c843301ca0b442648e5b1a92383462284eb1aa210e407282d108661b4c21f84c91cb635240218c9f02ca353413084d5028a1b4436680591aa6137c07f81a30b12353c34d901280b3135425380590a22352c2e390e91a9d137e7b3827f0d9a0a2435983e71291098618c83131a8e35242788c44805f001c64f8d19009633e417c81651a9a051413f82891ffa1df4124802f04c20c1c18c8d471ece125e1c680ca84c3401c670402f85f205940038d4d1a32051467c8ffd10b6200426a8c9f034600bc6a7831b203900be17c8165000e353468c814519f23ff442d88010eee3e3426a8c9f034606846a78cbb005e351c13083070626032c6a483e70c42354c6a8869d101509862528d1919f23ff442d88010cb213543fe85110c42028e2e38d50805f00bc25290de80ab0d4416f400785f205940a286d30da20394051865900aa001c690804b1f8e1ddc3be8249092e357c164803500e201ac61d831705a635e427b820d0156137c08182610941137e26f80e3214e045c6c484a30986182c6c2903d0a760df46c340ab807e330c055837f19a513de36686cf0eea1a6c6c685fb0e39125e0a281651a423f1c3be82490cb21b4436684c9188a09847b3820d0eea1a6c34f8d89061f0f9c326426182ca348402581450342330c017806b015602c46698d7906fe0e1427b400785f2028c02a8289050a0904350830f04c219ec0038cf51a4608cc25285c70eca30b418383191a361054065400784c219ec2c786a109a2015432c814500963f1c3be885b049220044058775041a001c2c28d60800f19ec0b28145188a13dc7b381a1198a00bc003806b063602ac6bd837f19a9098635084d100aa05142e281ed04c21454287831b06320c4c252866d092e35742fd8d68892f125c7b3466d9a3e346c68e83211a4509863508801100a201c42d879b04923f1c67a8049046609842c2820d1ece346a187c0a305f2015414482850482051433681ed061e1d7e69285e51a550c3e3af86a109a2012c7e3884710b60c1c18c83131002143c251830f092f08343ba430f8da61b44072830f1ece125c2768d628cdb1d7c33d877b094a34043368d228ef71a84268850f1002216c3b2831b1f8e1dec69247658d421d943f9c04b0e891d9667a8233185a105c60b475f8d4213442e2867b0ebe348c67a8d25094a1734024877b0a2620044038e5504921fd42c287648ef70c6418987658c4234723afc5c50cf6) (q (ReplayFast.packedGroup 6 0x62e016818b230900b60008057005a062c00582f70d361adc6b3826117a232ba17bc4a70d9a1b3c38d85c50bf6477c26985111002395469984ff193909866aa8159195d015e016818b1b161dec016818b1b16357c00086d1050a1b3c1448477090a130c34786911b0a0fac67f8241194e015c005803505ee477c13042f785ee361c23fc5e707090bde01a80570962186c00580070512136417b87c11f1a0b7c1a88cc30342215c0874477805a062c6c580011a9a357c30d80070da61b4413f8433051210f4072822507d233a408a821707b200645a484a1194e13cc0a68d20824317ec23b40018002062c6c484c7000e09fc2198d3920aa0372000c6cf000212a42528120800311fc4018801100e3e3472a82490002359465684ff89a60ca2000ce55005a002c27f800119c632842b0c04d200d140e72a86d30da223b425084f31d2e346a000c4c700161b4436685030c9a0f5c17080012045140e35e86b31b4111fe269800b0da21b3423f84c709fe144428985c50d36254432683d71ad233cc01d82e10f7a1d1c658804d0b0913fe26384d3005a002c36886cd09ba35546a38ce10d6600ec32683d705c21ecc72a84ff103e33e41f5805705ed13fe68c8151193d13760ac814f1936131c36886cd195e1acc3268409103d11fe0058d5308fe0564656447f8a22144c2e2869b12a2367a092cb7316d618b45a2402d824a062c003802d08fe353432c82f108720a14144843d19fe100c12283f104662d4223fc18b23be17ec0c58d8c824b11fc016818b09ba13fc0ac812523bd13fe6ac85fb1a61137600584dd0b8a3f0c4008e5509fe0ca465844ff801617ec64e84dd0b8a19047e1447f9ad200b42fd8d32805b11fc01644df882e2542240cd210cb20a141448d4d048605341188b54870b1b4c36781cb09dd048e0918ca8864312a42528320805b12040c58d8d1b3635a46a284ff1b2a12a400586d30d9e00b424285c3070a072c66b8d2b00a61d146ac402d8016001c016905519920d4488584df0f6500b6003802d006e044c280c1a1199113fe27b8d448903120423f84ff0b8e351427b8d9489ff062c240847f000e13fc0219185173113fe34d848108fe13740058d690952143440084df9caa1fd468444c99a9e056465444818316363423fc6cf0d9a1c8223bc6bd12a1010e32c804318f90e36144822486e3361427b8d3883170ccc0c5435d829a3f1a184c35d11e1062e1b8830903150d762ab87c91a45062e00384bd06ba002c14582850d9e0e340c581dd23822dd45b78599167d0e362fa8d4486e3001c25e835d1a7a0c262fc83710785048e27b8c9c81e31474250400b860e048c0788e8d00160c241b6882e86130c24188830d1ab90c2665283091941002e18380f11d1a002c0918ca31ab60c5c6b5837386da35da1aec4e306b90dc61b58007087e10cc27b8b6506e503c6091800b060e03c4065836b0eca0db636686cf06e10dae003843f08660db487f836a86e31b042fa871a81e3048c183800704fe0a24078853706e249c41c68123000e0c1c078853706e243fc005843f08660dac2fa876486e3001c21f843306e241641b685eb06e503c60918007086610f40788f611fc503c613f828901e10dc6145843f04fe10cc2bd83710bf206c2091c12300160c1c003827f051211dc61d412380160c1c00381231ec2032c23f81238246328c1858ca0809f398c65283131ad5002e00584c906c6013c6af83070901132602783070636125c11f815902a2351c07284c908f6346224bc47d0903032c0038f6108ff09fc144838c88fb1a6c36886cf08fa20146b3447d8d42351a11fc00704fe0a2411f8477892e3d8211fc0071aba08fc6b2847d1a363e2c705822d06fa0fac1ff8d631ace133c23b860b207d11f626a837d1ac611dc400885b0d92158223bc80b0643358427b8d32847f0b4c17880070da610fc21c828508660a2407284c708f6396c26f82431a8e346c1188b570d7a35a2090cc2f1ac2192c6b4405184622d5a005c04f06c60c1c0038ca7194241647b08e8d0196002c28184a5094e13fc2808ca9195a15ec3218b988017013c6508c4509da32ac21c82d301ca10cc369843f0992396c657830701960f5c7468347000e3d841069059030a0d8c653823f08fe12040058ca50b960f9c656869d0c5e20ac40885650241002e11f804f194231142768cab08720b4c07284330da610fc2648e5b195e11ec64d8307099a001c82c8363194e0a2c13f86cf0642182402881b1101a203c34c885b100608dc00588090a1e198c480423f81ca013c65084c908f6326c62284ed195610e416984330da610fc72d8caf06c6329c071830701960f5c62284cd000e3d8410683e7195a1a74305862f10521c9c29d81219952414c64e4051988a13b46558e8d068e001c82c818509920d8c653828b04fe0c8430481b119521a64810404f81ca1b4436982d3009e128427684cd08f608fc18a8319194a326c655837f192606ec0288c9d0d3213dc654853b0b3620643bf8121046f053c64f41258bf632c2027c23f062a0c641838ca5001b131c26184a905920a14144837f001a011402f8c97193632a46568c9309aa0df4655853b0376013c657824100b1013e071860b046e120c3bf8124801b121418283eb06fa0dfc26384c309520b246548cad192632ac1ff8c97195e) (ReplayFast.packedGroup 6 0x2b609e80ad0bca34e409e80ad0bca00040d8c2f1087e10e41cb811d800e047468b81b1005902b6029813d005a00041b582f1000e10fc21c860701e202b40c582610cda32dc0a88c9084c333340a88c9283170bc421f843921f902b6178843f0872330c01f81a110760e5a029c5c5027a00bc016800105e2002c003843f087202b402980f10316361469084af044b1d8402a418b887210fc00382f1000204f4078802f00163ea40c587b31caa1a6c00586d10d9e34ac5af83eb0e9631f2029c5c500a6001c2f28d39199e047468b81b182a23272056c13d0bb202b20c5c4d3095243da056c00106d6015c6a2405380a602b43ea41258da61b3494f402f80020dac17886d30d9a00bc6af84bd024a062c6b04125805e357c0008d5d05e21b4c21f84390d9e04942e285c91ac634cc27185c303a20e5a092c125027b0bc4000856a824b151c0178d5f097a00046ae836b000e1b4c14586d104fe039427184a10032044c0928cbd03620d3c2f089a0824b001c0178d5f097a098208ac2f1087e04f2071c34f015a0ee202bc6d30d9a130c0d1858a805f00b46a38159194100b6000802d06d61b4c366802f1ac2130c2c180570bb235a2017c001005a35741b5800b000e1b4c36886cd0d9e03942a3802f1abe134c25285cd0a22200408a88ed16e62da45b7855f069e2cc465e81a10c0204942818fbb1ace038c68d41258016001c21986cd087a131c08583e9024a359208ac02f00020bc419a40f1823a0e5a071ce5510b60b2c0718f8916be19a43358727173a15345c1402f8002002c00380e5097a00bc17886d30da223b425084e30ad500be25e8001005a357400580070da61b440728225022a03c42e48d631a66138c1c2802f1a3504560728007000200b425e8d5d06d604541a78cbd04c34154699422585e235a42ee856a81e3089447d80f117310896293851911fa128208ac69b0da61b4436686cf11e2128423b8d68805b00041b582cb0016001c36986d10d9a1b3c072802d007604542578225097a09841a58b69170223c44778b8305be12843d984cd0a3a138c272851916fe2df42e485491b32196c3934261844a12f408a84af005a00ec000836b0016001c072826105ee0f5c17087bd0e8e413c65242f78da21b3435f864c84c31b4c36884330d9a10f41f48d7f04c20f6417b8b8911e6155c2508519170d089608a802d007600041b5800b000e10cc366843d044a131c1f4841109a612c46bf83d917122ddc2ab8fc8896340b47bc84fe882335e46c4834b07b22dda112c115095e00b401d800106d60b2c00580070da61b4436686cf01ca10441128d7906962e0447888ef17060b7c5be854909421ecc2e484cd10b6361c3938fbb09d634846c586671f110896208811500020dac0038225069617345be422589a60454257802d007600041b582cb0016001c36986d10d9a1b3c07284b120aa089466085c706a201546be8b8111e223bc5c187b31f1a152425088030e4e13ac5f3865b1b0112c60008d36882304542578547005a00ec000800b000e1b4436685c50822134c28882251f92200c82a83d707b23e34303902d1afe1af43264411822a00041b582f10016001c6bc834b066a2da2112c4af09a614444018f8d205a01546604115805a00041b5800b0da61b4436681151af6130c2c185c5044a35e42698fc907ae0f646bf864d0d7a360a08ac02d00020dac0058007082215942c4859b09620f645b588f30b5604546c245ab800e1b4c36886cd01ca43fc2618cc3094214642c1459b84fe10cc8e3458980020dac2088565005a001c2698589069a3f545bb85cb07b234fc6cb867b1b21162601680010822159427c82f10016001c25883d9066a2daa2b2c6d10d9a131c326869b0d7a1afc6c688311b2a001c87f8cc8882300b4000836b05e2002c00386d3087e1b4421c8433087a03941f484c70aca16ac2cd858916d210445bf4589887210fc178839501ca10e4368843f0da6001c00582f1098e16ac2cd8397023a162420886088b13001c14286cf051216245c68b9b0cb219ac1218b568c1323b45b6916b1fbd16ae20288ed16d22db425083a916de16ac1ca459b898e0bc400386d3087e1b4421c82850d9e0a242c486590b3623d45c7866316a2090c7dd83948b37196436986d1050a1b3c14486610cca240c5ad82431f7615aa2c4c4c70da61b342c4858b0346350436786b11a7116263678d850d62000a2b2c3d70da61b3436784d31f9217142c18d950d7a1c7227fc4d30b9a3f0a258c0071b2243fc66344778a321c6a17bcb8111e22ddc25086250a3a2dfa130c6cd16d62dcc3128b710d82360a02ac03700a908962f48d828317160c2eb856a822b12f40038cc520aa34ea02bc2f10ad500b6016800119ce062c1b5800b000e10cc21e83e9098e045402b8ce88317001c1a5834d19d643fc65a41158d7e1b3c5b48b7f170610145bc86b10cc233c202bc6d30d9a134c02b8cb51faa17142e6858319d5015e003905519bd00b6000836b19ce00b436886cd00ae193435e8cf280af000467382f10016001c36986d104fe1b3414480e519de08940928115003200fc2508c95066a32d483884e319d900b6003827f08661b34144843d0986131c9118ceb19de0fa41a58b77170218b45a3400180ae0004005802d031632c46ac84d3200a200472a84ff1ad1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c69d866d19aa02bc03787411f1a04fc6754043805a00040178d8f000e017c7ad8d3a805f00b469d802d000600040218d23000e420c2c783a1005d010e0168003003235841a68cc500020d8c6c2800d006a0e841b5800b02a23cfc66a866d1a7500b600c800307420dac00390ff00ae00b41a68cb8805b000c1d0836b0155006600183a106d602b4000836300060e841b580a3001a00d4000800307420dac00584a91c9a1ef47c6874710060064016812501c617140c1402d8032010c0064019801a000c1d0836b0032056402b8d4e803300041b1800d01ca34e469d8151098611ec68b400180060e841b58001003203c46b740198002356c00c8d6d00060e84006833506d6002c003834b16d205646a44019801a00046ad803500060e841b5800b000e039425e802d1ade12bc1a582df0f6e204400c8185022635c408785c51cb21b046bb41138b92408200cc0011ab6000c0168d6f0696003401a800b095e0b7c3d9885b097a001c36986d101ca419c00c84a109ca13a46ba8d1d06ba3522087c6d30da2138c25089a10bba35da016c00106c6000c1d0836b024a17a46bb400d801a0004016400d8002003465140f180ae34d2006c00307420dac0068ca900ae3272071c2d300060e841b586d30da20394261805718aa1282056cd610157015c69940a39b0a015c69c40559eb600be0e48a18801b00342a382d300060e841b5800b000e1b4c36880e5194e32ac65085cd09da0d2c25084c7195a00bc02a902710063e3409f8c9480ab329c26a84d1193632bc02f8f5b23be2df45bf86b70c0d00be3518c9e801b000c00580070b92329c65084cf193a00346488fd51f521edc3ec802f192608dc64d81c9210500be2e480e2801b000c2c783a106d619b450c40038002000c0068ca7005b0d8c651400d800600b4000800d1ada00041b9400d80060d8c6af802d06c600d419380aa8007000400680031ab618846b14003801a00b4001800104c6328a001c00d005a00040178d71000600046a481591ae2028c6bb800b000e137c5b74003806a000c252800100161b4c36785c51a6a11fc68e8c3d009635243a28d7509d641fc2e1403782a2012c3b4402f801a00b400184a506fa0c9c27c800b000e0a141448d5102b200bc88082411a0634945a682330a3d00be27a84f11a4a1fcc6cc400d805a000c25284f90016171c267800d1a6632748ef8511100e09244168cf6801b00b401b84cf0006171c252800b000e1b3400680ad1f1a0c9c017815916e62dbc2fd80f1006a0154885855f0a022cc2078c497047d00be00184a50016001c13f82891a8e01540178cba815b133c2e3853b094a002c00388031026144487c8159015a3462006c003094a002c64f800d1006144428686a30d421374656400d9942000c252800b000e3e3402a8c91001a4152056d0572105014e87c8d16806f000c0008d5b1a6a328c26785c7094a002c003827f051235240ac8fc310063e3402a8cbf005f068403b810e801b0c9c00640038002000c6b784f71a69000e1b1837106fa002c0038285051200bc27b83211ac2363c1648037064e014c6c880ad00060ffc5278058815b1b3c5ba88eb099e418430588010e4e36542c885fb16dd014e27b81211b2900de27b84c8805f001c1458285006e00bc68b8151024500de01b8d32808720b46804037806e12a4169800b0da610fc21c843301ca34f469d84cf0986144c7e18e5b0b8a010c6a040378016001c4018f8d1a7643fc65c803722160d1c09285ef1a8900be7d19082805b0dac016811d1af500b60168d5d000235ac1b18d790952002c0298d7f005e02b46be80f11ce102b66a580011ad60d8c6bc80531afe00bc0168d5d0952002c36986cf09da02b408985c50b8634dc0d081cb1982347c3cd8054822700046b583631af2352c05680531afe00bc6ae800b0a2a200c7c6813f19cd03c64018f8d00aa04546604053800235ac1b18d7905a63574369843f0da210e421980e5098e11ec72d84a1099a13b46be85c71b02347c2548d4b029e0594652402d9aba00046b583631af212a41b5800b000e1b34072802d1982044c6bd835100aa3e3440180531afe131c078847b17022ccc68f855921f23292029cd5d095201547c6880306a20b240178d4b1ce235f4276813d015a014a09ec6cd015a2e02089c6d30d9a3162029c6d10d9e360c0298d8107fe1adc3474053a0c2182c268880100a62ccc470854d0e4d014e2a7855f11de1c9a017c6a31a9500b6003803f0226043c13f828924450006000802d005e014c0788d78823b015c69b4115834234da078cd4b015b0564652405380020bc42b5802f00020bc402985dd1b05014e36984e3087e10e436785c3072e074469b402f805e00041b582f10da610fc36884390d9e039409e8053097a138c25080ad01e2170c1cb81d11a760d2c45a40f18bc217746a240ad8da61b342eb858280a700bc003805306960d340568d8521fe330a056c0ad027a00bc029834b005a00041b582f1000e10fc21c805701e204746c24053827a00bc000836b00a6062c69c81251b0a12bc00583851a42045433682251985062e029800106d60bc4005818b066a314a0c5c13d00a602b41c2800106d6049401685cd023b348c0a88ca8815b00040d8813c80a704f4000836b000e014c05690ff00ae330c0c5811d1965) (ReplayFast.packedGroup 6 0xdc1d88862806f105420788c71156237c23987eb0fda1fc43fb8f490fb63d2c3e5873d0c72196445d88c110c611141e382b1114600dc45a82db07b6186c0d080690d861c642fd85ef11b2282475a8e290542227408a889480d313e4294831f00d222220d0c415117600dc45a82db05a20684208403780420b4c16883bd14da00dc81545038cc23c2a280c3b5016d08de11b89e289ff0eac48e44f7855a1184271c449092d137e3f380390e4513761da847289a71b0438f441185a60b4419a8411115d13463878709056e1b6a25ec8df1cd62252258c4611cd512761da847d85662f62058c46101610e4623284028703189419143459f2605240ab8eb2864f05640aa8db686173e743d842d58136431201bc2d305a210442f4847c804f0a2c1c04021918e009c16a84610042163c23985b30fd63d241a286f8804f009c01b42d580420d4446f411582f60e047094027804e008416a82d1022a30142ec85db1dad04561de8020815b378408a8de4804f0b5416883a1180a00842bd8547074202b41a8858f004e279c22485b30721009e46c802710aa3d2c22486df0532223a013c4610042163c37c82b30b662252010c021091e009a08ec11d06163ce434f8f0686171a743518f14823b3c4c7a186a11e6d04561858dec804f0084463847f0d9e122c24e84b1004e11a42e083271ebe048422a864d078611cc08a87ed1e96103446c8eb5023a215c0ff82810db61c32013c02700410cce15582c28043233443183330042163c16a82d1118e0ed460285470933286c2394381800206b2199c3810b1e0cca1a6c6c10e350cce463834d066511f678e8f27061a37a21c0c021070211f4463849908221afc36090ae89330ebc1d189a088fb124c1c083070042122c16887230a5e1044221d0b721690e062c788c70666111c222898308262652199c8df09a60cc2184c29f1e550086010838108fa0eec46383810742163c23987eb0fe21fdc7a487390e7a048446384430742134418484610df232141328979184e25ba184c9db135602ae2ab85d08043231c1c083a1092612642e181b70b1e122c16980210d9a09fc14580010e4235dc68a84dd097a0f0c2218583066613446ca8cb11b1a02ac0ab81ad241a23ec7ad830889bb0b4c6bb82d1105d134e15688aa8887110c366834c89a325fc15d89e68993118446f44bd82420e841dd898b132211246fc82ad12d512c6463847f0dfe048439244af87861042254c29320a1125e149841c8887110c7af448f8742009a1a4c3490e5911fe20b83510d9e11a4013847d864e0f0a013c46905a6008416a80271cba0e5223bc47710f60ec44c44477876a0ebc437443394920ea4522441185a60b442088de706160e361898dde86a30e3438b835088230b4c1688f1700ae3c921a8c46906a10f6623683b98f9e1fc21c6c2370d9e0e342348326871b0d343678fe907720e3208ac11513690ee61dc88d2844b0ae411243b991560b4c01082d5004e236423485af073e0204054889d0eb6096c313865910710e362168351a1260b4c01082d5004e0d421c2c35b05810dce04088f886e31c547cb436b88ce0b4c16b910686c7095416243518b5e02a41cf434f8aee42b21a6c449088e2692193c4591ebd0c8685785f10de10bde2bc8fb085c715dc7d842e18c523d72131c2a30af21baa130c2a30f3102b622b80ac847f096c162423788d20482112c5b103c106c62bc85ac83431b0478e418b854a037209bc1ff026d060e48d831306323bba09fc2d105ae192422983e8827b1c8c050412585263902091c2970ea63ad2090c6cd08b63d7a08ac99510ea24a408a8970823b24fc49c892110d604561d5891d1c51044e1598330821f0ab463540f18fda3d2c75a40e384b20b12065c3ab1c0d02c61d58470815b0b541689098815702ac4d0855f122502ae2ab85591215028e4a1884c80df119c22040578632378a02ac29b1d29014e3f6847280871f3c1a9403790c60eac45a402f890a123c2c3402d809200cc87240198ac62072006c6491c8d002e14c855908921b7a003c0071726321c2848c5e800f001c5c8850516d9001e283850b18b9000e1d58c768003002c20b80010016000c0038f61087e09fc21c84330d9a00341718c48801b000487d800b84fe000406583e7000e0e347b040038002103420480ca8003001c00183a1000200b4841805f00aa00041b18d3901ca0004016847b098e00641b1800d0006002c2e68d330cbe3e344018d3f23be14543518d30805b00b469980030032002c006800106c600b469c85cd0cbe3e344018052805b00640008363001a000c005802d1abe348401a84af0696012c16f87bd0e8e00bc037814d1a9900be0008363001a000c1d0836b015e02c4669866d198500b600c800d00060e841b5800b000e1b4c36785cd094a00b468d84d502a2012c87c8037100206dc42d8809005e0d3c65e90550cda121466886c91ac6170c2f28d68805f08b4000800307420dac00580070d9e2da45c1805908fa359c5bf866b08162de2016c00300321734006800b0cbe3e3440190f9005a056468c402d8016003400c80030b9a197c7c6880321f20d2c1d0836b000e2df47e184cf0ebd0066000836305a6003400183a106d6002c36986d101ca00640168d611b0a00d41a68cc5005e363c27684a1098e36440218d2302a2)) (q (ReplayFast.packedGroup 6 0x243668075087e10e436781310e4217941ca40f980a21a5c07c81cb00a2002403a86cd0d9e1c842fd856a81f3002427c80510d7a477c07c8001051209fc111802d14c903e607c800880eb0a2470583ff050a13d41228e8f2202017c36686cf021201d41448285220203e627c800102dd01d60f5871c80d7410c122813a80b3000403580591a1d01ae0008155029e342a025c001051209fc111804b168501660aa814b1a31013e65780011932327c14282891936090c0a390e080130024028804f0bee0992027c00900a21b4c36886cd009e00cc1b686c112a201ac0008d311a1a012c64e8d3702a60162035c02114ce470a02ccb45062e0c4469990391a69013e01080010da61b4413f82890446043435d804f0e9a1284274805902ce14da02cc51b00b1013e24a82e8809700046988d0d042a34fa019c6bb24d100b6000802d1a1e344c10b8cda805b398410a821919c1002669c8021000234446a680510da60a2c36882850d9e0a246538153006600b40b58d21009601ac02780091b16090c118807511ca2d6c3bb8f7b065e362407c84a109da361c07d8d790bf612042cc8b3b06fe079207dc3171abe1af407d40f98d9a2d640008d110066128c26284bf01f2357c6c283170ab235e42fd8b54801334840008d11006635340a986d1050a1b3c14484f119fe090411786910d361abc0048d8880d701440168d21000205ac6a68d11194e054c142828919fe090483c402d804200046888ca7006635340a986d30da21b3436780e719fe0124035802d0e821cfc7c68f7b1caa04c41978d791b1204e423d84a11ada13347e041398002344426284bf1abe12cc6c2406b994e1b34367804f00d6357c18b816280d7039c23d8d4d19fe01240008d110066054c1428289098a36241978771049201ac09c8d79015e334c88f81c9221d013e36686cf0262013a0b1c1311af104e636686cf026317ec39040fb8da21b34262830e80bb000425584a71a25013e0278d79194e0c446b640598a6e17742fa856a80a332c407d813102c636340288059000216e468a4051800234540b18d8d01f604c4658805d00a216e46bb405d82c636846c68d59000234546588d2b06ba1ddc7bd879719e501466d0805100ba13d4084405182c6363407d81311962000468a85b91aee04e40988d590002345465881531a5605ac028413981ce04e40b18d8d01f604c46588d5908f613146848d6904660c6460c413981f604c46ac80011a2a09fc1448d9f0446085409c416381f6058c3f28da082c7008407d805d1ab2000468a8cb102a600cc3698289087a058c35f8d9f065e1dac42d835d1a56039c27484250281058e6ac841101f604c4000827f05120e44111813997d208cc68441319ab21a6c098836b1b421a7c1c88d9e82631a6c6ac80010da209fc36686cf051236343518c7d1b3e1a44242835081f711dc07d8d771c160a1414490dc81f7008423b80e70da61b4407d8d8d09d2128409881631a8903ee6ac80011a2a32c40a98033062612ac684802d0e823dec1a680fa80bb0a14144805d048201746ac80011a2a32c40a986d30da204b402f81391aee3f140988d8d062629aa098cd5900023454658815304fe0a2425c84bb021a367c4178215168901766ac80011a2a32c40a986d30da210e421e805d00be35dc684837d1b42100c11983f116a2304c098882f06263f1425d8d8c86fb017c6bb8cb10002345436886cf09e61a4435c869b0b72363202ec05d1b420df402cc0591aed0df66958d5900023454658815309c20df43be847e86fb34ac270805d1b4235640008d151962054c01987bb06fa367c197876b10b611fe8378d0886fb1b3436786b30a72406c1b583d71ad21ff46c6405d9ab2000468a8cb102a600cc695804500ea1ddc7bd832f1b3e1df412482311a1200b4035837d00ba35da1bed01b105d0176695828b050a017466b80af1b060df46cd81e503762a5223bc285051209021c8c0010da209fc3668289072110460008d150da21b3410682151b3e1afc9344391844249a21b5c6d10d9e45fa1a8c2211fa50d360008d15042633ca18fc3b51c0d0b5e17f90bc85a70a1c13e822084cb1b34367834c846f03bc0c8413f86d24a943784121986e31d45fe8c6d0c4631ca01bc0210c56402a010c8ab027e1fdc39e81210552228c155889504ca09bc3f68785006e08dc3678021085a0b1412d889d03fe0a741108e1301ba03b4831888e827f231c1698036824308dc455922b111e0a8416182c5051e095412f889d11463a7c4444021827e231c01b835108fe0084090872509a108de4638037046e1eb43e882d3891e11ca11bc8ab118e00dc23f86f305a624bc714823713b90b4e463803708fe0d443798f9b046e1c9209fc40d006e0dac463835108fe22ac46988af119a228c1d78836806f00dc45588df055a231c16982d7081222ec2228c6b0cb20e4208ac28f11d100de08a803711be231c45588d31182188c52c889d11b204fc20c42d184be25120d0c25f0589045608a88c7088a104c45d4115806e22ac46f82ad118e103463588d30cc22302070c44508dd01a631f8226801f038425a803d001d00de01b8417115d00de2078307118e237c26480210926122c01b847708e61fac3fb8f490e7a230446682b100d212f4451888f252a44bc29984ae80d328c44554037918e) (ReplayFast.packedGroup 6 0xd6c9154239851e08e215ec28f05790a2636882888a07118428144b582b220b202bc31500ad0cbe000884084fb19e428641e18e2a09f2011c2b903c1005600a8022801b0a7c006427f88ae1f8a07ec4b501f9052e141814a804f09fc0134239849a08e215ec2a905790b9e14e807684930ad41244171855605c20ccc2e70331086610c832e87070a041c14265856e09922c0c01722090a2e14c916c82cb0adc0b2414b8516052a2b9c4670eda06041cd456d840e18622b5c71502b515963ad85c1030204ea2a4c44914e913ae20284ea8a7305ec7b44385870a11ba121c0eb01ce090a299c6cd254d14ae15c828c8373198c0dc45278d661c22247c305073105d612681f902e906c62a489be81530a8c0d840118022123a014c4610ef1004600880a9054e00a4506851f9186229c46d88b11132118422381cf8756073a1e0c52b1122232446d88b1088e2f62195c447027f0a3c18f402980220a8c36680e901d60a34054813f215a15e4014818b06ba14ac15c892d17523b5a0e7c28f1c0d00a607480eb051a0adc014413f80220a8c07486cd01d60a3415c85d3056e1c0c38087150e2628344618539114e247406c4029919200a429388a68053005c00f8029004a14ac1d6899a81b3147c16240a9854603a40728581012e06ca008c017004a062c04c833d01b2035c24a848d093e073c0ad85770e320ef481580a914ce0cac73c8535078204fc00880048657062c00b80250132073c05480d702b6036419585dd14ce039c07285648657126c24a848d093e09dc19540a9802e00940c5809901ae056c24780d9003e179419581cd01510cae2bb83bd2056056c38c833d092a007c24f86e5078204fc0098004839f005c012818b01320cf424780d901ae125400f853303e2073c0e682b90ad615b41b386e506560e622b6c6ef0de21aec391456b97a607d2299c0e701ca299c2b28a67092a123429884170a6515966d388868ac70a44222836486430a9422d83208927124c49b82531265153e9018e1889a318a4268451f8a3e257c126894a8a9b0ab415589308a93446c4db454592ee24942cc89808863039c07484308a830ed45ec453987424114295c3ab076a2672293c8c3119e20dc44f451f84b60954499451d8556288228cc0eb01ca416a28ac66b15c9144e12685118526466c36e450f9f060dea286c0e701d60adc121450b81ce03ac88145098552227a27ac44908dd13ce23086f889e30ed470444ef8d52364c16244ed8892136a275c00922351386155841c89ab0ae407380e921e1100614c8559075e1002268c6631dd11336467862711311326264893a87830f048c944c98c4e268a25ec6b5048512ce0778dad1cee053473644af90fa220431388688957212c42787870e7a496c13782be831f039c072818e894f093416244a3855a236a250c981049a2592249c24f04b2253a0d8c1e90361123e36682a51ed9122e07380e502ce05ac29581f08903096c467447f8e463e3a23dc915120a189c48c44378d161d6a218c2b503c909f62b384310e1e10b421b8f8f04fa1512218c27905063e3c218854488ef04ec399436d8d0e0db20f0c5b10e21076e0938fb2821b078408681da887b119417d9114830306042b6418b88b6062a21cc3b108e5109625c8f908823117c07043df875611ca011c023003a0d021cdc6870d02012a1cbc293239d0656152845b03290e4619e82a508b616047458097232243047be437f88c2111439a8eb486fb19dc318836b06d902961e3846d1d220f7a041c17b011e0294041436d88ce1c22088c45b215a42bc1a6811086d716ec2da804a86bb028443b43518dda10b43868f6d02610d3615192a904223e3c2b7804a85df13ac7c78541009d0a2614486cd04fe00041108654808301041b482ef098a1bc2010c02114750d060108c06865f0084429432d804231e218dc021124d0bae01082ea862300845eb430f80422fd2174c0210b9d0a16010929a84cb00849424249804245da120c0210b7d08c6010900a845f00848fd4219804245aa0b4c0212259059601091fe82c700847e6414f804240ea0a5c02123ad051e01087fe82770084196413980420d02098c0212081043601090ea8213008479040fb8042169a07cc02122dd01d601090d680d70084869405d804215ca02cc02121a101460108e0e809f00846fd404b80421282015c021005500b623386770e11002602880090d6e1a5a004c075001201ac028804f005a327418d8d36805b01ac0048075005a012c64d831306fe3472025c05100d6002403a802d009e0a24142824300b2012c64f831306fe352202cc00900ea32bc189837f1ae9012e00084f902d20164350823116ae1af4025404f8d9a1b3c098804f1a3e0c6c64d404f8d2e1af402e869b00b21b3436784d50e421714287880110b6013c6aa8db11a0d013e02c8ffd19f21b3c36687210b8a135402e8001051209fc111805909f205940b5804f195a085464c402d80a21a5c004806b00b213e40288001050a0a2435b86bd048603e40b48d171a620004144827f044603ec0168b4281f708c46a040f9887e10e436686cf02621c842f2839a80eb0024035805909f2000436686cf02d62dcc5ba8b6d09ee2d72035c0fb001213e4000816f01f2014403a86d3087e10e414286cf051201ac02d839f072e178c27740fb80a2))) (q (q (ReplayFast.packedGroup 6 0x397c89d419d86f20a748f692388133067404c414d9e0e37b40a68eb2860705ec13d8205035a0be401f801e85df0bbc78f830d1e510bbe18c83131e31065619e82a504fe065422986cd088216440988181079e00ac0748fe7239a0c0c00f42e983fe4952142c17b03d201d460a926484fb15e438a90ac836b0ad40da41bf837e302463f862d1919099622380b0849315e400990ac84870a047b7424185260d9206bc55701ad00460088572847300442b24231802211da117c01106d50866008839a8377004417741b180220d32088c011022106ae008837c806f004401b4021802200820c7c011043105a6008832c82cb0044174416380220a120a3c01104c904ee0088248826300441204109802208c207dc011045d03e6008816881d700440b240e98022058a073c011028d0396008813a81bf004409840d98022042203ac01101f501ae00880f880bb004403a4059802201aa028c01100b9013e00880588097004402840338022013a015c0110095007e008802a802f409437640118022007c14e8016803f007c0c781ba802f004413c8017003e039c0dd80e51b4e037c075825f04b2124c25e894a8023007c07381bb01ca369c06f86c10066004400f80e501d2039c0dd8da701be12540a2848d0a6217a40d685dd12ea1a5c7b6871f09aa0adc24980d91256174c2a740d9856e007c24a80e7037603946d38145091a14c400880df0bba17d400b80d911a900ce07280e9003e039c0dd8da701be12540a2848d0a6217a40d68975002e21f4434886504be07ea00bc01f01ce06ec0728da701be127c075886d002225f400b827905420a744838937006603bc73b8e7d092612f40d840178376051400b80eb035648dc00f80e7037603940d58907096624da0d5c86d0022007c07381bb01ca369c06f849b091a03a41c581ab0bd2025c2c140df81be06ea0e6c28f06c906ee00f8a67110d06c64bd8627126d05262fb85ed215903ce85a84431e5a0c646f440df81ce039406dcb9f1d5e3a240a48ddc81af113c1cb4025868a3e4c73a81511d39007e453801f01e6037c0d881e901ae009446d40d78526128c16187a71e9622c47a6888a804b06c464287a51e92037c07985b3077a00940e680d7117a2b9415886590486227a06bc459067a12542468017093e03ac8d98009029e446c06b82ed1fe9009619e843122c6230c44f88bd0cd618e200fc0df01e63e6c2f880eb092a1b3c246849f0572053c0d881e90936036c06b9129003e25cc4878877104e265a00fc0df01e603ac24a86cf091a127c15c814f01b63e6c2f880d7225217ec0f480e5003e21b448385cf12da0eac031401f81be03cc07584950d9e123424f82b9029e036c7cd85f101ae44a40748025003e005c1878717036207a42dc82390f4e3d2c3ca81bb08f508e607980df1f361c5c0f582c5110e097c46741bb8f2a3d3426440df81be06c62dc88d481bf229c46180f3036e005c074801f004a037c36782b9061e101c464885f089222644458559144217442c4850908be096c13e850b1379037e25188db05260b0c3d28f4908920e5c26d84ad01be11841b286f90c7214ec2e484d70c1621741ce40f3862206ec11c85b901e6253c4b289631246256c71487a512ae3d2425840f38b7208e418881f30376122c390835d078223542a680eb0892136c30d86cb09ee153414982c30f4e3d2c22489311106275c4a69051063e128407989a708be35640d843c184720c444c083c112ee21b449282b3089215021e0c5b912f90c4624586cf080e0a9c0dd82390b72230c42f88d51122229c464889f076a382422488bd0622102444c80f3116d06ee24583c1080e126c24a8239054213342e185b903e61c840048d9b0a8a0a84266854d0e420d7424d8495091a127c13b81bb0a5a2f4a1e0c48b0542133411c85b9054e1c84453835d225e0f04440887910e2155c2e343c1854213341e041bb8936125415084cd0b8617340dd84af225e0f020ddc48d093e193c0738f131d6e389c7a081bb0902247a266c6cf056e3db211cc239114d101e1508f6c847316e424581ed080e235436782a11eda0a9c15b857b0b96136c30d85191122221c44f8899099a046c11c8717138d101e24585b90a3e2604498888313ca153471487a71e9615ec4d3844f09b6186c28c894d1d6a1ec44db89df080e26fc4e685e38756382228fc8a70b722354245854d0bc603ac07282a10af6172c17e861b0452147a2e5c449235515ee04b857b0b95178e2dc888109ee21da245c8a70b722354445885f104e22440f781f11186127c246849b092a09dc71482ab0f4a3d242f188b108c21be41de858f0915178e2dc885f114e235424f848d0936125413b81f11116236c41388b102bb16bc0ae45db8c4e136a245c33d092a007c24586e48ba30ed45e54311802e03a400f80eb01ca009414e831104460a9c37e40d98892020423480d90f4e3d2c3ca918f08f6157c26491d90ba642ea2e7c01701d2007c01281eb0572239c18780ef126d0c5677a8f05062a3bfa2e6c29d12e9172e07480e5054206ca2e3c8770b7f11241cb45b98022217a2d6c1032419077e09480a703bd16ae22b86f08b4f37dc84387088b37081483e405f80be0cba2c8c3cd1759162e31e876e85f307a47b54197854a065a01ac03505f1162614c8b3d0dbd161e12d83848a1b) (ReplayFast.packedGroup 6 0x148c7a8411b961e2b6422482930a7612f416187ad0fa2046c12980cd08dd094e25e85bf0892127a08dc11b04a612f42248ab30bb62c4a129c4bd09da105429c411b854227ec14984bd05861eb43e885bf0a8e13b430d844923c644f47238af70756099454e8a6f158e381c58b82530236117404085a71d5d14ee56c82930a7612f416187a71e962c440058a868a772b6425e8531a25e14c229ccab30c5a2c0a298cb1101ae2bda296c7d109b9147e367833d0eb611a482684408a330ae41b9450f83da4a8a285c50704ba1ab2284c1591b81139614c848c892b125458b44db8da23ed226bc2ad162d00b62a38170801f00b400744d5805a1caa266c02d0e61120e0168482899300b439444bd85562a7225cc5050d550a2e0b9828a896707a429c44af8a8e3edc05a44ad83f2272a251c297184d12861548ac689031c5c240449f88d2151c54e82ab150e2ef4510833d162211642d783bd251d126e54e849d162112565898663158d0c0e06c8302892719bc0c740f988d21c3433780f888eb0ab423a8e6a891b150c7c180e089170aac7034489a27206c2240ce990b5e19bc89c80d9031e14842fe43e585260f941638bb688ef1c541304431856e1a2c029442b88a6012c3744407840e43ba202c61b1c8d0fd619e8e4287d30f44766439d8b4607821cbc57f0de10e2e1a1882086fb1a2c011436b85f60cf41dd91ae86d31c94050405388d2014a1aec08503150d5627282c90a610b2e15290c10596062a1a9c6cd08b60cf422083d306020d360c582cf8122025400f41bb8df606ea164c4b9096e065a119c5590b1100b645488c5005a08cc16488bf081222e2164c46105920b3c22280e1021e101c3f688bf0fb60f6c34f840f11a10c4633f9096859b0f2c22a84050c9249341bc8e2b07d10b2e1b4819683c71224201402d805a2312021c68b03c6322a016c02d00862342139c715215a159c2b8839684e3096c28041ab8b520db2021c233005a010c46b81ab1151078e1c38402835706ac0f188dd04e209545fc88a083c7078c46e827184e2232c280886084e31c5474c90af0cb2186c27741e384b6226a0d5c233117d010e02188be812f0aa41c2404391ba218445488d1118a010c04b825511421a2c15b8e011135025e18886cf08921b5428080970f4e1ea43d68f4b0e6e1f448c784730a8e0e841d581e303560df488d899e835706ac2d780810cb217f427c86aa83c7250488d893c83573a64040889a812f0a4c23386d5176e0b0415380530d1625741b9893480a71c3438885af0e49010e224825b167a1ec2016c233005a237445488d710c2010c02988bf08920a4c45981ab0e2e232c26e87ed0fee3d2c39e918f001638a41618547111a224c15482a1012e1d9c7b581cb0f8622820d5c1e30572224c71487ad213a1f4426e88ca80a726644dd8005128e1b3c139911b135d010e45f834d008642744e14043869a0eac23987f70e7a38a4465867708ce008c449402d805a1c4c46e402d805a0a9416482cf215a42bc888861b0086273c4d489b9088a15dc1ed89d90fb61fb44e784dd1109010e45f90af035642b2016c02d054a0b2416680430e26273c4ec8447075209c44dc8e030a8e014c1a94271888e0b2416782cd00a60d4c2a381970c360f6c748847280a71f340294043805a0a9485690af2222151c30d8043035622fa021c34705960b2416782cd139e26e44ec83db0752010c3ef41ab897e06aa016c34705920b3c1668fb10b161dbc02e87190a8e0b2c30d835507b61f7c3e7835304e226ec01689ce86ab26b401689b884e30e8c1389139138109c6016840b131d00b62d4802c84672314119827111650c7638a8e9884e3218422f82710756111c16482cd06aa062a165c2cb135e112c4cc42cb888a111c4c94233846609c646b88c508be112436282cf059a22a4149872d04e21072139c44d073908ce46288a908be0a94119827306ba0dac2b5831d059626e21b5c45f054a0b2416789b113b2111416580e108621fb438987db06d642ba1aec45f06ba232c18ec2a505920b3c1a7921d0e32186c4d984451d2611ba139c3eb082a0e2c11982a511ba15ac46542338466105443083b508e61fc43e5841311a20c74456423388ee117c139823305960e44439890d07830ed44c64273859e0b3413882730e5a111445c42cb88be0b24167844501c20f0420387ed0d3e1c12119c45f05920b3c119888510fe21cc389844501c242bc3f6861b0e0908ce22f82cf05960b341da850108e61fac3fb87e10e7a1ebc1fa82c3046609ac134828f085611144d98953137204dc4a04477855a0d7422f8477076a21fc20a839110e6219c222847b8522107223bc2ad06ba11dc1c882ad08e61fdc39e922b111911de8978415131a245a203c2cf059a11bc20387eb04d609a421544438892143c3d8443193c215ac4e94407859e0b341c2827104e61cb21ecc72101410106152845b0082062a1aac08507b20d521e0c2cf05961ebc7c38410863b0b24165850506390e7616482cf1d6a18b472f439b8c4e096c2278124872f086474c438b91a20d7445f437d93a626c418889d486eb1e94948436f84b62cf21a6c293089e0d321aec2ad06b90dae30d83da86bb0b3c16584630cc20dd4517434d85920b341d6855706de41421a2c547032d0cb631284da86230b241678625089a)) (q (ReplayFast.packedGroup 6 0x3fc0f68f46849309245f78c4b0c5a30fa124cfdb17e218945f54115876a0eac61c40b181622814204840f016244bc2a98115140228748a987f70e7a4a444f741158aa60ab4058912f143a0cc42c7852108b6153c2328301022a10ec206839504920f0a2a9c0b113e514862078520892b27e44f8849513dd15362a68a5e8a9f0a8406083908a9b28b475a8a548a4302c48978b67081201cc23787ed1e9614264fc89f3140244ec50144bd821e27ca214c449088a295a1c6c5090299066615090c10331015e6f38057071a3c5a1bfc2ab10350b462f983c2859b11cc3aa80b885773bdc6ee830d1df502b617780ac85130ec45b041af88ba065a08ac4030cb2043a080c093020206ba058c11523c602c458083ab15c6103c594847305121fdc53b873d00aa0b140ff825515a10a2659482d108e502c608a91e30162111c2248507059a2bfa058c409022a0aec8f18ad5081e02c43f687db0f9a1fac7a48ad705422b7c1f08abf03fe391c91180550c360a247098a970d1a19642328429048e10bc84184028577045420782ba825b05ec09642bba2a61fac3fb8f490e7a0aec6428b2707c20b14567825f03fe015453a412d83ce3d8c09690b90a410aee23082ad23c6454c3f58f490df2163c31c86590182062c0478093003e11941808403081a10ec12483c3235d04b60f380ff214904562048115081e2b8c5948abd04b61404592812d08e60eac5608b00825b2b8c55e828f161a2ca43f687f71e961cf489d8773176e2cac1558ad10a9e2a9a08ac409022a44bc2834115881244bc1bf840f055a118415084bd0aa615345578ab115260eac05882bb08fa1fc43fb810f022a433c2c78ab70f961cf432c8aa90af20b1412f86a1048e299409681ed237242f417882fb25262ab22a9cafd039e2ae225ec4bd0a9a0454867854f1551153615684610a9912f61568afd157202c414784bd0fee154c39e854f058209345664553822a2c9a1bfc40f06fd0e4606e832b811e0caa1bfc40915562b7c23082a115ae0384314837f0fda2b843e687db08b610a41c88ad4885311141d5840d15a6037416d80850851153e150817b056a136c2a78723215e42b42bf86528a9f15e40548197098e194a17cc57905f115361478586840b08142994521811e007a265c0d9031e1484265454581fe02a208aca5915fe2aec1d581148a8342bc0cb85790e4514ee140907c8a730a3c55d4507888a111c57a44d796560bdc59244bd855a118414b84491c0e0bf41d5849b8c5a2bd224ac24d0c5a144223dc40d078511b6316862515710f060f4817b08ce0ae42d8802319161a0434391b501b20ee62d6818e86cf1034219436594a20ea452e428585a6274213cc0e52245098e12d9156841f1c64151857904c608443188284805b00b458741e18b5e23e474c913903c209e433780df00b2083a065c21101bd02fe22382db08da0ee41ab402d93f6089405f8ad9005a032c1b382e316260ab41b24367854a15ac2bb8bbb019a135c91587ad0fa203841de833d18f6422421c8c5a86cb0d942228577150e2c0c1488413249a2ba455983b111d10d96230847b150d032e897802d95b200b406589fb15ee111c1d585df150d032e05f8ad9005a08944fd80cb088e2bda065c3c105ee0a8c23086f306ca11c414787eb0fee3d2439e8639058a2acc589849504be07fc11080ff14dd00b656c80bf06ce08944fd802d033631bc5dd80cd09ae111c14880ca87830eac57b402d95ee2c5c5438a9d0e2a022401690ac86cf089413e8b168657024c00f40bf961e2c444fd832b017e2b6426b83c081eb155407a819086572c444fd8225017e0d9c8978ad909361c8c85684d7019a1b341958e1303161a4c24a81a71dd9126e4fd84d7019a08943fd832b95660cac57b4367817e08944fd850703e22c441da84bd15ee126c39190ad1dae0d9c0c5449b893610542228b028a0f27ec05f84bd225e2bda25ec4470937126c58b44898a0e216493e86a6817f2c4425e89fb09122b6405f8224827314e482240bf9f361c4c3ad846908b60a943668a871626128457b833d032a110428f80bf0a02096c12a8ab3158e488c09c44bd89122b6458884bd13f60f061e08a8683631c4c10881b12552042433a88fe89132b64112845b13f612245888b130a7609c4559453b96260a94280825504be2b1c537851701fe0b4a244c489044914e68e683bb22a914c6049818a8a53116c244c713091113f6117912689430a441da84470112156c27e915d08460d643e9873d0f16128227ec2910fda1fdc3c2873d0943127c137922a893f02242ad819288bb15fc2b7802a87df13f42a985d486df0fbc2d882b90a521c5c8c5870b0cde036211ec23d0c2e48ea197c5290e2e44e474c85af0cde03642ff4305855a0f02172c50509a9089658a811b961e112456c82930236033426b841c82372b6408d845d0b62089418284a111ee2c4c2248f9b01020b94559836f231d0c162df82e58a8e16c43ad846909822ef47788459248e0cf41de868901ca40ac053839505ca0c12112c5b105721b3c0bd81e905422144112926f094108960bd81e9044a026c2d882b910a237bc150829313f616fc16185470f560be40d68751010a024c05a832f22f1117656c811b08ba127c2248b1114422a1a22ecad90236117424fd19d094111762988ad884a7) (q (ReplayFast.packedGroup 6 0xadc9434275837e4242108c41b04b62e4a045d0ad011642ba088c7132272149c2da811083630a8c108863f23e9032e15c81b1085a423c38685b7019500ae81a86790cae10d421685bd0b6e0abc015863b04ea1ba20bcc3390b26152c0bc853e8b9703947ac45c984be2d2a1cac4e90729171e38b90348b87216441282368a4f42bc23485268b5b0a8c2bf85ac840b05ec15a82048b7f0a8403245b98892463a23dc715073a11ec118c4850461092e15b871122f6092a2d4c6350c8a051a2b7c56f155d0fb634180e500b20fb2118c5a90461169e1da89f68adf2bfc2218afc86df1e347eb4279873a1c5413c85711f1d0d461d4848a837b1c5c2d8836f11ee06f2108c29b0d9e1c4c31f9141042215bc1a845a3856e0dca2ccc1970afe15bc0b18f59028d05fe0bf854e8b232a445258aa68b13186c3ca4245850e09122c3c6610d19160e1d784728af738f4104872488fb11f45db457385522b0a2b3c293184d15961d587e88aa7049c0b5454f856a3ef2103c001040d0db638a836c84330864011454d8e72216229dc3a91a5914e62ad83a9090e1e247f24487888e1f443d190168877121c1f04365876a028c00541c18f9a163c1ac833703810c962238324865f2c8c7a68a8a827310d409c400380060d92052c45f0149010e21d804281971c4c06541ed83da0cba0cec287033914be368859085f30a8c17c420fa0be083a0f0c71503c1046e36a811a880f015c01642af8ce6101a0edc2b503b506e615781b886a31c4c1a844ab852212aa052c4450149044602e81108a570a8c2bc86f08a1f0aac54c44b785562a8a25ac2ab055a2a9a24ac2ab154111f616383e0885f1c541ce829f08f6013c21786eb0ae2016410c8ecc88f70a7c02786ec887f111c2228c6688670aac20144298fee109639e8a4a884730447a68ba6864b1fa47a6855f08460c92201c55f0b7d0fb614f86470dd50f4e223874f0ea21f343f890168483112412043cb8f0a42b42a390a8822f045c01f818a872311941c88748878346f41ca420782f6081a1cbc1571cfd0dfe223837e822716640894395859214ba00bc6cd215a116c00b43038c0a180c1cc84b705f60bfc29a4017802e1172146cf8f0dd6114c865420782660a34103813506050e46366845320c901be367806e871b111c2228c688717119c645428581fe0a120a8c3c308663b5a0a6c14d071a37740a88eae801310fc8d98008870f148c287437f875211f21bec08521890db6233909285eb0aa41558a1685df0ab41548ad080530ed4014427797f21c8a114c45702d1085e2d7836a80230424008420988ce0df20ccc33d077a0e520c7cba10b5e11940bd8023057207a43408687236a063c06c8198815f3b5c70e80af1ba106660f685230c010616151845307961194340868708ba0e2c02586f081fb0aac3b940b1854618ec1cb4057881202c402b8bf90d162e84897840d07860822032c6cf02f614aa02bc40f01620194150805704fa0614214819880af103402b40d585420e4202bc0b108ce015c8f183c3042e1a0434380d508b603f422e854f02d20c047a240d58162453406a42178162478c1e184670eb6035422d80fd0316153c893830107d9035605891e308660f0c207872501aa3c0202bc057225e0f0a02bc065081e02c48978433041211cc3f68f4b042e0104085821905920ffc02b420981621d6c032840f08ce10cc23987ed1e96085c22d80410216062c0478093041208a400f8301080610ec7bb88e304ee0b2402bc05713e908a623383d32186100c83e838717b5085e392858d1e62289c2a6419993e612545014065881e02c4032818b0126023c22d84670d9e066410b830107fa0e1c00f853b0e21085e058846700ca062c0cc827d225e103421983c3010a100c16a8f7684130f442018301003e082483e41998162019413e912f081a10cc1e1818b010a116c15081bb07fe0b541cc4161859213a47e2404388ce010a085c56f011a065a07ec45b054203ec2dd819708ba06ec1f4406588120192001c3b50005019605882a1021601941e080fd02c206140cc847307562abc12d8afc83331fb43fb8f4b0e7a0a241558e290a720b0a0b0c1d3054206140b0847307562b520b0c7ed1e9605820c2c08106e63a64140894882c32aac57087b115bd03f65608065a25e0194033c3b507562bea032c0b102161c9489781611c7a03f42c683eb081a0f0c5f18e671bd238dc798806700ca02f410b80c70eae0bd406940fd8162042c392912f01f90586392912f022a05842c6824908f63cc20b0c0b102161c94897811501fb453406ac20d1c7a119c0c283eb081a0f0c0cc8e671bd238dc78e80bd009200c406387571f5a1cbc17a87410ee2035425a80fd23a63cb403181610b4d042e05882a1021608a41e08ac1128a11cc1d58a9915fa2bd41bf8afe85132a6c552913b154508a689785588217042c2c68249225e3c4c392840d05123bfc2fd8ec4821702c415091e303a603042a98559010216bc1b98e9906da0a0414182a70cb21a040c7810b23d608a4042832b0c3610946dd84c506020e841df84ef024a0b341778c628ab3140457d8555875602da2a9c0c123c602c41508553010216bc1b98e9906da0a041418681031e042c8f58229010a0cac2128dbb098a0c041d083bf059a0bbc56945538e4a045423d8f008a43) (ReplayFast.packedGroup 6 0x108c626453f853a053c28c871f0a4f095c763451b9292080c8d443e584162d345b98b7116ba0f945ba44ff819a0fc62a4846f0fda1fdc7a5873d0d0a0bbc9158a60829f0ad40ff906b1f9e04d472390492446183c000814e87cf0f9c4ac4327864e3c5472983f11df513ce1588503146d12362228411078e3a4a21dcb2f16722cb421d8b3687032ebc1c08c4288af1114069856b161910f622f802c885f0bbc915442b8a9a1fc21b5cb251596433c59041d1887a07441b5422383fe153c0008222825304a40b6413ba05e04ea210cf391e520fc473443979dc20e5c6e843df853e15dc90e84570c8e18dc03a81810c02146c0b4430fa4660c3a030c12900c10f2650382b114210dbe01a835686631b3c234875885af2c1c0058a8484ef2b2c0058a7c84632cac2c38b2682c3111c216415f95ae2b8c56f84450b0d044e56e8ad702262b8a0a8c44708e60eac039846e820b0cf41de84650332449c17f805180a244a202fcb23140612745954031805a103c1ee803102a208c4204810500be067c1558e290f4e1eb47a587d10a120f7c57e832d15e9041602f8aff08122c9c5858057140605841ef405f80ae062c8fb80570356017c2308073160213fc2c8405f8356102402b8507053e0aac237841d0fd61fdc1488f490e7a2a3454884f30c72068416280450b1e196453086a1048e41240af8105217a017c0098ee08463054456a803107ba08c457080570e0e27ca118cadf03562b8c15981ab15c60a7c56a844708b6015c06e91f718d60cc486786590b1e2afc723801305ae18dc02c90ac83fb02141fa41578b5e0dcc040846903321c2415b852f0c29054601683dd0062054420a803107ba05440fe840b213a055c0698ac116821eb43e88229a2a611cc50283b115e507f60ab80d30ce242742328ae305660cc42c7819905fe014419e83bd08ca1164947415182a200b20e0cb29065a2caa0a8c151055610ac14e84590182015c06e82cf16821e947a4878d08ca0ef419e83010192449c328858f013613cc7eb8a9082c31fb43fb8f4b0e7a44ec5258a8e82a310ac570829d08b2015c06e8a7f010a05cc275829908922b7c56b86250a86123437088490842151c3ee83db077a08c2018c0310059044e2228112828711c48ae85a681a711242228b0a8063103c01840c78c3e0f2432e81fd0c1902f61d480b6808b292c37a82c480630f740168031008a1c940a8404580ae10240c5808523ee0d9c02b80450ac62b72022c0570a7e01140a88277085d0116283805714fe2b542ad8473093207043f6403187ba0a7401680c100ae07c422c80dd059e01140a187251c62392c05e80d30ec63eb406380311ba1050e14e845901ba021402b840902860e840b089f313fe27ac4fc82ab075e0a4422289f5083a11941a9822900e505861d08057076a2b745458465067a0d4c89382ab149619442c787a501360dba0a1c409053a116406e80c1059e021402b81f1028614fc0b085270ac710a4545453f93e610a44f541438e46050c20d452788120a7422c80dd01820b3c0428bf902c210be23985010fee109437a416188ce1164862809b067a0d4c21e90a100de01841658ad30b6a0f440b08018880b2c1c1da89f88453015c1da89f313d605c419e836b11c6151c2da822887bb0264549417d8b321b8c0be42dd860e1062144c2dd00620f7204cc09905122a5c207802d080a105454d440588be0a4c2248411083a1fb41548f4b053a2a542028794817f0e8c05f4289851202643fd8aa48513026420a8099152e2a9453c8a9b088a18fc3b792350a7e177c553409981322a5c551828908920a74217837b08122a72217c2930fda1fdc7a5873d0f2a2edc30d8e4715290a265518a59154e0a4c36a8a9b05121234427845f0e7a2a745db8bf9152908860ff80548133158c11080988673149c2174099952e2a8c5528a9d08be0ce42be846f085a1fdc553873d067209f404c457d853e111c2228a99153615ac2174339855212d419c8a948443158c54b8aa5081206ac54d8aa7096a2f743fb873d00ae02669158a7880f707fc14f818b0a2e0884931807b0131158e54b8aa3154a0a7c55089ed0a02137412a825f0fda1fdc54a8a630f0a1cf40ff805514f20a44915826f031641cc824415180ae07c420681508a970ed42b1453f93da0ed4550447b853e056a142c7e7053611ec14245278e2a1f9a23dc64923f24932211c7eb0fda3d247a582b108463032217c29f085d10ee12a843a886b0a4490c442f8c921f9c90e8722885b1984635442b853e004c0ad4429885211ca184c3ab0bbd0566207802c82af1c6422b830882ab07e414a87a702aa1e3c94b41558d8a1e943d3879f1e96490202dc05b0731054e0ac815702a605546f541579bb2055c78141599d0e3a6c0ac8db483130624544439d8afe19140cb428385063fda118c2d92055012e38a839d0462012a20dc29f0fae11fa1f6c54724bd0fa610885c9181103ae3768f8f097e03aa008c2b908ce0fb438885bd0b6e08a4027857d07d200421f6c2a508b61a0434381bb002206042be8228822f0a9422d8fed022d0dd61ce9123212610b401941b983f20a3c0dc837480970e7438a842b009615c42e5805883571c540d5842e86730e7438a847b1fc21a241f6408b8e46022a065c713019505f62d4817d1c6900ae389802a855f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6027820d002200c41f5829f08be026423787f70e7a292c0af818b08d201e428b807b067e40c489383bb083101e6106801100620264027845f08de1fdc39e8a4b157e0834008803107d60264027845f08de1fdc39e8a4b15ae0f1c3f587e115be19941f982f1222e033c068815f13e61fc43a8818b010a11a439c87ed0fb60a7c03c8add0e2a11ec1b985af23ee0a041cc839f24c60d7a03cc2f1114a2b5c56f83b50b2e02e4862809b013a106418391151f822b543e082890991013e106801100620fac14f845f01322a145468a7f0316116c222841105561fac3fb842d083a1e3439e8a9104ce011403d81ff0a2e0ba41988469206218dc1ea824b003a157409c404d949643d421a402f829e2b82008c011082a00bc8c0804d00f200b40278011012e2b345008b2705523824086c3b10213104c5774097812e013403c802d009e0044084844914062b3c209825515e20ec405b410988be11bc03b8108820f030427a8a0301b713745914097809a01e4016845f009e00bc54784490526460437a809714f90136017807914fe013c112845f009a2b7c4f98ae1230215942248abf15aa433c7788ae280ff0d6c1bd407988120042027c0110c9200bc115915b044e475414082030402041c09880e9177100865678b2b05622c5200ac2a9159d004600880150042013c03f80db00f200b4086841116162b148cf851516190436010919f02130bbc28640db80fe00440108a8514fa103c01684110fd63d24158919f152101fe0278011002a034c010807f00f200b422f80c10822101423840c18fda1fdc7a5873d24560aa413b8ace80ff2a3c4f58a7d15160ed41548e09081e2a1a027c0110042013c56b8abf00f22b6420887eb1e920ac48cf8ae280f3103c008404f80220054026ca7f15c227cc56e85d108be036c08d40118022034c026829d005e072c027807f055201e450a850d06f600b203fca7d159e2b344f8882714b22b0c7788ad080f30134008802f053a072c1548a1505521434069915300f20704586404f805e0044026918100c2013c5678acb06ca27c2027c01101a6013403089110f4e1eb47a587d100ee142426e836a80230134366802f01820044222850713f22c24562807f04aa140458340118d9a00bc0608011005a117c026846f0fd61fdc7a4873d009e066c08482ef15a210b45664109856210bc54840c1853a07fc0eb817f0f4248bc00f404f8fee1cf43f68785005e062c042845b009a01841488911159627c4250842f24560ed456182b904de431492d818d0136151c07681970b4a0b4c31b804f021204aa030c9eb0dea14045454011805e01348c0801102760db4060806114fa27c4561830915a103060f580c103160a740ad83df059e17d4094406180c210bc3d687d1021900460179181009a11142838a8516122b14008829108fa2c3209dc02f230201340b48011081a08a43fb873d027610bc53e416986ce11cc3fb873d027629f456589f109422b0a09dc2a92456018654689eb0dea433c0ce404d82d2062c042802f13e629fc56f8ad7088a04ec8c08abf219e2b8c026819b15b9013656b8ad9078e111456f837b0fd61f8422f820d23022afc33283f305e20fdc3f687db0f9a051404283b5218a0b3404d8419060e01840268ad5246602441a0861b014a0f6c5d187430ac10136222855b06ae0a2424c84d9009904ee2228145114a460455f90cf15c60db40088add022a2b54239855b090e431416687ed0932208c06380470f9a0fbc2ea835706b213ec2c2853d0e8e120a03fc1eb077a0f7a010c29d03fe0ad409d8e46802b116c0c5863f00d207543eb807f002a475426190ff04060a0409880e924b200820e5c1ff1292076a0d5cb0914b22c320d4c2ef0585067653f8a910a0206ac545416995c2053c22f80db0449053e56b8a7f09ca2b7a0a6c46f09ea034c08ec41315e104360a891531601036e03c8f1a815b0b143d287ad1e921f442088b0d0a062c2203cc2b906e6453203bc519229500be06d8077015a062c22d81f505ce0a041438203029a1c8c20d90af0c8e043403c810d0d9a029c098830f005e04720a6cc71021316f42db8109009e48840b4404d809a1efc194411d853e0e0c91b902f0b01036e03b80ad03ea1c94293407783fe036c14f80770315036e0ff829d20d601dc1bc8948815b0a740a7851901b6062c93082e7040602b4190861b0c8e01d40a4811d081a0b2c009847b215a0b44079819d029a3e2c8d481c92179067621d81a912122d742ef8b74815b036c0c582e704060a1c1409261053a053c28c811d081a0b2c009847b215a15c402c90ff00ea3e9c0ee84e9072e02b44848b4d16e2433c5ba411d8832004c23d90ad0082492c02c40db853a053c28c871f0a7e072c1bc9239033a102420983e7010a03341128693023a48fc8dd853509d2139c06d83e504ae0aea08ec2810e3e082c0a68f8b015a1084577811d043e0c9a105c71f0a920f9423780ad01e61fac7c583a10bce3d240f282d50791072e29f829d029e14640e5923f0bc217e45e292330416103429a849109ce01fc5d9420b83a60334112846f0fda1fdc7a5873d1416108c62783810a99072e28c829d029e14fc105871f077e05347c5851b0392072c85e420b84160fc21dfc53f0a321c7c14e814f083213fc0a68f8b0392072c1df83988a9b) (ReplayFast.packedGroup 6 0x284c2248b2681932aec052ca13164d028e5018a0114b22812039c33d08b2038c03983bd233e1c5c0648e9922523fbc2b480de80e7038c051807300c204ac052802d09d645340698b0b160e147454d40a588be038c0398061014a11242e88e0908e212548ce80c0814b117c03080a31616038c0528473020e46740ab40e3814601cc03080e309d62c2c58682410762102c57340e3814601cc03080cd01c607ec1d88415082e2b9a08ec11d1615038e071812b876a0ec4583841315d9038e0958b2517962caa051c0a500e6018422c83d701c6028c198909d233e057438b855d209a3a62051c4450522070420580a307622bcc0ad8af0814711142ef8b2b01463ad20e0c445005a0334208841d0fda0ab47a58eb51655038e03080e302b2044e22283d70522117c20887ed0182044c7a5919d03962a92071c40f01c5056e31682fc81c71114148802d019a10443f6841d1e960ab40e040a580e6018400880a5082a2ac2052c011157611241eb80a509ee2af484e919f005a0f7422f8112814b2aec2248ab7043a17440ad909b087901ce0308291002227bc501844900e627e4275802d08be0294502846901c627fc2e3919f05ea1072071c44900162884200884b04de27d43c381fd1029029603084f7140501ce224862d1d6a144c426884f13e21f4439e84111496038c01689ed062227a2030c33d08b2004415280a500e6076c0ea83a1076a0ec4100806108d215ac1988b0715da0f3413f819509fa0fd2030c201054a0cf422c80610aee487481584c5072200b4056841315de188c57940ad9612096c0564201854a0cf422c844504022c84576806104b618a42348331058a0f143d387a90f5a1f6c39b87d107b61ab420882d909f200b41a9833484030cf42bb921d2056186c16c84c507221234016406180c22c945908623005907560ed8073054a0a440ea820108d215ac1018195031a284c3d6852d1641080e152856b161209c45834201942625a459441d5852208045098459054a15ac1eb8b2108e614043fb824d04b21cf45668a7303aa06320edc073054a0a4422c81db076a0ec455b8aad0ad6104c55e8ab108c2087a0edcab903b62ac4275827f005a02dc239842904aa1fac1ee8aa91e9208e42818abc83b72ae414883d7040215ac2398ab70fee140439e825504be0ccc5548a6507ba075621b81d480e70a9419e89ef1402284c1d0807313f213ac13f818b005a188c50284690a5e065427e4073854a284c12d8291088a18a40ed856b00e6080c50241db888a0f5c1d0845913fe08941d78331058a27d41e287a70f521eb43ed87370fa20f6c356841105b213e401682fb066902960b282e3082a08940ed80a5076a0ec420b8aec83b705941718415044a2c1c1828b0c814b059422285df014a105c57940a582ca0b8c20a8225088a177c5928011043a0a442c187ed0fee14043c2873d04b248ac2c881a914ee09bc09381db0f8600b4052821320c6062a112c29100e628144fc821f855a111420e421d956e2ac44f7854b157907963f687f71e961cf4162821d1d6a079210ecabb0a862ae210ac5df08e2025c594420b92d22af2101c2ad0709080622281ff88e6177c3fb8b29157a1cf411f41fb85c60a440fd844912d22caa0fdc5df03f3105458641e584b62c9a0ddc1d7024e0a9422c8085059e02d42ca809b050606ec0f241db8c3608541f6819683ab075c28f41cb8022002c36e82d70c5a2ada0e0cb2500162caa0cec9f1174228120c6c2c50586096c25b417f956e2af425883dc80570aa4015849482d32a449488a8c82b729ec1ee851d1575055e3fb873d14960b1412d84151545053e12c81fa80572c84591802b159505360158ac28277165415a928d003d04e6204802c82570ab44c641298752073208dc2510cca12e2089c011174a1382086ce9105c103b631481f904a2087435680c305c9025e12d8944809f18a40274079855a1432034c2b1058e129a030c7230dda3e3c25f8390809f094494e4045879e0cc2018c55b075210ac23540118062111402280110132013c20a80d2809f013c0c58069082a0214076804d15ad013e20a8a848063013c1068045002200c422f809900c248d40b9846f0fda1fdc3c28f4b0e7a292c570829906463d3430d8ad5044e116414e91b680c30834008804f0062117c04c8061053a11bc3f587ed0fee3d247a5873d14962b8457183230562186c7238abe80c3013c0228011013210540c58b8b00d20214076804d0225013e022820d002200c422f809914fe0aac0278a91246a125c547404f8022026453f89eb008a127454584f717162a3a022c20d002200c422f8099009e01140308a8d164e280456f844905320aac0868e0680c3083402280110062117c030837b08e6112450183b102990186027820d00220114018845f07d602643f587f71e921cf48b08b4115c629fc4f98ae12102174456a815715b90116027801101321924926800d0a8e01e42238379010a0114030817115aa27cc239841306720ec47fc4061801a29fc541833900c101e6027924d041a00343248011006202641bc808506f601162a387ed0fee1e1439e804522e229fa027c20d002200c422f8099009e034c23787f70e7a2d04017404f853e083400880310132013c03c84450a0e2c244fc8ad7055610a491583b50f4a2c1c7a4916108ad)) (q (ReplayFast.packedGroup 6 0x27bc04484a10756177c55b8abd01c20db438a87a707960f7203fcacf104e27c2035c011001600ac035819f15fe10245578af50c5a0bf42768b010a1e10dc2b9407d881e00aa035c02b0016004455789f7081e2bf412d82c50f521eb439b87d108122bf457a883317ba137432c8b01063a2bea015c02d00560304035801100f201f42218827140101f65938a030756284a03ccabb104e27ba030c2ab154900ae030802d08be062c04282a50182111c035845500f2004403f802b01c603dc38a90ad0a8e05c403e83ab13d900ae36a822d01b61fdc39e802a81ef066c071c29101b61fb43fb87850e7a48ac253826f13e2127c565407f888e01fc07040c180162bdc060806b001600442b740c180c2115403c829100160a940c580850182143c16187ad0fa227dc54c817109ba151c57d87151f1d0306008800b00f201ac57e8aaf13ee096c280819b15f501ae20a8061805a0044005807900d60304283829108be11bc3f687f71e961cf403080f701c62c2a07bc01108b60a9407084a7005708fc5258a0115462b3491584a104f200aa070ca4b052227bc55c83dd09422edc55b8279155103065578af715ea2bf412d8945082101ae0058079002201ac016800b0a0e004422f80c101c20eac4f780f193f201cc50140e188e21fa43f687f714063d2c39e922b09420cbc1538bde81bf2c8c5838073156d0306005811080fb0a442388e070fda09bc1558785032602244f6406b955e2bdc57a806b08221fdc39e8a4b094e053454c4079801600440668079005a01f420a80c1055a48ac3d287ad1e921f44517826515f903065808abd088e037a03ec07900160044066850701822c0455e807d01bf0eac10a40c18a0e0a441c7407d8a0e00b4066829116022af4586808909420eac20881c1164a381c3f68fb104de01f203cc0cd005a01e406040db888e0dea03cc00b13ee281422382ad085a280403c858b0806280a03cc9ff00f24572060c0cd0522002c50e838f140901ae5578af500e62bfa030cf4d0f2a126c557400b80c229fc035845901b6030403580db015a002c030802d08be037c20980e108720422070c45f09ea290a06fc02d015a03da06dc00b00c227cc038c4dd15b9002e0358459001601c4060c3310b5e2e841e88ef1020901c6016806b001602b4030801115562b84039844301b5002e3f68f4b00c201c456e800b15c101c6038806b08b2004403080c106620f44204840f022e1fc439c8aab15ba2b5c56f83b50c52037c55f8437071607c42c7822f1eca0b240b78a6881bf1fbc39b82510d5a14142068ad280e30184016845f018201c456e85d115c101c61528011018200b43f6878500d6018422c8aab15ba0a541da80710316021406f8a971fca0cc42a383e30b55037e20a8adf0316037c2098ad281bf0ae43f787370fe21e043a880df023606ec55f40718182018456e83b500222aac08b802d0fe21ce43a887ed0fb601ac1a38ad7088a059456f862905c212340628f9503160b740428ad305be0b3405a83bb0f7a011c031874701de01c2035c06b00c229fa035c06b09d603c2035c01100c23c6c4f9806b01c210e40838413021313d461941078022018403580e1005a03de07b837a81e30184008806b01c23c6c07b846e81c31fb47a58aab15c23ad484280db95ae105456f406b80d601844f98f1b15c6036c0708ad7082610e456940db80c20b8c56f82a5243a15dc22c8011019200b41de902b098a036a06fca6901a703bc12e920481931fac7a483e1157e1fbc39b80111556186c33091610d521a9454b825d09f23d44534406b8182018478d801115562b8c56e8295076a1744570811700d62b7c39190ad215e151c30d8779152e11cc3f587ed0fe23d243c2878f0e720f8421385d5157e024653484f90aa501ae78d85d115c20ed4571841515ae111424e8a9702b23c6c20a8ad7088a11c43f687850fd63d2457181d9019209bc069863b0c6204c40c0818b00d60254048813a81a7065c2a3835d0325032615a86e70cb24a342ca834c818327cc030c0d3018203240308a8d012e104c21c8a80812f004404b8a7a81a71054064c061018203240698a85082200b426e847315160ec410b8a8081a711643fb873d0fda3d2c0088a7b150a0a3c2538eb5066629f45478a79054a1ed413c8a8d04e22a2a064c0610192034a06dc33d0721034e5428bdd1521032606080610fee1cf43f68f4b002229ec5428a9102d20a3c2228eb508c20ab418f8a8f05c62a2a060c06113d502b6152856a80e703c4208406185221164008806100e602b4379833101be03041de815d0b5e026c064802d08620f448ec81048193116422f80e30192034c1d880db08262ab42218aee81b72c242218ab081a7112423887ed0fe23d2c3a884af0b71032608e83b101910306008806100e602b437980df05221c947cd81f1020e00b4275843101a616340608eeb01b6072c236884f084a2a6a083c01100c201cc05687251f361bcc06f845f022604ac06485d1092a382206fc9ef14062804224825b0886189c1198511005a06744ff40ad85221c7c05180ad09d6034c2c681ff0762037c0d5811c81bf079406f846d05fa13b47758af303a212d206fcbdd165502b60518291005a033406f83b101c6047408380ad08860422083cab914b22af2071c1e50821037e148820b042a) (q (ReplayFast.packedGroup 6 0xa8422d802f15be000c005840700fe27cc08a84730fe21fbc39c873715ba2aac55f82850cca095c2448a68805f116c00183dd00160a8407b8091080e046401b8adf15ba1fac3f687f10fa21f843ed87510e72229456b89f315562b541e3806700f605e41f78597157e037433280c7010a0fdc2419135059a0344067809d00fa133200ac40708be1c5c47c8481054e0182001c0d701ee000c017828f002a00b422f800b0e2e23e41538071158212040e980618742381a00ac00b005a44bc22f802f051e00540398096802b000c03881d308be00bc147820d00c2467400a8a03063e037a030c1d308be018406f831f14a60d4450f40d7882a000a017c003082a000c038802e806f03dc016841108e228f41d58c34805f03dc0168ae100e62b5a001c10701ae00bc005827d164200bc06b810315be002c13e839d0222000c2238afc800700bc00180f7005a117c147837b09160c7c3fb8aa305521cf456682c504b200dc5394111805e2802081c107005e035c081800b04fa2c82081c0f7005a00bc1c680d7041a17141bd87f70e7a2b7c253810300162b34072c75b0d061a242e082a5021601941028163252a06bc07280c501d2131c049917282070a3c0c6402f820e002c017825b01ae116c23b855901ae040c07b802d08be00bc12d828f13ee111c1c282a900fe27c2081c00b01ee00b422f802f04b60a3c06b845b08ee040c280843f070a1254033810c8207117c12d828f143a0dec1c287ef0fee0a9c15487370e7a27e44f881a1106627a432c80bf8212062a017c00b0206035c08389f301ee00b422d8477022a2b54017810d152d00be15291a5010a111c22d847715ba11cc3f787370fe21ce43a887ed0f9a1fac3c983d7226a0b341f7809f00fe2afc3328251017e00bc35480350c360d141ab41038016041c07b802d02320dec3f7873701ae116c152820d0d9e11dc0858ad715ba18a4027850b157e062c53482b702120394164810302de05ac01e81a4821b0a94032875b0b82031404d837d0315042694690b10655041e897800a81ef015c00540d78016015c06b82a10b7e452c076c2b90b62030401e875a81af03dc076800b00ae00b422184b7225e035c082c5e315f903de076800b00ae00b42218ade81db002c5938ae101da015c016825b128a0dea076d12f033d03ae8978574811711240454037a52a049c01b40e3880e002a070c0671481035e2218a00819327cc3f68785051629fc6ff8e992272124a062c03d048503060f48850817f093c25640bda0fa007a052cb0b08222c5204bcaf5184e2c1a03cc2a30af21c5414680788117117c1854087896a1dca03fc2a308a605f4075407d88960a2200bc2a1002d00f640f803c80f31c541ba404588a20112038c165022101ae1ee8bc2809711940f14047889a0cb201ec287047900be1d7845f107a046a015c25d17a9002e0158a7f001604e4015800b07ae01ac01e804700222aac0178add01120eac1928ae108e61fbc39b807100961c5455f90af04a2199486c40718056002c1eb806b007a011c0088aab005e2b7404483ab064a2b8408b84730fd63d2457181d9019245848578197152e151c2f4855300fd00be1d584730fe21ce43f687cd0f0a02242ad853b06ae431416680f5074a00ba023c02b13e500f603c802b15bd00c620983c3091d00be0238034801700ac005811900f20044035802f006227cc124808907560c942398c410fda3f7416d840d186500c6017806b0056002c08c8079002200c40528adf081a11bc3f6803d15ae0eac0448aab15a618a416d8fdc807b288c51e8a390c520e8c16d835d1fb900c6008802f00d600ac005807901162b7c55588a513e62b7456b829501120eac038855b0fda1fbc2e183d3017202d424c87850f1e1f3439b80470b1e06440438357071600f40768abe805f00ac03c8091005e00ac005811900f2004420c803115be024423787ef0e6e00b45558ad7009e2afc1b88ad7009e2afc314815f15c62a5c3308f730d52097453440318022002c015807900d61064183811915be024423787f10ea21fb43c28aab114a27cc56e8ad7012e0a5404483ab0ab600c406280c3010e01f405c40a584e63c6a051cf231ece3a8204bc44701222aac56c8add15be2b5c1d4810d1c0901e60158a7f005601ac03c840f1e9a21343e88447012211ba03cc07900562b82048c45f15b101fe0088aab13e62b8c53482651f0a08da03cc15900d600ac03c858b1f62151c22f89f315ae022405f841715a501e620a807880fb02d402384d480f3004408b806b00562aac4f98ad715ba0a5404483ab0822156c29c87eb0fda1fc454b8f490f0a1ce43da82370baa02440ec406b8056002c56a402b805601ac546800b150627ac1d5809708e501ae015800b150601ac230845f152200b4088909d21362a3c5458a790556035a035c02b00162a0c4f583ab002229ec147844708e21fdc39e84a7066629f453c81cd15221ed479d8a8f184e2a2a015c06b0056004403e80c100f202f403f88270756029203fc4471402280c051825b0866189c4f68511041201fa060c07d00d6111c01582910022030405e80e10756177c48e82c5031a096c1b68b2881c302f450080e10f5a1f44139815081c3292c94889ed06da281205ec0bd09420eac5098b20817b28044ff825b01790306152845b088e) (ReplayFast.packedGroup 6 0x1a40178a3302522b2a017c45b02f60a8415a820509b614cc06a81310266029c12140138026038c010810716ce280433084bc802700bc36680030016038c897802100261fac02884df01b62892028ca1d22a5004e0068f490026384c4f7402f804203dc0168a010c4627ca004c465046a029c00440298af214ac0bd81e9252a4992010c0031409004e27989f2801306641de8459067a002491882ff08820b3c1e88050801b004c0068aa513da000c5538107152e008454c400d8016004c0018aa707ba003420382f71546188c54b402187560902009c02f056600a4006800b080e004c224842d0042041c20a810515bd0086009800b080e2b0423086c7004210443fb873d1c5210443f68f4b0fd63d2403983c70892002c150800303b22b545558e470c361b7472b848d04d20d22010caf504ca1fdc39e8e2915ad004e00584070566000c00981070042067c57f8ae104620eac37381cd0cd62aec2a88ace8043101c159858b00720084557816115710086010844715aa188c57e4021856611842168afd039e2b7a009c00b1582002c1508057080e000c283801304622c2c0528aff0fd60eac7a4802115c2073455d8e472092186c319806d091a132c16d924b15e1004e15984070a0e10b4230845b05ee098456f841d051e004c55c402f8052000c005840708be041c5808ae3088e0eac25a84711c121fdc39e800b001a17140018b2b09ae2ca457181a1010e29dc02a8abc805300340018a05056600bc4fc800b080e00a45018449085a1054500402f8016101c0018a050052280c22482a1082201cc3f68c6b13de3d2c33589f11c8e16244f94029880e000c50282f713e62804311842d13de111c8f189f6802b0eac0e6400d820e00340018b25005e2a8457d82650fee1cf400a8b231c522b7200ac0f7001a000c5928aa105662c4457d8447085a2c8401782650fee1cf40058aa10ff62adc01b8adc801b041c00a800301ee0334017802916022a9c038844722ba1fdc39e805f0016000c006828515a229dc8a38ae2805301f424e8029033d01f61ee8a99088e01f454b402988a6000c0148547054a380c23f407180062af4580844700fa2b8a00ac00301ee0334017850702861fac3fb8f490e7a01c404c849d002a017e02f8e2915c50056001802f0a0e03dc06681430fd63d243fb873d00e2026424e80118022000c3fd801515c62ca41b18ad080e3000c0bf850700fa01c47358a9680fb000c25a813e80e3000c5538ae3006f0a3c199402f800627fc4f68a0506fe041c4fb401580220a6c001845b2092484420d400380e200bc28c80710022478c00183dd006e0aac0388011080e00bc040807d08920a4c04880150209024601b807d052611240408071002200bc00a8a0080fb020401b80710022015c017807d0122417c20a8acf014a1fdc39e914703da29d2048c27d164d020600183dd006e0aac0388011080e117c271808080ab389402a408180fa00dc038801101221a6c017837301020a0402a8aff04ae1552048ca03010301c4017827d002100de038801123c6000c1ee80710022101c22f802f012211240408adf0e2e105401b80c915a9020603e869b157e000c1ee8071002200bc23483730b5e0204140870900aa29a412b9087230502460388011005e09f4570407d80e2168c017407180e2002c01781bd00ae01de15080ed0b7d01c600183dd0016101c03b8071005e01f456082ab1576178c557407d800627ba03bc27d005d01862e082b918e100be0308011005e1b3c15c92010b7e04b4709807d002205ec15c80771f361d6c2e08dff0cea1abc8da822703460c6a03ec061002200bc36782b9240216fc02b829b036214c4074807a80c3000c55b800b00c201c4001840708be44bc557856715750186083802f000603dc03e8bff14560eac030407d801600bc3da80f7000627bc1da810c80f71d6c2e080c480e3000c55540618016032c086402f800600bc005840700fa01c48f18003005e0f74005840700fa01ec030807108be0aac0cf80671c1211c43fb873d1bfe11a409b8acf228e29d44e480550c660a0411780f90d5e1c4203ec00b0a52018600183dd005e0aac005840700c201c403d807d23c6019a03ec00b080e382459380b704be095453a8221159d01ee22f82ab09c6280a038c3dd055627bc55d84f1156d0186005806123c60184017807100ce11cc005805700f6062c04785310fee1cf416282571392015407f828105d618dc23480fb17821a54388407180c200bc4fb89ff14020ea405b825500f627c2030c0030016101c22f805707ba00bc36789ef112e2ae455b83b5016e11cc22d825f04aa1fb43f887f708d244bc55487db0ea21cf455782b700fe0ccc2238ab104d609a41e3872d066e0d7419d8441016a02e404f807d00c2065c2a38163232a1262030c61b0c2212341ea82db01761352017c06101c6117c0388003001603ac56e89f3076a11c43f887390fda3d2c0178aab15c22b542ab80ab0db217542c7861b09f211a415789c910ae07cc534828120ba04ba038c071005f041c017406180062aac8f1800a805f000c1ee800b080e0a8401780eb15c20dec56e87ed0fe21f343a8873900c20f5c8d2808515be27cc56a8067016a02e42ab83ef013e21641d2836e80c3101c075837b0fda3d2c2848adf15ae038456a402f8016)))) (q (q (ReplayFast.packedGroup 6 0xfc0924031800230a40188ef11855009e000801100420004008800b002e303c013803d00020a5c8df80350072049415f8c1f007f107c0aa403d8002005c607802f0016004414b800d07d646fc03b81211c8a0b02013c00114b6293451a8627089e144a00bc0010022005c010c6271635005e006802f002e002c00886d5002600840008211096600d458d8001052e29c40c4802715d6104c58281231d6a09b43c8403580022a2200bc011002e189c0008b1a802f0004009802f0016004436a800d002e00d401082110072000457c40398abe02242558f4c804307ac09380210e3e3bac0b691590c26148c327403580020a5c5df8bb504b6113c59e86dc80630ab451740178002003415a802f0016004414b82a102f6005c26d861d00620844720844f18e6188c63a4031a52a049c1c38074805f004400086d50e4a00a605089fc804f034c0158783107d00862d882b903d6049c0da862b03ba1a24129814a802f00341f580768023000458e80010022002c01080691591004600080210016118c008800d002e045c013801315122c6401782ad14621e943d58f490ea21bdc37c86590b1e00a2017c001151207d40a78a70805300040938f712292026c575818b07661fe200bc00d08b6005c008402780ba04d433e8246804300040088b1d000200343da8b1e803709840504017816200ba008c0010022002c3118b1a802300044c38013002e2c7c000801b163a00340058001237e0a940cd875b08d2196458d8ac916322a2413187a50f4e1eac3d487930f0a1f343a887390e6e08ec02780d1160a06548d28af9010a004200dc001163a045c000800b1636096c00682a508b609e458c83eb0eb611a43448027004206548d28af9010a006c1d6873a804f00045448b19163607d40138a708037006c2e08030804f0d547ba40218eb61a0c234845b03ae0f542208343028e0b242a940178002004c58f8001002e2c740068001181e16fc0fb82b902f60a841f5875b0b8201ec32c803d03ba026c0c581e7034e02140cb861b00160a3c16287a70f561ea43c787510e6e086c0598b1b1c5a29c200bc00d002e01448ce4017801a0fac03c807f01c9005600082ab008e3022006c00d002a0016000800513f900560008ab4801b005420a800b001a00040e38b3516090056000801500162c6c3118b1e802b0004005800d052e1b540e38a9f1636189c12d85db108a107c22787a915f21cdc8978a8902aa2b243548659056e014a006c001153e000458e8001001a002c00980150c462c6c171858b1f620bdc57c8b050a8e2a2404490a9082e1e246328aea802b00041558b1f04fa02b438a8a8915f242b4044854721521e143d3826303c22c6a009c00113f900360068001163900360068001153d004607a855b075a0e9411b8357006a02e2006c00100160a3c006846308ea2c62006c00100162c7c4fe8b1901421c4c58d80fd0f521cdc0068ac90236013c575841316090036005800116322c7c4fe80a10e262c6c07e87a90e6e1e9c3c282a5051e083400681f1022e2a240b9849f15f2004458291a5008a0214167804d21460622008c001041a045c12d86290a161ab484f8a70801b000415b807f160a18a4419850b0cb202fc538400b80022b6a004c33d208d000e2d980088003004c0058011225e00840718003033e000400683ab09ee2bfa006c2ad0dce19ac27b8ace80030054010800d0016000c0bd82a1000213dc55d40158042038c0058003033e01a400b80151585005e006805100ce0732001c00b004e000c00b84470a0e00e455740178016000c17b8017004e008415680e3085a00a41d58afc8007005c0138021055a002c00180670052111c2838aaf082a137a014c00b01c61b9c216866b159a1fec5544017804e116c3668021055a003400582a11c262abc22383ab1bf2163c0148016804f008415680e308be003400580690c46009c5618acd088e083c09f8aca804f083422d800b0542015c00682b500aa0984054852b05f200a401f906d0f3a0422010c1070041000682480010a9d0086010802701c6017c0018ad503b2332c132405f801601440064027801a002c02f80e308be05ec150800300ce11c456e8ad515c21fac3f684a30aae3d247a58aab1cae076430d82228043002c897800d0016017c22d82a100da02a429582f915aa131c04783ab0042009a036c05f00ce0154013405f888e2b52013c0e308be000c23887eb1e920762008c00b000600448978b008023038c22f800d001605ec0098003088e0eac23887ed0fee3d2c39e8ae300222cac2dc84a90a8e2c940f4802700be2af4709852115a2451c53b405f81c6000c045807303f22ca2008c003001a002c071844708be004c1d5847115c61fdc39e82a108b60044054852b05ee0be42638b29011e06840108a7715a215142538abc8023000c00680e3088e117c00983ab08e22b8c3fb873d00222af414780170351015600b800c80a30a84028402182f60ad426d80750041005e22d800b005e02c400b4051810616cc010c1e902f60ad426d80c1026a081c06c81ac802f002c0bd8003056a00bc2428723002d004e009800d0016038c0288055004227cc4f78a0301ce11244f8866b021d015600580510ff627ba028c051082a03c40714051801a002c107845b016227cc20a80e3001600348978021143a) (ReplayFast.packedGroup 5 0x17c42fd840d08b6062c16581970c3602148158001023e004c00582c50f4e0094018c00115f22c141d382db08963f72012c00115d5008600081171ece163438f81bf0716303c7828ef51c663c2478783151dfe133c01d834b03890026003800d005a1034204800f001200041c98c0f005a1194001802102de148c2fa85e90eba130401282190e3d00960008c0f0b8a065c30d8024804300042d98465036e171408b8f670b1a1c7c0df8e511bb63bd478786f3004601242ce83ff102e3be43e3830d05e5002600385c5001a00b42068409001e00240b3816f09d217d42f485dd00420e2c26982cb032e186c017c001023e0092014c001145228fc12d8a5a804f00046188bf704b6317a012c00120ea39dc75e8eb91b860c5c1db40219d1e016c7d040098002045c2c6871f037e10c46078ec4800f00040148001001a00b4206800f0d2e1c9439181170012001c0fa85370037000475f8e7b1c5e0fa41098bec8013119c08b845b003607c415c83c102d607243ad85c107fe0fec00485a08037059c1ca816e802f00045c98b9716a62d2c2688b84801f0034016840f001d004600080f3004a2db2007c001002e006c38f800f001a00b4009801100a2303c00ec409037e3cd200dc017001e0a84006802d0af605ec7cd914d0eb607a40c786870d0201842f783b8802f004c000845b002e003c006802d02f60a84041801b0002003c897800d005a0a8413e8065086e1d6c60781850d0e1a040c3840d008206bc22e8653003a0f0c2cf85ad098e050400383611de63bf4781834b16f5006e09e854103d215e405485b324ca040426381df0812194c30980bc801f004c00780111582003c0058001038e006a00fc00104e9006e55a8b1d16360e6c57c400fa25e003a00bc0010035003e0008017181e003c0058ab5153e2c6c56481b9163d003e0008017181e0034016801304fa002c55a8a9f16362b2458c818b00022be41d680370f561ce42cb87a90e6e1d443d3878f0f4a05e404291350812027404f8b05089618a40ba82bd219a3f74061800e802f003401684090002005c2a080410c36002c006802d0316024c047859b003e0c0455a8a9f1636096c01b87a90e6e000420686ad03062baa00bc00d005a116c204827d07161a2c15b810b008616ec03783d108ba06bc0a384c7048a0a840d981ad021207ca008c00106d100360028001156a00040068017001600448df8ac9049a009a006c001002e0034005801100423cec30e901514e20964013c12302ed0086000800d00221b54009919d07b1005e000800b00220a5c006802f002e303c01384b3237e00d415f87a51e9200c40108297057e)) (q (ReplayFast.packedGroup 4 0x4c2f981c30021004e00b801907fa16cc1bb804b0605002e01581ef0036370c36b8016801305bc2f980f30049000e0008007001a00b42068409001200ac0018feb002616340df8ec480070004004802b000e0034016840d0812003c001858d0e3e06fc7828ddb08ce002c011865907fe3be41898c3109de317a005c1ef1d89000e0048007001a00b42068409001e116c0c581170596002c04280210be217ec190861b000500ae00083e9188e2fb412e8b628007000c000802b07d200d4013402b805e00d416287a70f521cdc01880011452296c0158a0e806b00045d58a3f17da2d8c61b80ef074e018a017c00117622fdc5b68c5101de054c031834b1d01008634b801700320ff41fc83ff0b660e2417f901920ee39e4371856d00b1005e0008c3117622fdc0a78b6c802717a41648197219614d2005c00f001207bc006802d0812062c0038715054a002c009861b032e48742ec91f707320ffc8418247025e005a009c00f001207bc006802d081210341658117000e1714017800b801e00240f7800d005a102420682cb08b61a5c80c80190049002600080070b8a00340168409001e051400481eb0be217dc2f285fb004205ac005858d0e3e06fc1c58c0f1d1e3c147288ddb1e123c3c77f8ef9094a012423c400b800e0024006802d0812) (q (ReplayFast.packedGroup 3 0x3c4c0518c0f00562e548ac80108027000420481bf0b1a103400980271e4637c418b8f310bf2007a009c0010039002e00080090006001c006802d081a1024007845b054a062c16590af215a0d3c0a4808d2196175c2f580331fe6002c0da8524801747dc00580af0051002e0008ef71e0202bc6ee8317148d00260008003001a00b42068409001e00242c681bf00160b647b380131e26303c2a9802a802700040df858d001e3c4c71d80a3042600460358bed18060054605400b9e26009c7918f37063237c2004c003000e0034016840d0812003c366845b054a045c16590af215a0234865805900660f4430980090016) (ReplayFast.packedGroup 1 0xa0034016840f0002003c006802d0812103400380030012002c2c681bf00260b643ae84bb08b20bb404a80dd04f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33275 : (runProg 6 (evenMask 217) (s33275,get4 s33275 0) p33275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z5624,Z2229,Z2229⟩,⟨Z2889,(R Z7058 u75 75),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2502 49),(R Z5845 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3037,(R Z7512 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z921,Z4311,Z921,Z921⟩,⟨(R u103 Z1809 103),(R (R Z5284 u15 15) u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2642,(R Z6276 u75 75),Z2642,Z2642⟩,⟨Z3246,(R (R Z7711 u64 64) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4550 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2011 103),Z5388,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2780,Z6624,Z2780,Z2780⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4825 u72 72),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),Z5694,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2953,(R Z7144 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4207 u15 15) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5231 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2521 113),(R Z5992 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3061,(R Z7565 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z959,Z4372,Z959,Z959⟩,⟨Z1845,(R (R Z5307 u15 15) u79 79),Z1845,Z1845⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨(R (R Z3314 u96 96) u112 112),Z7761,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1133,Z4608,Z1133,Z1133⟩,⟨Z2030,(R Z5426 u112 112),Z2030,Z2030⟩,⟨(R Z2813 u39 39),(R Z6712 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z4856 u72 72) u96 96),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5736 u96 96),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2987,(R Z7323 u75 75),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R (R Z4232 u15 15) u79 79),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5248 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u108 Z3095 108),(R (R Z7638 u24 24) u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z986,Z4443,Z986,Z986⟩,⟨(R u109 Z1906 109),(R Z5335 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z6488 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3352,(R Z7850 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z1172 u24 24),Z4691,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2068,(R Z5502 u112 112),Z2068,Z2068⟩,⟨(R u103 Z2833 103),(R (R Z6817 u64 64) u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1437 u12 12),(R (R Z5193 u15 15) u79 79),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2385 45),(R Z5782 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3005,(R Z7368 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4253,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R (R Z5266 u15 15) u79 79) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3183,(R (R Z7677 u24 24) u64 64),Z3183,Z3183⟩⟩,⟨⟨Z1019,Z4504,Z1019,Z1019⟩,⟨Z1961,(R Z5366 u96 96),Z1961,Z1961⟩,⟨Z2755,Z6552,Z2755,Z2755⟩,Z3422⟩,⟨⟨Z1198,Z4727,Z1198,Z1198⟩,⟨(R u108 Z2164 108),(R Z5580 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2873,(R (R Z6847 u64 64) u68 68),Z2873,Z2873⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1299 93),(R (R Z4788 u72 72) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5644 u112 112),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2893,(R Z7063 u75 75),Z2893,Z2893⟩⟩,⟨⟨Z263,(R (R Z4192 u15 15) u79 79),Z263,Z263⟩,⟨(R u93 Z1495 93),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z5864 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3043,(R (R Z7521 u64 64) u92 92),Z3043,Z3043⟩⟩,⟨⟨Z926,(R Z4328 u96 96),Z926,Z926⟩,⟨Z1819,(R (R Z5295 u15 15) u79 79),Z1819,Z1819⟩,⟨Z2647,(R (R Z6292 u64 64) u75 75),Z2647,Z2647⟩,⟨Z3258,(R Z7724 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1105,Z4576,Z1105,Z1105⟩,⟨(R u103 Z2016 103),Z5401,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,Z6664,Z2784,Z2784⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1358 u74 74),(R (R Z4833 u72 72) u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2306 45),(R Z5699 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2962,(R (R Z7180 u74 74) u75 75),Z2962,Z2962⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z4211 u15 15) u79 79) u96 96),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1554 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z6012 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7577 u24 24) u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z968,Z4396,Z968,Z968⟩,⟨Z1850,(R (R Z5311 u15 15) u79 79),Z1850,Z1850⟩,⟨Z2672,Z6444,Z2672,Z2672⟩,⟨Z3319,(R Z7786 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1140,Z4619,Z1140,Z1140⟩,⟨Z2044,(R Z5449 u112 112),Z2044,Z2044⟩,⟨Z2818,(R (R Z6770 u68 68) u75 75),Z2818,Z2818⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4864 u72 72),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2991,(R (R Z7335 u24 24) u75 75),Z2991,Z2991⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4238 u15 15) u79 79),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6100 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7643 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z992,(R Z4452 u112 112),Z992,Z992⟩,⟨Z1930,Z5345,Z1930,Z1930⟩,⟨Z2736,(R Z6500 u92 92),Z2736,Z2736⟩,Z3373⟩,⟨⟨Z1180,(R Z4700 u112 112),Z1180,Z1180⟩,⟨(R u45 Z2089 45),Z5526,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2843,(R (R Z6821 u24 24) u68 68),Z2843,Z2843⟩,Z3651⟩⟩,⟨⟨⟨Z160,(R Z3998 u72 72),Z160,Z160⟩,⟨(R u29 Z1471 29),(R (R (R Z5197 u15 15) u79 79) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5799,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3015,(R (R Z7387 u64 64) u75 75),Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4272 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R (R Z5271 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6212 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3205,(R Z7685 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4513 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1969,Z5373,Z1969,Z1969⟩,⟨Z2763,(R Z6568 u64 64),Z2763,Z2763⟩,Z3430⟩,⟨⟨Z1231,(R (R (R Z4768 u15 15) u72 72) u79 79),Z1231,Z1231⟩,⟨(R Z2187 u74 74),Z5595,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2877,(R (R Z6862 u64 64) u68 68),Z2877,Z2877⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R Z4798 u72 72),Z1317,Z1317⟩,⟨(R u108 Z2282 108),(R Z5661 u96 96),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u113 Z2927 113),(R (R Z7067 u64 64) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4198 u15 15) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1502 29),(R (R Z5221 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z5956 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3047,Z7541,Z3047,Z3047⟩⟩,⟨⟨Z931,(R Z4352 u112 112),Z931,Z931⟩,⟨Z1825,(R (R Z5299 u15 15) u79 79),Z1825,Z1825⟩,⟨Z2651,Z6380,Z2651,Z2651⟩,⟨Z3263,(R (R Z7729 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z1118 u24 24),Z4588,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5408 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2789,Z6680,Z2789,Z2789⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,(R (R Z4838 u72 72) u96 96),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z5712 u96 96) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2973,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2973,Z2973⟩⟩,⟨⟨Z366,(R (R Z4218 u15 15) u79 79),Z366,Z366⟩,⟨(R u29 Z1566 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3080,(R Z7611 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z972,Z4418,Z972,Z972⟩,⟨(R u108 Z1858 108),Z5317,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2676,(R (R Z6452 u24 24) u92 92),Z2676,Z2676⟩,⟨Z3327,(R Z7816 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1145,Z4659,Z1145,Z1145⟩,⟨Z2048,(R Z5468 u112 112),Z2048,Z2048⟩,⟨Z2822,(R Z6798 u68 68),Z2822,Z2822⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1417,(R Z4873 u72 72),Z1417,Z1417⟩,⟨(R u109 Z2360 109),(R Z5756 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2995,(R (R Z7350 u75 75) u92 92),Z2995,Z2995⟩⟩,⟨⟨Z532,(R (R Z4243 u15 15) u79 79),Z532,Z532⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5257 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6132,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7659 u24 24) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z999,Z4476,Z999,Z999⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨Z2745,(R Z6520 u92 92),Z2745,Z2745⟩,Z3395⟩,⟨⟨Z1184,(R Z4708 u112 112),Z1184,Z1184⟩,⟨(R u109 Z2121 109),(R Z5532 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6828 u24 24) u64 64) u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4014 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z5203 u15 15) u79 79) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5807 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3028,Z7493,Z3028,Z3028⟩⟩,⟨⟨Z896,Z4280,Z896,Z896⟩,⟨Z1765,(R (R Z5275 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z6228 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3209,(R Z7689 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z1042,(R Z4528 u96 96),Z1042,Z1042⟩,⟨Z1974,Z5379,Z1974,Z1974⟩,⟨Z2771,Z6588,Z2771,Z2771⟩,Z3495⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z4772 u15 15) u72 72) u79 79),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2209,(R Z5606 u96 96),Z2209,Z2209⟩,⟨Z2881,(R (R Z6882 u64 64) u68 68),Z2881,Z2881⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R (R Z4815 u72 72) u96 96),Z1327,Z1327⟩,⟨(R (R u108 Z2289 108) u112 112),Z5669,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z2942,(R (R Z7107 u24 24) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4202 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1509 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z5976 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3051,(R Z7545 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4362,Z936,Z936⟩,⟨Z1834,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1834,Z1834⟩,⟨Z2660,(R Z6408 u92 92),Z2660,Z2660⟩,⟨Z3301,(R Z7740 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z1124,(R Z4603 u112 112),Z1124,Z1124⟩,⟨(R u103 Z2026 103),Z5412,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2796,Z6696,Z2796,Z2796⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1382,(R (R Z4849 u72 72) u96 96),Z1382,Z1382⟩,⟨(R u109 Z2320 109),(R Z5721 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2982,(R Z7285 u74 74),Z2982,Z2982⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4227 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1594 93),(R (R Z5244 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R Z6056 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u108 Z3086 108),(R (R Z7633 u24 24) u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z982,(R Z4428 u96 96),Z982,Z982⟩,⟨(R u45 Z1879 45),Z5326,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2680,(R Z6472 u24 24),Z2680,Z2680⟩,⟨Z3335,(R Z7842 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z1161,Z4671,Z1161,Z1161⟩,⟨(R Z2053 u39 39),(R Z5494 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2829 103),(R (R Z6806 u24 24) u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1424,(R Z4893 u72 72),Z1424,Z1424⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5774 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2999,(R Z7364 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4248 u15 15) u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1712,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R (R Z6172 u74 74) u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3179 u64 64),(R Z7673 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1009,(R Z4496 u112 112),Z1009,Z1009⟩,⟨Z1948,Z5361,Z1948,Z1948⟩,⟨Z2749,(R (R Z6532 u64 64) u92 92),Z2749,Z2749⟩,Z3413⟩,⟨⟨Z1193,Z4719,Z1193,Z1193⟩,⟨Z2156,(R Z5554 u112 112),Z2156,Z2156⟩,⟨Z2868,(R (R Z6834 u68 68) u92 92),Z2868,Z2868⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4034 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1484 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),(R Z5838 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3032,(R Z7504 u24 24),Z3032,Z3032⟩⟩,⟨⟨Z906,(R Z4296 u112 112),Z906,Z906⟩,⟨(R Z1791 u39 39),(R (R (R Z5280 u15 15) u79 79) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R (R Z6252 u75 75) u92 92),Z2628,Z2628⟩,⟨(R Z3235 u64 64),(R Z7702 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4540 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2007 103),Z5384,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2775,Z6608,Z2775,Z2775⟩,Z3501⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2217 108),Z5614,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2885,(R Z7054 u75 75),Z2885,Z2885⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2241 u75 75),(R Z5633 u112 112),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2890,(R Z7059 u75 75),Z2890,Z2890⟩⟩,⟨⟨(R Z244 u77 77),(R Z4046 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1490 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z5846 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3038,(R Z7514 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨(R u103 Z1810 103),(R (R Z5292 u15 15) u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2644,(R Z6280 u75 75),Z2644,Z2644⟩,⟨Z3247,(R Z7718 u92 92),Z3247,Z3247⟩⟩,⟨⟨Z1091,Z4556,Z1091,Z1091⟩,⟨(R u103 Z2012 103),Z5389,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2781,(R Z6628 u64 64),Z2781,Z2781⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1355 u92 92),(R (R Z4827 u72 72) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2303 45),Z5696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2957,(R Z7162 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4208 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1535 93),(R (R Z5232 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R Z5996 u68 68),Z2522,Z2522⟩,⟨Z3067,(R (R Z7567 u24 24) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z960,Z4374,Z960,Z960⟩,⟨(R u108 Z1846 108),(R (R Z5308 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2667,Z6432,Z2667,Z2667⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7767 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1134,Z4610,Z1134,Z1134⟩,⟨Z2041,(R Z5438 u112 112),Z2041,Z2041⟩,⟨Z2815,(R (R Z6736 u24 24) u68 68),Z2815,Z2815⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u92 92),(R (R Z4857 u72 72) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,(R Z5737 u96 96),Z2329,Z2329⟩,⟨Z2988,(R Z7324 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z469,(R (R (R Z4234 u15 15) u79 79) u112 112),Z469,Z469⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5249 u15 15) u79 79),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6080,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3100 u92 92),(R (R Z7639 u24 24) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z988,(R Z4449 u112 112),Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5340,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R (R Z6489 u24 24) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3355,(R Z7852 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z1175,(R Z4695 u112 112),Z1175,Z1175⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5516 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2835,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2835,Z2835⟩,Z3645⟩⟩,⟨⟨⟨Z147,(R (R (R Z3984 u15 15) u72 72) u79 79),Z147,Z147⟩,⟨(R Z1438 u12 12),(R (R Z5194 u15 15) u79 79),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2394 45),Z5786,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3006,(R (R Z7369 u64 64) u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4260,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z6196 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3195,(R Z7680 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z1022,Z4506,Z1022,Z1022⟩,⟨Z1962,(R (R Z5368 u96 96) u112 112),Z1962,Z1962⟩,⟨Z2756,Z6556,Z2756,Z2756⟩,Z3424⟩,⟨⟨Z1199,Z4728,Z1199,Z1199⟩,⟨(R u108 Z2165 108),Z5588,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2874,(R Z6848 u68 68),Z2874,Z2874⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3801,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,(R Z4789 u72 72),Z1304,Z1304⟩,⟨(R u108 Z2276 108),(R Z5645 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u49 Z2895 49),(R Z7064 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4194 u15 15) u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1497 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z5865 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3044,Z7523,Z3044,Z3044⟩⟩,⟨⟨Z927,Z4336,Z927,Z927⟩,⟨Z1821,(R (R Z5296 u15 15) u79 79),Z1821,Z1821⟩,⟨Z2648,Z6352,Z2648,Z2648⟩,⟨Z3259,(R Z7725 u92 92),Z3259,Z3259⟩⟩,⟨⟨Z1114,Z4584,Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R Z5403 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,Z6668,Z2785,Z2785⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4834 u72 72),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2312 45),(R Z5701 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2964,(R Z7207 u74 74),Z2964,Z2964⟩⟩,⟨⟨Z354,(R (R (R Z4212 u15 15) u79 79) u96 96),Z354,Z354⟩,⟨(R u29 Z1555 29),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R Z6016 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7580 u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z969,(R Z4402 u112 112),Z969,Z969⟩,⟨(R u108 Z1852 108),(R (R Z5312 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2673,(R Z6448 u64 64),Z2673,Z2673⟩,⟨Z3320,Z7789,Z3320,Z3320⟩⟩,⟨⟨Z1142,Z4620,Z1142,Z1142⟩,⟨Z2045,(R (R Z5459 u96 96) u112 112),Z2045,Z2045⟩,⟨(R u103 Z2819 103),(R Z6793 u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1412 u75 75),(R Z4869 u72 72),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2334 45),(R Z5750 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2992,(R (R (R Z7342 u24 24) u64 64) u75 75),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4239 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5254 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,(R Z6108 u75 75),Z2574,Z2574⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7646 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z993,Z4458,Z993,Z993⟩,⟨Z1936,(R Z5347 u112 112),Z1936,Z1936⟩,⟨Z2737,(R Z6504 u92 92),Z2737,Z2737⟩,Z3382⟩,⟨⟨Z1181,(R Z4704 u112 112),Z1181,Z1181⟩,⟨(R u109 Z2110 109),(R Z5527 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,(R (R Z6823 u24 24) u68 68),Z2846,Z2846⟩,Z3656⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4000 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1472 29),(R (R Z5198 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5800,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3018,(R Z7390 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4273,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R (R (R Z5272 u15 15) u79 79) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z6216 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3206,(R (R Z7686 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4516 u96 96),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1971,Z5375,Z1971,Z1971⟩,⟨Z2764,Z6572,Z2764,Z2764⟩,Z3488⟩,⟨⟨Z1234,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1234,Z1234⟩,⟨Z2189,(R Z5601 u96 96),Z2189,Z2189⟩,⟨Z2878,(R Z6869 u68 68),Z2878,Z2878⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R (R Z4802 u72 72) u96 96),Z1321,Z1321⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5666,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u113 Z2928 113),Z7087,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4199 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R Z5960 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3048,Z7542,Z3048,Z3048⟩⟩,⟨⟨Z932,Z4356,Z932,Z932⟩,⟨Z1828,(R (R Z5300 u15 15) u79 79),Z1828,Z1828⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3291,(R (R Z7731 u64 64) u92 92),Z3291,Z3291⟩⟩,⟨⟨(R Z1119 u24 24),Z4595,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2023 103),(R Z5409 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2791,Z6684,Z2791,Z2791⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,(R Z4840 u72 72),Z1370,Z1370⟩,⟨(R u109 Z2316 109),(R Z5715 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2976,(R (R Z7245 u74 74) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4219 u15 15) u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1568 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6032,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u108 Z3081 108),(R Z7622 u64 64),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z979,Z4422,Z979,Z979⟩,⟨(R u108 Z1861 108),Z5318,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2677,(R Z6456 u24 24),Z2677,Z2677⟩,⟨Z3328,(R Z7817 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1146,Z4663,Z1146,Z1146⟩,⟨Z2049,Z5471,Z2049,Z2049⟩,⟨(R u103 Z2823 103),(R Z6800 u68 68),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1418,(R Z4874 u72 72),Z1418,Z1418⟩,⟨(R u109 Z2361 109),Z5757,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2996,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4244 u15 15) u79 79),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6148,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7661 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1003,Z4487,Z1003,Z1003⟩,⟨Z1945,(R Z5358 u112 112),Z1945,Z1945⟩,⟨Z2746,(R Z6524 u92 92),Z2746,Z2746⟩,Z3397⟩,⟨⟨Z1186,Z4711,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R Z5533 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6829 u68 68) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4023 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z5205 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5808 u112 112),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3029,Z7495,Z3029,Z3029⟩⟩,⟨⟨Z900,Z4288,Z900,Z900⟩,⟨(R Z1787 u39 39),(R (R Z5276 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3211,(R Z7691 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4534 u96 96) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5380,Z1975,Z1975⟩,⟨Z2772,Z6592,Z2772,Z2772⟩,Z3496⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R Z2210 u44 44),Z5608,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2882,(R (R Z6981 u24 24) u64 64),Z2882,Z2882⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,(R Z4819 u72 72),Z1329,Z1329⟩,⟨(R u45 Z2297 45),Z5670,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,(R Z7112 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z300,(R (R Z4203 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1531 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z5980 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3052,Z7552,Z3052,Z3052⟩⟩,⟨⟨Z941,Z4364,Z941,Z941⟩,⟨Z1837,(R (R (R Z5304 u15 15) u79 79) u112 112),Z1837,Z1837⟩,⟨Z2661,Z6412,Z2661,Z2661⟩,⟨(R Z3311 u112 112),Z7742,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1125,(R Z4604 u112 112),Z1125,Z1125⟩,⟨(R u103 Z2027 103),Z5416,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),(R Z6700 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1383,(R (R Z4850 u72 72) u96 96),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z5722 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,(R (R Z7291 u64 64) u74 74),Z2983,Z2983⟩⟩,⟨⟨Z406,(R (R Z4228 u15 15) u79 79),Z406,Z406⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5245 u15 15) u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2551 113),(R Z6060 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3089,(R (R Z7634 u24 24) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z983,Z4434,Z983,Z983⟩,⟨(R u45 Z1880 45),Z5328,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R Z6476 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3337,Z7844,Z3337,Z3337⟩⟩,⟨⟨Z1167,(R Z4675 u112 112),Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z5498,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2830 103),(R (R Z6807 u68 68) u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1426,(R (R Z4895 u72 72) u112 112),Z1426,Z1426⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5778,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3000,(R Z7365 u75 75),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4250 u15 15) u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1723,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z6180 u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3180 u64 64),(R Z7674 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1010 u24 24),Z4498,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1950,Z5362,Z1950,Z1950⟩,⟨Z2750,Z6536,Z2750,Z2750⟩,Z3417⟩,⟨⟨Z1195,Z4720,Z1195,Z1195⟩,⟨(R Z2157 u44 44),(R Z5572 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2870,(R (R Z6836 u68 68) u92 92),Z2870,Z2870⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4036 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1485 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),Z5842,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3033,(R Z7506 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z907,Z4300,Z907,Z907⟩,⟨(R u103 Z1796 103),(R (R Z5281 u15 15) u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2633,(R Z6256 u75 75),Z2633,Z2633⟩,⟨Z3242,(R (R Z7704 u64 64) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4542 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2008 103),(R Z5385 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2776,Z6612,Z2776,Z2776⟩,Z3503⟩,⟨⟨(R u29 Z1261 29),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2218 108),Z5618,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2886,(R Z7055 u75 75),Z2886,Z2886⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2270 108),(R Z5638 u112 112),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2891,(R Z7060 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z247,(R Z4047 u72 72),Z247,Z247⟩,⟨(R u93 Z1492 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z5853 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3041,(R Z7516 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z923,Z4318,Z923,Z923⟩,⟨Z1815,(R (R (R Z5293 u15 15) u79 79) u112 112),Z1815,Z1815⟩,⟨Z2645,(R Z6284 u75 75),Z2645,Z2645⟩,⟨Z3254,(R Z7720 u92 92),Z3254,Z3254⟩⟩,⟨⟨Z1095,Z4568,Z1095,Z1095⟩,⟨(R u103 Z2013 103),(R Z5398 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,Z6656,Z2782,Z2782⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4829 u72 72),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2304 45),Z5697,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2958,Z7165,Z2958,Z2958⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4209 u15 15) u79 79) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5233 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2523 49),(R Z6000 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7570 u24 24),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z962,(R Z4378 u96 96),Z962,Z962⟩,⟨Z1847,(R (R Z5309 u15 15) u79 79),Z1847,Z1847⟩,⟨Z2669,Z6436,Z2669,Z2669⟩,⟨(R (R Z3316 u96 96) u112 112),Z7770,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1135,Z4616,Z1135,Z1135⟩,⟨Z2042,Z5441,Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R (R Z6747 u64 64) u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4859 u72 72),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2989,(R (R Z7333 u24 24) u75 75),Z2989,Z2989⟩⟩,⟨⟨Z479,(R (R (R Z4235 u15 15) u79 79) u112 112),Z479,Z479⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5251 u15 15) u79 79),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6084,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7640 u24 24) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z989,(R Z4450 u112 112),Z989,Z989⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5342,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R (R Z6492 u24 24) u64 64),Z2731,Z2731⟩,Z3357⟩,⟨⟨Z1177,(R Z4696 u112 112),Z1177,Z1177⟩,⟨Z2083,(R Z5521 u96 96),Z2083,Z2083⟩,⟨Z2840,(R (R Z6819 u24 24) u68 68),Z2840,Z2840⟩,Z3647⟩⟩,⟨⟨⟨Z148,(R Z3990 u72 72),Z148,Z148⟩,⟨(R u29 Z1468 29),(R (R Z5195 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5797 u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3009,(R Z7371 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R (R Z5268 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2603 113),(R Z6200 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3196,(R (R Z7681 u24 24) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z1028,Z4510,Z1028,Z1028⟩,⟨Z1963,(R Z5370 u96 96),Z1963,Z1963⟩,⟨Z2757,Z6560,Z2757,Z2757⟩,Z3427⟩,⟨⟨Z1200,Z4730,Z1200,Z1200⟩,⟨(R u108 Z2173 108),Z5592,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2875,(R (R Z6855 u64 64) u68 68),Z2875,Z2875⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,(R Z4790 u72 72),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5654 u96 96),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2916,(R Z7065 u75 75),Z2916,Z2916⟩⟩,⟨⟨Z270,(R (R Z4195 u15 15) u79 79),Z270,Z270⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5219 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2510 113),(R Z5866 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3045,Z7531,Z3045,Z3045⟩⟩,⟨⟨Z929,Z4343,Z929,Z929⟩,⟨Z1822,(R (R Z5297 u15 15) u79 79),Z1822,Z1822⟩,⟨Z2649,(R Z6356 u24 24),Z2649,Z2649⟩,⟨Z3260,(R (R Z7726 u64 64) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z1116 u24 24),Z4585,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2020 103),Z5405,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2786,(R Z6672 u64 64),Z2786,Z2786⟩,Z3536⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z1360,(R Z4835 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5702,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2965,(R (R (R Z7227 u24 24) u74 74) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z357,(R (R Z4215 u15 15) u79 79),Z357,Z357⟩,⟨(R u29 Z1557 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z6020 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7582 u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z970,(R Z4404 u112 112),Z970,Z970⟩,⟨(R u108 Z1855 108),Z5315,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,(R (R Z6449 u24 24) u92 92),Z2674,Z2674⟩,⟨Z3325,(R Z7807 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1143,Z4651,Z1143,Z1143⟩,⟨Z2046,(R Z5461 u96 96),Z2046,Z2046⟩,⟨Z2820,(R (R Z6794 u24 24) u68 68),Z2820,Z2820⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1414,(R (R Z4871 u72 72) u112 112),Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R Z5751 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2993,(R (R Z7344 u75 75) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4240 u15 15) u79 79),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5255 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6120,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7651 u24 24) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z997,Z4466,Z997,Z997⟩,⟨Z1937,Z5353,Z1937,Z1937⟩,⟨Z2742,(R Z6512 u92 92),Z2742,Z2742⟩,Z3385⟩,⟨⟨Z1182,(R Z4706 u112 112),Z1182,Z1182⟩,⟨(R u109 Z2115 109),Z5529,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,(R (R Z6824 u24 24) u68 68),Z2852,Z2852⟩,Z3672⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4006 u72 72) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5199 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5802 u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3023,(R Z7489 u24 24),Z3023,Z3023⟩⟩,⟨⟨Z883,Z4276,Z883,Z883⟩,⟨Z1762,(R (R Z5273 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R Z6220 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3207,(R (R Z7687 u24 24) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4518 u96 96),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1972,(R Z5377 u112 112),Z1972,Z1972⟩,⟨Z2768,Z6580,Z2768,Z2768⟩,Z3489⟩,⟨⟨Z1240,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1240,Z1240⟩,⟨Z2205,(R (R Z5603 u96 96) u112 112),Z2205,Z2205⟩,⟨Z2879,(R (R Z6873 u64 64) u68 68),Z2879,Z2879⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R Z4811 u72 72),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5667 u112 112),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u113 Z2933 113),(R Z7094 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4200 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),(R (R Z5223 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3049,Z7543,Z3049,Z3049⟩⟩,⟨⟨Z933,Z4358,Z933,Z933⟩,⟨Z1830,(R (R Z5301 u15 15) u79 79),Z1830,Z1830⟩,⟨Z2653,(R Z6400 u64 64),Z2653,Z2653⟩,⟨Z3292,(R (R Z7732 u64 64) u92 92),Z3292,Z3292⟩⟩,⟨⟨(R Z1121 u24 24),Z4596,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2024 103),(R Z5410 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2792,(R Z6688 u64 64),Z2792,Z2792⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1375,(R (R Z4844 u72 72) u112 112),Z1375,Z1375⟩,⟨(R u109 Z2318 109),(R Z5718 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2978,(R (R (R Z7247 u64 64) u74 74) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4220 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6036 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3083,Z7625,Z3083,Z3083⟩⟩,⟨⟨Z980,Z4423,Z980,Z980⟩,⟨(R Z1867 u68 68),(R Z5322 u112 112),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2678,(R Z6460 u24 24),Z2678,Z2678⟩,⟨Z3331,Z7835,Z3331,Z3331⟩⟩,⟨⟨Z1147,Z4668,Z1147,Z1147⟩,⟨Z2050,(R Z5476 u112 112),Z2050,Z2050⟩,⟨(R u103 Z2827 103),(R Z6801 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1420,(R Z4886 u72 72),Z1420,Z1420⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5759,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2997,(R Z7353 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4246 u15 15) u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6152,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3158,(R Z7665 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z1004,Z4492,Z1004,Z1004⟩,⟨Z1946,Z5359,Z1946,Z1946⟩,⟨Z2747,(R Z6528 u92 92),Z2747,Z2747⟩,Z3399⟩,⟨⟨Z1187,Z4715,Z1187,Z1187⟩,⟨Z2133,(R Z5539 u96 96),Z2133,Z2133⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6830 u68 68) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4024 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5206 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5810 u112 112),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3030,(R Z7500 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z901,Z4292,Z901,Z901⟩,⟨(R Z1788 u39 39),(R (R Z5278 u15 15) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6244 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3233 u64 64),(R Z7694 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4536 u96 96) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1976,Z5381,Z1976,Z1976⟩,⟨Z2773,Z6596,Z2773,Z2773⟩,Z3498⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R (R Z4774 u15 15) u72 72) u79 79),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2211 u44 44),Z5611,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2883,(R (R Z6991 u64 64) u92 92),Z2883,Z2883⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R Z4823 u72 72),Z1330,Z1330⟩,⟨(R u45 Z2299 45),Z5671,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2947,(R (R Z7117 u24 24) u64 64),Z2947,Z2947⟩⟩,⟨⟨Z303,(R (R Z4204 u15 15) u79 79),Z303,Z303⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5229 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2518 113),(R (R Z5984 u24 24) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3054,(R Z7556 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z957,Z4368,Z957,Z957⟩,⟨(R Z1839 u44 44),(R (R (R Z5305 u15 15) u79 79) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2662,Z6416,Z2662,Z2662⟩,⟨(R Z3312 u96 96),(R Z7747 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1127,Z4606,Z1127,Z1127⟩,⟨(R u103 Z2028 103),Z5417,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2811 u39 39),Z6704,(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1401,(R (R Z4852 u72 72) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z5723 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,(R Z7311 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4230 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5246 u15 15) u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),Z6064,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u108 Z3090 108),(R (R Z7635 u24 24) u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z984,Z4435,Z984,Z984⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5329 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2693 49),(R Z6480 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3339,Z7846,Z3339,Z3339⟩⟩,⟨⟨(R Z1169 u24 24),Z4682,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2059 103),(R Z5499 u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2831,(R Z6809 u68 68),Z2831,Z2831⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1428,(R Z4898 u72 72),Z1428,Z1428⟩,⟨Z2382,(R Z5779 u112 112),Z2382,Z2382⟩,⟨Z3003,(R Z7366 u75 75),Z3003,Z3003⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R Z4251 u15 15) u79 79),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1730,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z6184 u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3181 u64 64),(R Z7675 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4499,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1951,(R Z5363 u96 96),Z1951,Z1951⟩,⟨Z2752,Z6540,Z2752,Z2752⟩,Z3418⟩,⟨⟨Z1196,Z4724,Z1196,Z1196⟩,⟨(R Z2158 u44 44),(R Z5577 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2871,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2871,Z2871⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4038 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1486 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),(R Z5843 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3034,(R Z7509 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z908,Z4304,Z908,Z908⟩,⟨(R u103 Z1797 103),(R (R Z5282 u15 15) u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2639,(R Z6260 u75 75),Z2639,Z2639⟩,⟨Z3244,(R Z7706 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4546 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2009 103),Z5386,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6616,Z2777,Z2777⟩,Z3505⟩,⟨⟨(R u29 Z1267 29),(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2220 108),(R Z5620 u112 112),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2887,(R (R Z7056 u24 24) u75 75),Z2887,Z2887⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1293 93),(R Z4787 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2271 108),(R Z5643 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2892,(R Z7062 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z250,(R (R Z4190 u15 15) u79 79),Z250,Z250⟩,⟨(R u93 Z1493 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z5863 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3042,(R Z7517 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z924,(R Z4326 u96 96),Z924,Z924⟩,⟨Z1818,(R (R Z5294 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2646,(R Z6288 u75 75),Z2646,Z2646⟩,⟨Z3255,(R (R Z7722 u64 64) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z1102,(R Z4572 u112 112),Z1102,Z1102⟩,⟨(R u103 Z2015 103),Z5399,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,Z6660,Z2783,Z2783⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4831 u72 72),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2305 45),(R Z5698 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2959,(R Z7171 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4210 u15 15) u79 79) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1553,(R (R Z5234 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6008 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3074 u64 64),(R Z7572 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z967,Z4381,Z967,Z967⟩,⟨(R u108 Z1849 108),(R (R Z5310 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2671,Z6440,Z2671,Z2671⟩,⟨Z3318,(R Z7775 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1137,Z4618,Z1137,Z1137⟩,⟨Z2043,(R Z5443 u96 96),Z2043,Z2043⟩,⟨Z2817,(R (R Z6766 u68 68) u75 75),Z2817,Z2817⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z4863 u72 72) u112 112),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2990,(R (R Z7334 u24 24) u75 75),Z2990,Z2990⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z4236 u15 15) u79 79) u112 112),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5252 u15 15) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z991,(R Z4451 u112 112),Z991,Z991⟩,⟨Z1924,Z5343,Z1924,Z1924⟩,⟨Z2734,(R Z6496 u92 92),Z2734,Z2734⟩,Z3359⟩,⟨⟨Z1179,(R Z4698 u112 112),Z1179,Z1179⟩,⟨(R u45 Z2084 45),Z5522,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R (R Z6820 u24 24) u68 68),Z2841,Z2841⟩,Z3649⟩⟩,⟨⟨⟨Z154,(R Z3991 u72 72),Z154,Z154⟩,⟨(R u29 Z1470 29),(R (R Z5196 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),Z5798,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3012,(R (R Z7376 u64 64) u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4270 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R (R Z5270 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R Z6204 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3198,(R (R Z7684 u24 24) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4512,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1966,(R Z5371 u96 96),Z1966,Z1966⟩,⟨Z2762,Z6564,Z2762,Z2762⟩,Z3428⟩,⟨⟨Z1228,Z4732,Z1228,Z1228⟩,⟨(R u108 Z2176 108),(R Z5593 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2876,(R Z6857 u68 68),Z2876,Z2876⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,(R (R Z4794 u72 72) u112 112),Z1316,Z1316⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5658 u96 96) u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2921 113),(R Z7066 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4196 u15 15) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1501 29),(R (R Z5220 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z5868 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3046,Z7540,Z3046,Z3046⟩⟩,⟨⟨Z930,(R Z4350 u112 112),Z930,Z930⟩,⟨Z1824,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1824,Z1824⟩,⟨Z2650,(R Z6360 u92 92),Z2650,Z2650⟩,⟨Z3261,(R Z7727 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R Z1117 u24 24),Z4587,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2021 103),Z5407,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z6676,Z2787,Z2787⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,(R Z4836 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R Z5708 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2970,(R (R Z7232 u24 24) u74 74),Z2970,Z2970⟩⟩,⟨⟨Z360,(R (R Z4216 u15 15) u79 79),Z360,Z360⟩,⟨(R u29 Z1564 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6024 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3079,(R (R Z7587 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z971,Z4412,Z971,Z971⟩,⟨Z1856,(R Z5316 u96 96),Z1856,Z1856⟩,⟨Z2675,(R (R Z6451 u24 24) u92 92),Z2675,Z2675⟩,⟨Z3326,Z7810,Z3326,Z3326⟩⟩,⟨⟨Z1144,(R Z4655 u112 112),Z1144,Z1144⟩,⟨Z2047,(R Z5463 u96 96),Z2047,Z2047⟩,⟨(R u103 Z2821 103),(R (R Z6795 u68 68) u92 92),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1415,(R Z4872 u72 72),Z1415,Z1415⟩,⟨(R u45 Z2337 45),(R Z5752 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,(R (R Z7345 u75 75) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z528,(R (R Z4242 u15 15) u79 79),Z528,Z528⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5256 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6124 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z998,(R Z4470 u96 96),Z998,Z998⟩,⟨Z1940,Z5356,Z1940,Z1940⟩,⟨Z2743,(R Z6516 u92 92),Z2743,Z2743⟩,Z3393⟩,⟨⟨Z1183,(R Z4707 u112 112),Z1183,Z1183⟩,⟨(R u109 Z2116 109),Z5531,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6825 u24 24) u68 68),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨Z164,(R Z4012 u72 72),Z164,Z164⟩,⟨(R u29 Z1474 29),(R (R Z5202 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5806,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3026,(R Z7490 u92 92),Z3026,Z3026⟩⟩,⟨⟨Z894,Z4277,Z894,Z894⟩,⟨Z1763,(R (R Z5274 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R Z6224 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3208,(R Z7688 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4520 u96 96),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1973,Z5378,Z1973,Z1973⟩,⟨Z2769,Z6584,Z2769,Z2769⟩,Z3493⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R (R (R Z4771 u15 15) u72 72) u79 79),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2208,(R Z5605 u96 96),Z2208,Z2208⟩,⟨Z2880,(R Z6876 u68 68),Z2880,Z2880⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,(R Z4814 u72 72),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5668,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u113 Z2934 113),(R Z7106 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4201 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1507 29),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3050,Z7544,Z3050,Z3050⟩⟩,⟨⟨Z934,Z4359,Z934,Z934⟩,⟨Z1831,(R (R Z5302 u15 15) u79 79),Z1831,Z1831⟩,⟨Z2654,(R Z6404 u24 24),Z2654,Z2654⟩,⟨Z3295,Z7733,Z3295,Z3295⟩⟩,⟨⟨Z1122,(R Z4602 u112 112),Z1122,Z1122⟩,⟨(R u103 Z2025 103),(R Z5411 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2794,Z6692,Z2794,Z2794⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,(R Z4846 u72 72),Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2979,(R (R Z7271 u64 64) u74 74),Z2979,Z2979⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4226 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1592 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6052,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u108 Z3084 108),(R Z7631 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z981,(R Z4426 u96 96),Z981,Z981⟩,⟨Z1871,Z5324,Z1871,Z1871⟩,⟨Z2679,(R Z6464 u24 24),Z2679,Z2679⟩,⟨Z3333,(R Z7841 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z1148,Z4670,Z1148,Z1148⟩,⟨(R Z2051 u39 39),(R Z5489 u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2828,(R (R Z6805 u64 64) u68 68),Z2828,Z2828⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1422,(R Z4887 u72 72),Z1422,Z1422⟩,⟨(R u109 Z2363 109),Z5760,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2998,(R Z7362 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4247 u15 15) u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6168 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3176,(R (R Z7666 u24 24) u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1005,(R Z4494 u112 112),Z1005,Z1005⟩,⟨Z1947,Z5360,Z1947,Z1947⟩,⟨Z2748,(R (R Z6529 u64 64) u92 92),Z2748,Z2748⟩,Z3412⟩,⟨⟨Z1190,Z4718,Z1190,Z1190⟩,⟨Z2136,(R Z5540 u96 96),Z2136,Z2136⟩,⟨Z2867,(R (R Z6833 u68 68) u92 92),Z2867,Z2867⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4030 u72 72) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1483 29),(R (R Z5207 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),Z5811,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3031,(R (R Z7501 u24 24) u92 92),Z3031,Z3031⟩⟩,⟨⟨Z904,(R Z4294 u112 112),Z904,Z904⟩,⟨Z1789,(R (R Z5279 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2626,(R (R Z6248 u24 24) u75 75),Z2626,Z2626⟩,⟨(R Z3234 u64 64),(R (R Z7696 u64 64) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4538 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2004 103),Z5383,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2774,(R Z6600 u64 64),Z2774,Z2774⟩,Z3500⟩,⟨⟨Z1254,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z5612 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2884,Z7029,Z2884,Z2884⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1342,(R Z4824 u72 72),Z1342,Z1342⟩,⟨(R u45 Z2301 45),(R Z5675 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2949,(R (R Z7127 u64 64) u92 92),Z2949,Z2949⟩⟩,⟨⟨Z306,(R (R Z4206 u15 15) u79 79),Z306,Z306⟩,⟨(R u93 Z1533 93),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3056,Z7559,Z3056,Z3056⟩⟩,⟨⟨Z958,Z4370,Z958,Z958⟩,⟨(R Z1844 u44 44),(R (R (R Z5306 u15 15) u79 79) u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2663,Z6420,Z2663,Z2663⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7758 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1131,Z4607,Z1131,Z1131⟩,⟨(R u103 Z2029 103),(R Z5420 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2812 u39 39),(R Z6708 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1404,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R Z5735 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2985,(R Z7312 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4231 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5247 u15 15) u79 79) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z6068,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u108 Z3092 108),(R (R Z7637 u24 24) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z985,Z4436,Z985,Z985⟩,⟨(R u109 Z1905 109),Z5330,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2705,(R Z6484 u24 24),Z2705,Z2705⟩,⟨Z3351,(R Z7848 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z1170 u24 24),Z4690,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2062 103),(R Z5500 u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2832 103),(R Z6812 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1431,(R Z4901 u72 72),Z1431,Z1431⟩,⟨(R u45 Z2383 45),(R Z5780 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3004,(R Z7367 u75 75),Z3004,Z3004⟩⟩,⟨⟨Z830,(R (R Z4252 u15 15) u79 79),Z830,Z830⟩,⟨Z1735,(R (R (R Z5265 u15 15) u79 79) u96 96),Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R (R Z6188 u24 24) u74 74),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3182 u64 64),(R Z7676 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1016,Z4502,Z1016,Z1016⟩,⟨Z1954,(R Z5364 u96 96),Z1954,Z1954⟩,⟨Z2754,Z6548,Z2754,Z2754⟩,Z3420⟩,⟨⟨Z1197,Z4726,Z1197,Z1197⟩,⟨(R Z2159 u44 44),(R Z5578 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2872,(R Z6840 u68 68),Z2872,Z2872⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4039 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2500 49),(R Z5844 u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3035,(R (R Z7511 u24 24) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z920,Z4308,Z920,Z920⟩,⟨(R u103 Z1808 103),(R (R Z5283 u15 15) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2640,(R Z6272 u75 75),Z2640,Z2640⟩,⟨Z3245,(R Z7709 u92 92),Z3245,Z3245⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4548 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2010 103),Z5387,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,Z6620,Z2778,Z2778⟩,Z3506⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2223 108),Z5621,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2888,(R (R Z7057 u75 75) u92 92),Z2888,Z2888⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33275 ok33275)
