import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135805189939383) (lf 8781289765007005958152) (lf 57349)) (node (lf 253979) (lf 783715955829489692) (lf 9076626837863919976486) (lf 253979)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 954873079682203720) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 84122371432581) (lf 1024113) (lf 8707601870102859120652) (lf 84122371432581)) (node (lf 11611185285) (lf 702645114417414168) (lf 9076861052532334362712) (lf 11611185285)) (node (lf 16980091037) (lf 7379517371482252951582) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 1107970729612066824) (lf 8523620447) (lf 8523620447))) (node (node (lf 79724190736521) (lf 3391789) (lf 7674584206371291693076) (lf 79724190736521)) (node (lf 90673421238059478307651596) (lf 864791193677463606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 9298113870836938735660) (lf 15638012041) (lf 15638012041)) (node (lf 7986815079) (lf 1130494776001740822) (lf 7986815079) (lf 7986815079))) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 1107975676205760544) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 9297933715856727310360) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 954862084565925940) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1130522265537675312) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1089541) (lf 7986683961) (lf 792708304429383688) (lf 1089541)) (node (lf 990878240020267148) (lf 1134996726899245086) (lf 7969930285327948841008) (lf 990878240020267148)) (node (lf 12953526455) (lf 819740901605031964) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 963882477960216652) (lf 761939) (lf 761939))) (node (node (lf 13624270987) (lf 3350935) (lf 9002677718788222386190) (lf 13624270987)) (node (lf 12282290311) (lf 783712106733486108) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 918821192918990878) (lf 12819292319) (lf 12819292319)) (node (lf 53332689952801) (lf 1062926486128656396) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10134659219) (lf 3506485) (lf 8560226080294565445652) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 954873081829687368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315529805) (lf 7084369475098456277038) (lf 7315529805) (lf 7315529805)) (node (lf 7584161895) (lf 1107970730551590934) (lf 7584161895) (lf 7584161895))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 1044936275599491104) (lf 6715326495144419672198)) (node (lf 64325255864357) (lf 7379517368183718068248) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 9298023804341949300790) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 1130531062167699512) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 11074183301) (lf 2072827) (lf 8560081958509419560968) (lf 11074183301)) (node (lf 999886538786652302) (lf 1135002774548742190) (lf 9076897059339120836656) (lf 999886538786652302)) (node (lf 1548443) (lf 918820093407363100) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1135024762163953750) (lf 1827019) (lf 1827019))) (node (node (lf 112710479126669) (lf 3522835) (lf 8781388847497343172622) (lf 112710479126669)) (node (lf 12416589989) (lf 918821195066474526) (lf 12416589989) (lf 12416589989)) (node (lf 106115624304816) (lf 7822203208151649861676) (lf 106115624304816) (lf 106115624304816)) (node (lf 876647) (lf 1130531059349127182) (lf 876647) (lf 876647))) (node (node (lf 83418980840614172431630340) (lf 3408193) (lf 1044917583901622294) (lf 83418980840614172431630340)) (node (lf 96218744414351) (lf 1144031962760986710) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 918829989012013102) (lf 14027415695) (lf 14027415695)) (node (lf 62129722712109) (lf 135250333057056) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 48932092846103) (lf 3408255) (lf 1099005860212703264) (lf 48932092846103)) (node (lf 9002839869819446395028) (lf 9298059816646293913624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1135007169977909302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 1130531064315183192) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208417415) (lf 140204310388927) (lf 8707908112678497615880) (lf 11208417415)) (node (lf 10625756967207516225560) (lf 963875879145439267) (lf 8560262142076933308496) (lf 10625756967207516225560)) (node (lf 4362575901) (lf 7527046288075924013086) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 738675560167014408) (lf 6241820701) (lf 6241820701))) (node (node (lf 1215988393071165446) (lf 3490079) (lf 9003074035555431710734) (lf 1215988393071165446)) (node (lf 1400875) (lf 864786795630952494) (lf 1400875) (lf 1400875)) (node (lf 126458200129670) (lf 7527136367765052981292) (lf 126458200129670) (lf 126458200129670)) (node (lf 860261) (lf 828747553519894548) (lf 860261) (lf 860261))) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 8560226081394077073430) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 9297861658262689251352) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 7379562419573154644020) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 972868789379727398) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119307280507029) (lf 139648916652158) (lf 7674674287159932289060) (lf 119307280507029)) (node (lf 101717107957911) (lf 1008889886931681304) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 954868681635692608) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1108015258624950299) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 9518673074317735018500) (lf 1112522164304265398) (lf 6789068426640514777096) (lf 9518673074317735018500)) (node (lf 1269899) (lf 954852741669879836) (lf 9002947947960004640806) (lf 1269899)) (node (lf 3825655861) (lf 9371720694350722990108) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 9298122893429356281928) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 10268844169) (lf 8389533761) (lf 7969786150348663422988) (lf 10268844169)) (node (lf 15369281669) (lf 810731505474502680) (lf 9076861061328427384936) (lf 15369281669)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 698140415009931276) (lf 8523603999) (lf 8523603999))) (node (node (lf 114908697059465) (lf 3359023) (lf 9002758786880050085908) (lf 114908697059465)) (node (lf 130303739125901) (lf 100065222721590) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 1008900882047959084) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 1130504671606538262) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 3178857) (lf 1071947978161569824) (lf 118207768879251)) (node (lf 12282405043) (lf 8264925054926368129048) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1008905280094470196) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 1130533260654116912) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 73733) (lf 7852597337) (lf 1044909887320227848) (lf 73733)) (node (lf 1302559) (lf 819749701120606252) (lf 9002947953457562779696) (lf 1302559)) (node (lf 106115288703129) (lf 7896071240443822080028) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 1135019264605814860) (lf 1007711) (lf 1007711))) (node (node (lf 42334217805837) (lf 3383707) (lf 9002686725987477143566) (lf 42334217805837)) (node (lf 127005875364007) (lf 900805697045331996) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 9298113863140357341214) (lf 17114325151) (lf 17114325151)) (node (lf 106389051217826615441096736) (lf 698139315632504846) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 14161207443) (lf 3424567) (lf 9076734914359372414996) (lf 14161207443)) (node (lf 26941189316623) (lf 1144024266179592264) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 819750797209681966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 137999849668640) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900678) (lf 3424633) (lf 1044949469739221024) (lf 7896026205551489900678)) (node (lf 93091568025198314593337380) (lf 7379562404179991855128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 8265042165009354391606) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161841) (lf 1130534360702631992) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1543577607) (lf 2072701) (lf 7674674271766769500168) (lf 1543577607)) (node (lf 18144022470681) (lf 918833290969448500) (lf 8781587028970692018232) (lf 18144022470681)) (node (lf 1564827) (lf 8265096193911231774748) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1144037459111051360) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 3375385) (lf 7674638246268285353998) (lf 112711552835717)) (node (lf 15637880997) (lf 1134993977180651550) (lf 15637880997) (lf 15637880997)) (node (lf 6778691661) (lf 7527082324569524437036) (lf 6778691661) (lf 6778691661)) (node (lf 1990885) (lf 1098963530759962638) (lf 1990885) (lf 1990885))) (node (node (lf 99516339626131) (lf 3195205) (lf 7674584207470803320854) (lf 99516339626131)) (node (lf 131404458746023) (lf 138548129792112) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730767) (lf 9371909855430677545006) (lf 16040730767) (lf 16040730767)) (node (lf 62129722466349) (lf 1130500274499485732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759285257) (lf 89620667826204) (lf 1108016358136594464) (lf 31337759285257)) (node (lf 31339772698647) (lf 918817894384107544) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054551) (lf 7896107289032050409536) (lf 14967054551) (lf 14967054551)) (node (lf 8389566549) (lf 1130538760896692312) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 40133852209159) (lf 1148555359906676926) (lf 9003083039456151584776) (lf 40133852209159)) (node (lf 1351843) (lf 918844286085726280) (lf 8707908152260916215888) (lf 1351843)) (node (lf 4094009373) (lf 9371720695450234617886) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130504670667014152) (lf 15101305045) (lf 15101305045))) (node (node (lf 87420906365067) (lf 3195173) (lf 9002686729286012026900) (lf 87420906365067)) (node (lf 15772000427) (lf 1008901983707070510) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 7527172396562072010796) (lf 5436416009) (lf 5436416009)) (node (lf 7315693605) (lf 1130522263658627092) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 8707836062781040951318) (lf 7822230220957683957892)) (node (lf 1369155863667154988) (lf 7084261376612771282968) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716473473078755400) (lf 8265006135112823734324) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 1062940781927301158) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 783715955561054232) (lf 9002947946860493013028) (lf 101715094446217)) (node (lf 135802102669463) (lf 1143997876692451352) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 963875880890449984) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041811574325428) (lf 1099009161364930670) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1335429) (lf 7986913385) (lf 8707529810309797806088) (lf 1335429)) (node (lf 85835946946058649289785356) (lf 1144003926019784732) (lf 8781713119864653971494) (lf 85835946946058649289785356)) (node (lf 35737953542169) (lf 7527082315773431414812) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 9371954905720602493000) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7379382255801213173892) (lf 794689) (lf 7969930265536739541004) (lf 7379382255801213173892)) (node (lf 1368103) (lf 918817896531591192) (lf 9076897092324469669996) (lf 1368103)) (node (lf 4228243487) (lf 8265006123018195828766) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 792718755963994124) (lf 15101321375) (lf 15101321375))) (node (node (lf 114910844559497) (lf 3178801) (lf 8560081965106489327636) (lf 114910844559497)) (node (lf 130304007577741) (lf 918839886764146752) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1144008871808729132) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 3342697) (lf 972874282441244704) (lf 100615582834823)) (node (lf 16308953267) (lf 6715425574329711493144) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1144013269855240244) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 1107982273275625499) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483200005) (lf 860217) (lf 6493992579054663139336) (lf 2483200005)) (node (lf 34636696838159) (lf 1135001675037114412) (lf 8781623053369664536624) (lf 34636696838159)) (node (lf 516157) (lf 9371810766343270563868) (lf 516157) (lf 516157)) (node (lf 679963) (lf 963886876006727764) (lf 679963) (lf 679963))) (node (node (lf 95117487743115) (lf 3260681) (lf 972855590743441422) (lf 95117487743115)) (node (lf 11208532105) (lf 85771571560476) (lf 11208532105) (lf 11208532105)) (node (lf 4362543153) (lf 9371909846634584522782) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 738675560569667598) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 29139004465171) (lf 3359035) (lf 9076843000750429503508) (lf 29139004465171)) (node (lf 34637770711055) (lf 1144026465202847820) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815690) (lf 7896071250339426730030) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 114359611818016) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 3375485) (lf 1107999865461932064) (lf 13745439023113)) (node (lf 101716973625493) (lf 864774698855563288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109332) (lf 918834387058524214) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986913395) (lf 1044949473161969744) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617434119) (lf 1139548161054703836) (lf 7969930263337716285448) (lf 2617434119)) (node (lf 53328528793625) (lf 98966986162228) (lf 8707836081472738623544) (lf 53328528793625)) (node (lf 2056371) (lf 963856089681149980) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 96767426125872) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7527046280383705464964) (lf 3391773) (lf 8781587005880947834894) (lf 7527046280383705464964)) (node (lf 15637815433) (lf 864785696119324716) (lf 15637815433) (lf 15637815433)) (node (lf 1459221259950292996) (lf 9371756731943835041836) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1892515) (lf 698140415546802196) (lf 1892515) (lf 1892515))) (node (node (lf 117108525703317) (lf 3244363) (lf 7674638250666331865110) (lf 117108525703317)) (node (lf 8781442908838841073806) (lf 6346382606463792283672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1958111) (lf 1135002771931398190) (lf 1958111) (lf 1958111)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48930482233353) (lf 98966986424372) (lf 6789194542823244169252) (lf 48930482233353)) (node (lf 65424633258023) (lf 8265096191712208519192) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 9371846814931498893376) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 1130534363923857512) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9740205143286557491204) (lf 8523849825) (lf 9002677717688710758412) (lf 9740205143286557491204)) (node (lf 1351717) (lf 1144030864524427348) (lf 9003074071839315427408) (lf 1351717)) (node (lf 12953559213) (lf 783713204097630238) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1130522262853320712) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938927759) (lf 3326245) (lf 828743699054985236) (lf 96217938927759)) (node (lf 1417261) (lf 864790094165835828) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 9298059827641410191404) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 1130533258775068692) (lf 15906709733) (lf 15906709733))) (node (node (lf 17044108140551) (lf 3359067) (lf 9076861016248450646038) (lf 17044108140551)) (node (lf 12953460911) (lf 711652311524687896) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 7896107282434980642868) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 1130537658029604902) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828746454143238280) (lf 954852741401444376) (lf 8781695104366632828964) (lf 828746454143238280)) (node (lf 105015642742935) (lf 7526983236581629083676) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 9298167925027583557696) (lf 5973401625) (lf 5973401625)) (node (lf 8523800631) (lf 1130538762775740532) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204363) (lf 974937) (lf 8559964864919107715080) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 819744752982736926) (lf 8560118009296671146032) (lf 85837127663780156267462668)) (node (lf 11511056563710617616408) (lf 9297969746852769595420) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 977398781112287384) (lf 7896161338824648720460) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9597722763) (lf 3195139) (lf 8707836057283482812428) (lf 9597722763)) (node (lf 10847144907794593103878) (lf 1134990678645768216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575599) (lf 8265042151815214858270) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 972862741059141644) (lf 2089183) (lf 2089183))) (node (node (lf 936845489248256136) (lf 3375413) (lf 7674674278363839266836) (lf 936845489248256136)) (node (lf 8707709976289488486564) (lf 105562780860480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7822230230848925761582) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 1071941933532561430) (lf 2023655) (lf 2023655))) (node (node (lf 118208171532435) (lf 3309933) (lf 1098975073886666784) (lf 118208171532435)) (node (lf 29140480991253) (lf 810731503327019032) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385237) (lf 7822284278442500816950) (lf 5973385237) (lf 5973385237)) (node (lf 62129856716849) (lf 1130517868027969592) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10000343173) (lf 1024123) (lf 9002758780282980319240) (lf 10000343173)) (node (lf 86441664369572614550798358) (lf 900815593925050414) (lf 8781695110963702595632) (lf 86441664369572614550798358)) (node (lf 94905178124558540946620442) (lf 900805694897848348) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1135023662652325972) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720901) (lf 3244301) (lf 6125057700878335901710) (lf 86321394720901)) (node (lf 15637815463) (lf 783713206245113886) (lf 15637815463) (lf 15637815463)) (node (lf 106115557171377) (lf 1134993975838375966) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709823844560) (lf 1130504671069667342) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 46731190542357) (lf 3506491) (lf 792716001010778134) (lf 46731190542357)) (node (lf 91277957943850287122169870) (lf 1144030863249358932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 7822320302841473335342) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 129752774836256) (lf 16040943787) (lf 16040943787))) (node (node (lf 31338296188951) (lf 3506557) (lf 1098997064119549984) (lf 31338296188951)) (node (lf 134702322458773) (lf 7822320290746845429784) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 963870383332311094) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1071971070926241872) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1122439) (lf 9335178535360133824700) (lf 9002947931467330224136) (lf 1122439)) (node (lf 53330676293661) (lf 1008906383028650038) (lf 9076843020541638803512) (lf 53330676293661)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 698139315229851656) (lf 8389402717) (lf 8389402717))) (node (node (lf 1171471) (lf 3522845) (lf 9002983963562884136974) (lf 1171471)) (node (lf 1044931881714614408) (lf 1008900884195442732) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646727) (lf 819749697698054188) (lf 1646727) (lf 1646727)) (node (lf 1089999768121016482) (lf 747682760227078164) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 99516339626117) (lf 3293521) (lf 9076590800270807924758) (lf 99516339626117)) (node (lf 1450033) (lf 7526974227183351070744) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8264961099116549947444) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 792724804284579878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054252200188107210760) (lf 123156242235488) (lf 8707655926492527198244) (lf 84628054252200188107210760)) (node (lf 93696104730989123407855654) (lf 8265105198911463276568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716439) (lf 9298077853035035983936) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461525) (lf 1130538761970434152) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9731907719) (lf 1040449) (lf 936825693675978764) (lf 9731907719)) (node (lf 10773348923200854310916) (lf 1144037461594194016) (lf 8781695132953935151192) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 8264952079822667284510) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1130533257969762312) (lf 14832738461) (lf 14832738461))) (node (node (lf 10671480967) (lf 3260711) (lf 1062930883167911956) (lf 10671480967)) (node (lf 59926672416805) (lf 1008905282241953844) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 9371864818334892130348) (lf 15638077641) (lf 15638077641)) (node (lf 15906676901) (lf 85222217744406) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650327059) (lf 3318163) (lf 936838887815544864) (lf 30238650327059)) (node (lf 11879686289) (lf 7527046284777389129752) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 7822338320538517733428) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584176538450182190) (lf 1130504673351368752) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972878684850667656) (lf 1134996726496591896) (lf 7969786164642314584102) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 9297870667660967264284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 9372081002112122585152) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421687) (lf 6051171642093026263048) (lf 140204310421687) (lf 140204310421687)))))) (node (node (node (node (node (lf 90117) (lf 1144050111280365782) (lf 666607513789169672) (lf 90117)) (node (lf 1286299) (lf 810737553593761820) (lf 7969930279830390702118) (lf 1286299)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 9298113886230101524552) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9731907717) (lf 1024097) (lf 9002749775282748817420) (lf 9731907717)) (node (lf 15369347237) (lf 711652313672171544) (lf 9076897081329353392216) (lf 15369347237)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1130538755527983112) (lf 6510338079) (lf 6510338079))) (node (node (lf 97316511015053) (lf 3440941) (lf 8707601874500905631764) (lf 97316511015053)) (node (lf 97318390292621) (lf 900819990696493110) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668971721) (lf 9371900847131911159852) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 792718756635082774) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279848181766) (lf 3195235) (lf 792724797103849504) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 9371720692151699734552) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 9298113875234985246772) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 1044931880975925296) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 872488965) (lf 958569) (lf 828737101985218568) (lf 872488965)) (node (lf 990895282651873428) (lf 1144003926154002462) (lf 8560226095687728234544) (lf 990895282651873428)) (node (lf 106115288719513) (lf 7379562406379015110684) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1008918474234003532) (lf 1007709) (lf 1007709))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 6124994650483552600078) (lf 7453250302387237781643)) (node (lf 15503646887) (lf 810733704497758236) (lf 15503646887) (lf 15503646887)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 1071941932861472780) (lf 6510288977) (lf 6510288977))) (node (node (lf 12013707411) (lf 3522869) (lf 8707800032884510294036) (lf 12013707411)) (node (lf 1433647) (lf 1008916277358231624) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 7379517380278345973806) (lf 5436448781) (lf 5436448781)) (node (lf 7584161865) (lf 1130538756467507222) (lf 7584161865) (lf 7584161865))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 1062950674377408544) (lf 7895918115861830975622)) (node (lf 64325255864341) (lf 7896026202248525037592) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 9371810780636921724982) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194609) (lf 1062950677531951160) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 738671712145571973) (lf 2089211) (lf 8707655911099364409352) (lf 738671712145571973)) (node (lf 999903581552459926) (lf 1144009973803499566) (lf 7969930289725995352120) (lf 999903581552459926)) (node (lf 2056381) (lf 9298077833243826683932) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1144031961552912470) (lf 2056415) (lf 2056415))) (node (node (lf 112711552868493) (lf 3195157) (lf 7674593210272011567118) (lf 112711552868493)) (node (lf 11879620745) (lf 954849992085504030) (lf 11879620745) (lf 11879620745)) (node (lf 106115624272048) (lf 8264925065921484406828) (lf 106115624272048) (lf 106115624272048)) (node (lf 13060808272824844976162) (lf 1062934733740933134) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 86321931657363) (lf 3440961) (lf 1062931982679539734) (lf 86321931657363)) (node (lf 131403384971431) (lf 123154966904928) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827025) (lf 9298077843139431333934) (lf 1827025) (lf 1827025)) (node (lf 68727060930661) (lf 138005219033120) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143619751945) (lf 3441023) (lf 1108013059601661984) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 9371846792941266337816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 1144014369366868022) (lf 14564384979) (lf 14564384979)) (node (lf 2007157) (lf 1062968269717995608) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1237127) (lf 1148555360443678942) (lf 8781713103371979554824) (lf 1237127)) (node (lf 10625756967207516209176) (lf 1008911880586788928) (lf 8707836094666878156880) (lf 10625756967207516209176)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 747682759421771784) (lf 8389369933) (lf 8389369933))) (node (node (lf 1215997189164187654) (lf 3211553) (lf 9076861011850404134926) (lf 1215997189164187654)) (node (lf 3154485291) (lf 900815592649981998) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1130504671472320532) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 8707800033984021921814) (lf 7822122132367603810436)) (node (lf 1369129474381430828) (lf 9371648634557661675544) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 7527136372163099492404) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135037413930401964) (lf 1130522264866586662) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094462601) (lf 734172511369134104) (lf 7969930278730879074340) (lf 101715094462601)) (node (lf 105015777091735) (lf 9298167903037351002136) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 9298113881832055013440) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 1108015261108060268) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1106053) (lf 1144050110474928310) (lf 7674512142180183867400) (lf 1106053)) (node (lf 1286173) (lf 1008895937198424092) (lf 8560262118987189125158) (lf 1286173)) (node (lf 35737953558553) (lf 783712104586002460) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 9371909869724328706120) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187435657) (lf 8389402689) (lf 9002803818478277361676) (lf 110511187435657)) (node (lf 125906229502117) (lf 819738704729260056) (lf 9076897090125446414440) (lf 125906229502117)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 85221546655756) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316510998665) (lf 3440943) (lf 6789194534027151147028) (lf 97316510998665)) (node (lf 97318390243469) (lf 1135007171320184886) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045320) (lf 9298167914032467279916) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040927463) (lf 936833944711200790) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 3211625) (lf 1107976775717404704) (lf 87421443301511)) (node (lf 12148170899) (lf 783709905562746904) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 1071953478740197424) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1409392645) (lf 7852597305) (lf 1062924286098145288) (lf 1409392645)) (node (lf 18144022421519) (lf 918828892922937388) (lf 9076734929752535203888) (lf 18144022421519)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 1144026463994773580) (lf 778267) (lf 778267))) (node (node (lf 9887652997285959254020) (lf 3178761) (lf 738668406630514702) (lf 9887652997285959254020)) (node (lf 8486322024707295297670) (lf 918820095554846748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 9371900839435329765406) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025179345) (lf 698140415144149006) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161436819) (lf 3506487) (lf 9002983966861419020308) (lf 14161436819)) (node (lf 61026184060967) (lf 1008918476381487180) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 9371765740242601426990) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 96767425511456) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 1062963868517138464) (lf 7896026205551422750854)) (node (lf 93091568025198314593337364) (lf 7527136356769936703512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 900819988549009462) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129454063665) (lf 1130537659237564472) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617319431) (lf 8389566573) (lf 7969822176946659196936) (lf 2617319431)) (node (lf 35736342749213) (lf 954862087988478004) (lf 9002947957855609290808) (lf 35736342749213)) (node (lf 2056383) (lf 954848890426392604) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 9372081019704308629600) (lf 1728667) (lf 1728667))) (node (node (lf 112711552966797) (lf 3408153) (lf 7969786151448175050766) (lf 112711552966797)) (node (lf 15637717129) (lf 1144001176435408926) (lf 15637717129) (lf 15637717129)) (node (lf 5704884229) (lf 7822230229749414133804) (lf 5704884229) (lf 5704884229)) (node (lf 1876131) (lf 1130537656418992142) (lf 1876131) (lf 1876131))) (node (node (lf 117108525670547) (lf 3227973) (lf 9002749780780306956310) (lf 117108525670547)) (node (lf 131403384938639) (lf 139647641436272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 1008901981559586862) (lf 1958091) (lf 1958091)) (node (lf 68726792233005) (lf 828752501791981604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945329673) (lf 89620802043934) (lf 1108019656671526944) (lf 48929945329673)) (node (lf 65424767508519) (lf 9298077831044803428376) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 8265042170506912530496) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 1062977065811017832) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1188963496369373188) (lf 9408965512754617893054) (lf 5534689831825006821388) (lf 1188963496369373188)) (node (lf 1368227) (lf 1144026466477916236) (lf 8781695128555888640080) (lf 1368227)) (node (lf 8389107757) (lf 7084333437505344225310) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 936833943771676680) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731956875) (lf 3227941) (lf 738671705165398036) (lf 9731956875)) (node (lf 11745452171) (lf 95667176210478) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 7822320301741961707564) (lf 7047159881) (lf 7047159881)) (node (lf 958565) (lf 1044920335634071572) (lf 958565) (lf 958565))) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 9076770944255903072278) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 7379409281792660979736) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 864790092018352180) (lf 14027432137) (lf 14027432137)) (node (lf 62129856929839) (lf 1130533259983028262) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119307280490633) (lf 810737553325326360) (lf 9076734923155465437220) (lf 119307280490633)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 9298122889031309770816) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1130537662861443182) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 7986913369) (lf 8781316786604770230280) (lf 1138823)) (node (lf 85837127537679366701088780) (lf 774708756708950046) (lf 9003074048749571244070) (lf 85837127537679366701088780)) (node (lf 4362543157) (lf 7822230220953321111580) (lf 4362543157) (lf 4362543157)) (node (lf 119311307448473) (lf 1135017065582559304) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1138699) (lf 7584096321) (lf 8707800028486463782924) (lf 1138699)) (node (lf 30239724199943) (lf 954846693550620696) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 864777997390446622) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 828747552983023628) (lf 1827031) (lf 1827031))) (node (node (lf 792713258540826760) (lf 3211569) (lf 8707655917696434176020) (lf 792713258540826760)) (node (lf 130304812884133) (lf 954868683783176256) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 9372080991117006307372) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 3359083) (lf 1044931877552914464) (lf 118207768879239)) (node (lf 8929043885775664726162) (lf 7084360455804573614104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385299) (lf 9372080995515052818484) (lf 5973385299) (lf 5973385299)) (node (lf 62129856913457) (lf 1107982275759226928) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 172037) (lf 729145) (lf 7674584199774221926408) (lf 172037)) (node (lf 52228882882575) (lf 1144008874291871788) (lf 9002983982254581809200) (lf 52228882882575)) (node (lf 499763) (lf 7527172387765978988572) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1008922872280514644) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112709673787531) (lf 3293449) (lf 1062927584633028622) (lf 112709673787531)) (node (lf 15637733541) (lf 1134992877669023772) (lf 15637733541) (lf 15637733541)) (node (lf 4362543137) (lf 1008893185466564638) (lf 4362543137) (lf 4362543137)) (node (lf 123709958095064) (lf 747682759824424974) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 46731190509587) (lf 3391803) (lf 9003074038853966594068) (lf 46731190509587)) (node (lf 61026049777679) (lf 1008922874427998292) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769868) (lf 8265006131814288850990) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726091) (lf 118757658394656) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 3416479) (lf 1044953867785797664) (lf 31337759301653)) (node (lf 134702591025317) (lf 9298023787849274884120) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 954863184077553718) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395719213236274) (lf 1130531063778312272) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 9597689991) (lf 1139548161054703804) (lf 8560226073697495678984) (lf 9597689991)) (node (lf 53330676293663) (lf 1135006073083625524) (lf 9002983986652628320312) (lf 53330676293663)) (node (lf 1400987) (lf 9298122869240100470812) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 129752774959212) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980976582794) (lf 3440925) (lf 8560262105793049591822) (lf 7527046286980976582794)) (node (lf 15637880969) (lf 900814493138354220) (lf 15637880969) (lf 15637880969)) (node (lf 1459221260487163908) (lf 7084369473998944649260) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1990891) (lf 85222083526676) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190661) (lf 3391821) (lf 7969786155846221561878) (lf 99516071190661)) (node (lf 8781505959783715651726) (lf 6420169582758764707864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1826959) (lf 1144009971320356910) (lf 1826959) (lf 1826959)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092911641) (lf 100066498052150) (lf 7674638258362913259556) (lf 48932092911641)) (node (lf 34638307581975) (lf 954846691403137048) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650899) (lf 7896125303430559924288) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576213) (lf 1099005862830047336) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1188989885655097350) (lf 8523849793) (lf 9002686724887965515788) (lf 1188989885655097350)) (node (lf 29140078338053) (lf 1135024764781297750) (lf 9076861048134287851600) (lf 29140078338053)) (node (lf 12953559197) (lf 7084360459103108497438) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1044920334828765192) (lf 16980353237) (lf 16980353237))) (node (node (lf 10671497359) (lf 3162407) (lf 936830091722489876) (lf 10671497359)) (node (lf 26941055131685) (lf 900818891184865332) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 7822338316140471222316) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 1071941933398343700) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650343447) (lf 3440987) (lf 9076870023447705403414) (lf 30238650343447)) (node (lf 11879702673) (lf 9297870665461944008728) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 900818889037381684) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666995246) (lf 1107976778201088038) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972861642219094152) (lf 963859940656201752) (lf 9003074047650059616292) (lf 972861642219094152)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 9371954901322555981888) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335435) (lf 974905) (lf 8707538817509052563464) (lf 1335435)) (node (lf 103914386137229) (lf 900809546275553310) (lf 8707691961886615994416) (lf 103914386137229)) (node (lf 106115288719541) (lf 9371756723147742019612) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905540248) (lf 954875278705459276) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 11476770955) (lf 3219847) (lf 9003074034455920082956) (lf 11476770955)) (node (lf 10847144912192639614982) (lf 1143997877900525592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575583) (lf 900806794409476126) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1044920335097200652) (lf 1826975) (lf 1826975))) (node (node (lf 936845489248239752) (lf 3391797) (lf 7969822183543728963604) (lf 936845489248239752)) (node (lf 8707655931444491223180) (lf 1135012668878323776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448843) (lf 8264952088618760306734) (lf 5436448843) (lf 5436448843)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 3162479) (lf 1107982273275625504) (lf 100615985488007)) (node (lf 64324987412517) (lf 9297969744653746339864) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 7896071254737473241142) (lf 7852433429) (lf 7852433429)) (node (lf 7584194665) (lf 972878684984377400) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 11074084997) (lf 1040507) (lf 6789194527430081380360) (lf 11074084997)) (node (lf 86441664369572614550798350) (lf 918829992434565166) (lf 8781713125362212110384) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 9298059818845317169180) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1144030862041284692) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 3162383) (lf 6493992582353198022670) (lf 95117487743109)) (node (lf 12416508041) (lf 819742003264143390) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 1144001175227334686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 936833944174329870) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3522875) (lf 828744798566613014) (lf 46732801155093)) (node (lf 97318524510351) (lf 1008923973939626070) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472298815628) (lf 900815590502498350) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15772246187) (lf 130852286480416) (lf 15772246187) (lf 15772246187))) (node (node (lf 48930482233367) (lf 3539325) (lf 1108004263508508704) (lf 48930482233367)) (node (lf 6936804533563976614036) (lf 7896107267041817853976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856315822162) (lf 1008906379606097974) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577880275) (lf 1130537660848177232) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134610055) (lf 2089087) (lf 8560262102494514708488) (lf 10134610055)) (node (lf 53330676293657) (lf 1135007172595253302) (lf 9003074058645175894072) (lf 53330676293657)) (node (lf 1548349) (lf 1134992876326748188) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 698140414741495816) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750411) (lf 3359007) (lf 8707908115977032499214) (lf 25840603750411)) (node (lf 1044936279761125512) (lf 94567664582700) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503909065) (lf 9297978762848117375020) (lf 15503909065) (lf 15503909065)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670533) (lf 3342673) (lf 7674674279463350894614) (lf 117108525670533)) (node (lf 35737416622125) (lf 7895909108658213191704) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 819754095744565300) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1130504672680280102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107194376) (lf 9664593955) (lf 8781442902787499622436) (lf 84628054252200188107194376)) (node (lf 93696104730989123407855638) (lf 963853890657894424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 9371864829330008408128) (lf 14967038103) (lf 14967038103)) (node (lf 139104664461493) (lf 1071986464089030764) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 110510650499207) (lf 8523751521) (lf 1062926485121400844) (lf 110510650499207)) (node (lf 10773348927598900822020) (lf 138549404860528) (lf 9003056061838852423768) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 810734801861902366) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1071941932593037320) (lf 16980353181) (lf 16980353181))) (node (node (lf 11745222791) (lf 3309863) (lf 1098959680723746836) (lf 11745222791)) (node (lf 59926672416781) (lf 98965711093812) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 7896161321232462676012) (lf 14027399305) (lf 14027399305)) (node (lf 16443547813) (lf 82471626735638) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447049751) (lf 3375457) (lf 972867685371379744) (lf 47832447049751)) (node (lf 106114751766673) (lf 7895981166252251250712) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 918833287546896436) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 936845489918836784) (lf 17114718443) (lf 17114718443))) (node (node (lf 972878684850651272) (lf 1144003925751349272) (lf 9002803832771928522790) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 9371657643955939688476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 918844282663174216) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323415) (lf 6124958618387998687240) (lf 140204310323415) (lf 140204310323415)))))) (node (node (node (node (node (lf 90119) (lf 1144050111280365750) (lf 6051198663690790535176) (lf 90119)) (node (lf 1302683) (lf 819744752848519196) (lf 8560226090190170095654) (lf 1302683)) (node (lf 35737953558581) (lf 774704905331245084) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 9371900862525073948744) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10268778629) (lf 1024065) (lf 8560036924712169029644) (lf 10268778629)) (node (lf 12148056197) (lf 774702708455473176) (lf 8781713156148537688168) (lf 12148056197)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 698136016963354636) (lf 8523604055) (lf 8523604055))) (node (node (lf 114908697059469) (lf 3457325) (lf 9002749779680795328532) (lf 114908697059469)) (node (lf 130304007577771) (lf 918834389206007862) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013001) (lf 8265105209906579554348) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986864231) (lf 792716006044074006) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 3309923) (lf 972868784883023904) (lf 87421443301523)) (node (lf 3557187603) (lf 6715398552731947221016) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 1130531061630828592) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1409359877) (lf 958553) (lf 936823494652723208) (lf 1409359877)) (node (lf 990895282651873420) (lf 783720904101576748) (lf 8707800048277673082928) (lf 990895282651873420)) (node (lf 12416639129) (lf 7527136358968959959068) (lf 12416639129) (lf 12416639129)) (node (lf 778323) (lf 9298167931624653324364) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3514795) (lf 8707538820807587446798) (lf 1155085)) (node (lf 15503515783) (lf 819740903752515612) (lf 15503515783) (lf 15503515783)) (node (lf 12819226783) (lf 8265096195010743402526) (lf 12819226783) (lf 12819226783)) (node (lf 53332287299617) (lf 1098963530625744908) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14161191059) (lf 3359031) (lf 8781587009179482718228) (lf 14161191059)) (node (lf 26941189349415) (lf 109960827371592) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 7527091332868290822190) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 90170355646496) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551489900690) (lf 3506547) (lf 1098979471933243424) (lf 7896026205551489900690)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 7822320307239519846454) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722499121) (lf 1130533261190987832) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1105927) (lf 2056435) (lf 8781442887394336833544) (lf 1105927)) (node (lf 999903581552459918) (lf 819754099167117364) (lf 8560226100085774745656) (lf 999903581552459918)) (node (lf 1564851) (lf 9371864809538799108124) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9372081014206750490710) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049477) (lf 3162391) (lf 7969741115451901263886) (lf 95118293049477)) (node (lf 15637815461) (lf 1008893187614048286) (lf 15637815461) (lf 15637815461)) (node (lf 106115490054320) (lf 783720900679024684) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892581) (lf 1071941932995690510) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 3547567) (lf 1107967979624333334) (lf 99516071190675)) (node (lf 131403384971407) (lf 1135030261064368224) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958097) (lf 8265096203806836424750) (lf 1958097) (lf 1958097)) (node (lf 68727060930637) (lf 747687708499165220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31338296188949) (lf 3539327) (lf 1099008059235991584) (lf 31338296188949)) (node (lf 9002857885867424645268) (lf 7896125281440327368728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 7527172407557188288576) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852679253) (lf 1071975468972752984) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1368199) (lf 1148555360443678910) (lf 9003074032256896827400) (lf 1368199)) (node (lf 303139) (lf 105564055928896) (lf 8781623070961850581072) (lf 303139)) (node (lf 4094074909) (lf 774706004842872862) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 792718755695558664) (lf 6241755165) (lf 6241755165))) (node (node (lf 1215997190170861578) (lf 3244321) (lf 7674521155976508391444) (lf 1215997190170861578)) (node (lf 11745468587) (lf 918829991159496750) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 8265006130714777223212) (lf 5973352521) (lf 5973352521)) (node (lf 7852630117) (lf 936833944576983060) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957885309074) (lf 3539285) (lf 9002947939163911618582) (lf 7822230220957885309074)) (node (lf 1369155862660497452) (lf 6420178589958019465240) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1513271052884082760) (lf 7822284277342989189172) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298226494919463764140) (lf 1044926383417786406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307280507017) (lf 734173610880778264) (lf 8560226089090658467876) (lf 119307280507017)) (node (lf 101717107859607) (lf 9371954879332323426328) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 9371900858127027437632) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 1108015258960576620) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1138821) (lf 9372058511608756486326) (lf 7969660047360073564168) (lf 1138821)) (node (lf 18143888187405) (lf 89620667564060) (lf 8781623047872106397734) (lf 18143888187405)) (node (lf 4362543159) (lf 7084360458003596869660) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 1008916275210747976) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 13490069641) (lf 925793) (lf 7674674273965792755724) (lf 13490069641)) (node (lf 125905692565637) (lf 864774701003046936) (lf 9003083094431732973676) (lf 125905692565637)) (node (lf 4228309023) (lf 7822284265248361283614) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 738675560435449868) (lf 1843423) (lf 1843423))) (node (node (lf 114908697043081) (lf 3457327) (lf 7674638249566820237332) (lf 114908697043081)) (node (lf 130304007577765) (lf 1144014370574942262) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130517865746268182) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 3228009) (lf 828759092217905184) (lf 100615985504407)) (node (lf 16308936883) (lf 9297942723055982067736) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 1098975076504469552) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483134469) (lf 7852466233) (lf 1098953083653980168) (lf 2483134469)) (node (lf 34636831121423) (lf 1008900885470511148) (lf 8560262124484747264048) (lf 34636831121423)) (node (lf 12953526425) (lf 864776897878818844) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 9372081008709192351820) (lf 680011) (lf 680011))) (node (node (lf 9887797121270128132100) (lf 3211529) (lf 747675606019473422) (lf 9887797121270128132100)) (node (lf 11879637157) (lf 954848892573876252) (lf 11879637157) (lf 11879637157)) (node (lf 1581121) (lf 8265105202209998159902) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130485979371716622) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 8707908119275567382548) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 112159850627148) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 7379562416274619760686) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 101163324604448) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 3187075) (lf 1071971067906097184) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 7822284261949826400280) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217428) (lf 9298059833138968330294) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7583965233) (lf 1130538758749208632) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1543626759) (lf 114852565098911132447113276) (lf 8707691939896383438856) (lf 1543626759)) (node (lf 53328528793629) (lf 963869287243235380) (lf 9076734934150581715000) (lf 53328528793629)) (node (lf 1466539) (lf 9298113862040845713436) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1144052852273938544) (lf 2056395) (lf 2056395))) (node (node (lf 6346382602072256233604) (lf 3424537) (lf 7969930266636251168782) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 783720902826508332) (lf 12416589961) (lf 12416589961)) (node (lf 1459221260487196744) (lf 810742498443296812) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1925351) (lf 1107970730014720014) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657349) (lf 3293509) (lf 7674593214670058078230) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 1144052853481914492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663119) (lf 9298167915131978907694) (lf 1663119) (lf 1663119)) (node (lf 110016382146554406048989228) (lf 972867689868099620) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48932092846101) (lf 94568939913260) (lf 6494001601647080685604) (lf 48932092846101)) (node (lf 65424767508503) (lf 9371864807339775852568) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577667287) (lf 900825486107148352) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 1130533264412213352) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 9740205143286557491204) (lf 1040509) (lf 666609712812425228) (lf 9740205143286557491204)) (node (lf 1400995) (lf 1008922875703066708) (lf 9076843033735778336848) (lf 1400995)) (node (lf 8389107741) (lf 7895990176750040891422) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130517864806744072) (lf 16980386013) (lf 16980386013))) (node (node (lf 87420906365063) (lf 3260709) (lf 747678904554356756) (lf 87420906365063)) (node (lf 15772016811) (lf 1135002773273673774) (lf 15772016811) (lf 15772016811)) (node (lf 5973286921) (lf 7896107278036934131756) (lf 5973286921) (lf 5973286921)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517))) (node (node (lf 1237015) (lf 3490135) (lf 8707908120375079010326) (lf 1237015)) (node (lf 106114751783085) (lf 7526983234382605828120) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 9298023803242437673012) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 1071947981182058534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007061) (lf 819744752580083736) (lf 8560262117887677497380) (lf 119309428007061)) (node (lf 135801968418983) (lf 7084261378811794538524) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 9371909865326282195008) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986896951) (lf 1108016360619688046) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1204359) (lf 7986913337) (lf 9002677715489687502856) (lf 1204359)) (node (lf 85837127663781805736280084) (lf 783715955963707422) (lf 9076861025044543668262) (lf 85837127663781805736280084)) (node (lf 3825639449) (lf 8264952078723155656732) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 1144024264971518024) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1006739467) (lf 3162371) (lf 8781587004781436207116) (lf 1006739467)) (node (lf 10846928735012479320070) (lf 1008889889079164952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341855) (lf 9298023791147809767454) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1130504670935449612) (lf 17114587351) (lf 17114587351))) (node (node (lf 936828446616682632) (lf 3244337) (lf 8781442893991406600212) (lf 936828446616682632)) (node (lf 130303739076749) (lf 963875883037933632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 7084360467899201519662) (lf 1925323) (lf 1925323)) (node (lf 1958119) (lf 1062934734277804054) (lf 1958119) (lf 1958119))) (node (node (lf 118209782161559) (lf 3195245) (lf 1062946276330831904) (lf 118209782161559)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 7379562420672666271798) (lf 5704933397) (lf 5704933397)) (node (lf 7584211025) (lf 1130538758212337712) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 303109) (lf 7047159865) (lf 9002749773083725561864) (lf 303109)) (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 9076770958549554233392) (lf 86440483642843358226989070)) (node (lf 516147) (lf 7822320292945868685340) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 9298167936022699835476) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3326217) (lf 1071934784021987342) (lf 95118293049483)) (node (lf 12416589991) (lf 1144000076923781148) (lf 12416589991) (lf 12416589991)) (node (lf 4362477601) (lf 9298167906335885885470) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095056) (lf 792718756098211854) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46732801122323) (lf 3440955) (lf 9076861015148939018260) (lf 46732801122323)) (node (lf 91276186993368266130636814) (lf 116557897138260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963875027697804) (lf 864786793483468846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726059) (lf 127553751547936) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 3441021) (lf 1062968266563715104) (lf 48929945346069)) (node (lf 134702591025301) (lf 9371810764144247308312) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854716052) (lf 9371900852629469298742) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577896691) (lf 1062963871671484496) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134560903) (lf 1139548161054572732) (lf 8707800026287440527368) (lf 10134560903)) (node (lf 35736342732825) (lf 1144013272338382900) (lf 9076770962947600744504) (lf 35736342732825)) (node (lf 2056363) (lf 1008892085954936860) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 698134917183275016) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 8707836058382994440206) (lf 7527046286980775231620)) (node (lf 828759099600830600) (lf 918828891647868972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1459221260487196676) (lf 7527091331768779194412) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925283) (lf 81372115107860) (lf 1925283) (lf 1925283))) (node (node (lf 117108257235077) (lf 3457357) (lf 8707655918795945803798) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 7084252369413516525592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958031) (lf 7084369478396991160372) (lf 1958031) (lf 1958031)) (node (lf 139104127590605) (lf 1098968479434702884) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092846089) (lf 105564056191040) (lf 7969786163542802956324) (lf 48932092846089)) (node (lf 65424633159703) (lf 9298113859841822457880) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 8265060184905422045248) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576181) (lf 1130537662458789992) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1188989885655097348) (lf 1040497) (lf 792710503452639244) (lf 1188989885655097348)) (node (lf 55528894341157) (lf 123156241973344) (lf 9076897076931306881104) (lf 55528894341157)) (node (lf 16980123837) (lf 7379508364282998194206) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 1130531058946473992) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745239183) (lf 3211559) (lf 972858889278324756) (lf 11745239183)) (node (lf 24741897609229) (lf 918833289694380084) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 8265060173910305767468) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1098959681194197012) (lf 15638241445) (lf 15638241445))) (node (node (lf 47830836387863) (lf 3490139) (lf 9076897045045469675542) (lf 47830836387863)) (node (lf 106114751783057) (lf 7084324427007554584600) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206673) (lf 9298059832039456702516) (lf 15101206673) (lf 15101206673)) (node (lf 13503584177088541573166) (lf 1130538757541249062) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 972878684850667668) (lf 1008895936929988632) (lf 9076861023945032040484) (lf 972878684850667668)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 1135012667536048192) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975031351) (lf 5534653800828964536328) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1335443) (lf 7986815065) (lf 9002686722688942260232) (lf 1335443)) (node (lf 121506572181645) (lf 918823944785068062) (lf 8781478938181588418608) (lf 121506572181645)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627771322520) (lf 9298113888429124780108) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13624254603) (lf 3227907) (lf 9076861010750892507148) (lf 13624254603)) (node (lf 12282355879) (lf 711654512695427100) (lf 12282355879) (lf 12282355879)) (node (lf 17114341567) (lf 9298059819944828796958) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1130531059214909452) (lf 17114587295) (lf 17114587295))) (node (node (lf 1543675923) (lf 3424565) (lf 8707691946493453205524) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 1144019868133081152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996941) (lf 810743597954924590) (lf 5167996941) (lf 5167996941)) (node (lf 1892519) (lf 1098960780705824790) (lf 1892519) (lf 1892519))) (node (node (lf 118208171532423) (lf 3244399) (lf 936849882931986464) (lf 118208171532423)) (node (lf 33538930286629) (lf 9371756720948718764056) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 8265006136212335362102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 1130522266074546232) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 10000375941) (lf 1007731) (lf 7674638242969750470664) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 9003074054247129382960) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 9371846795140289593372) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1008923971792142422) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787525) (lf 3244303) (lf 7674584203072756809742) (lf 112709673787525)) (node (lf 15637880999) (lf 864777999537930270) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 9372080983420424912926) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 972862741193359374) (lf 876645) (lf 876645))) (node (node (lf 46731190509573) (lf 3350935) (lf 936831191234117654) (lf 46731190509573)) (node (lf 97318524477583) (lf 117657408766038) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712331) (lf 9298059828740921819182) (lf 1712331) (lf 1712331)) (node (lf 9224444023324234301610) (lf 134150821412896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 3359103) (lf 1062977062656868384) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 8265042148516679974936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 9298167919530025418806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1107999867945271376) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 8523800687) (lf 8707836055084459556872) (lf 11208351879)) (node (lf 10625612834976808796184) (lf 1144014371850010678) (lf 9076861034940148318264) (lf 10625612834976808796184)) (node (lf 4362575925) (lf 1144000075715706908) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1130485978969063432) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603750407) (lf 3408159) (lf 9003056021156922195982) (lf 25840603750407)) (node (lf 1044936280432230536) (lf 1135001673762045996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1892567) (lf 9371765739143089799212) (lf 1892567) (lf 1892567)) (node (lf 7315726437) (lf 792718756500865044) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136348821) (lf 3375445) (lf 9002839852772854530070) (lf 117110136348821)) (node (lf 62125695688749) (lf 8264843990133075312664) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 9297978767246163886132) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598604) (lf 936839992360697894) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84122774184073) (lf 10939924592) (lf 9002803831672416895012) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 9298122867041077215256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650839) (lf 7896161332227578953792) (lf 16577650839) (lf 16577650839)) (node (lf 139104664330421) (lf 1099008061853302892) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10268778631) (lf 8523751489) (lf 1107962482066194444) (lf 10268778631)) (node (lf 88255274414894044026257412) (lf 139648916504688) (lf 9076843038133824847960) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 9297969747952281223198) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1098963530357309448) (lf 1826911) (lf 1826911))) (node (node (lf 11745353871) (lf 3326247) (lf 1107966880112705556) (lf 11745353871)) (node (lf 59926403915789) (lf 1135006071808557108) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638143177) (lf 8265096202707324796972) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 738675561106538518) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3408225) (lf 1062939679260966944) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 8264916047727113371672) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229187940496) (lf 9298077846437966217268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140203773485231) (lf 1130517867491098672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 734173611149213724) (lf 7674674288259443916838) (lf 1269787)) (node (lf 9076626847213796245654) (lf 6420241642551826022428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 9298077857433082495048) (lf 6510288921) (lf 6510288921)) (node (lf 140204310323383) (lf 6493893499862860808200) (lf 140204310323383) (lf 140204310323383)))))) (node (node (node (node (node (lf 155655) (lf 1144050111280234678) (lf 6493920521460625080328) (lf 155655)) (node (lf 1269907) (lf 900809546141335580) (lf 8781587019075087368230) (lf 1269907)) (node (lf 31339772813337) (lf 9297933718055750565916) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764505) (lf 963880278936961096) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13490004101) (lf 8389533793) (lf 7674638245168773726220) (lf 13490004101)) (node (lf 15369412773) (lf 783709907710230552) (lf 9003074085033454960744) (lf 15369412773)) (node (lf 4362592303) (lf 819742001116659742) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 698139315498287116) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316511015049) (lf 3506477) (lf 7674593213570546450452) (lf 97316511015049)) (node (lf 130303739125925) (lf 1008906381753581622) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 963864885774172204) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 1130500273559961622) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834835) (lf 3342691) (lf 1062940778772611104) (lf 100615582834835)) (node (lf 7717969971) (lf 7084333434206809341976) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 963869283820683316) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 1062946279485440048) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 2483101701) (lf 958521) (lf 972852292208558088) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 810742501865848876) (lf 8781587024572645507120) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 9371954907919625748556) (lf 778315) (lf 778315))) (node (node (lf 42334217674763) (lf 3547567) (lf 8781325797102559870990) (lf 42334217674763)) (node (lf 100617059360903) (lf 864776900026302492) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 954849989938020382) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 1107970729880502284) (lf 6510223393) (lf 6510223393))) (node (node (lf 12013723795) (lf 3408183) (lf 9002947938064399990804) (lf 12013723795)) (node (lf 26941189349391) (lf 1135017066924834888) (lf 26941189349391) (lf 26941189349391)) (node (lf 7315496973) (lf 7896026214343152943150) (lf 7315496973) (lf 7315496973)) (node (lf 15638257865) (lf 91269867290656) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 1107986671322202144) (lf 7896026202252887867526)) (node (lf 93089501971846011145191444) (lf 819738702581776408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 7896107283534492270646) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161873) (lf 1071957876786708536) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1006706695) (lf 2056427) (lf 9002803816279254106120) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 900818892459933748) (lf 8707800052675719594040) (lf 8191210140077751713934)) (node (lf 1564843) (lf 7896161312436369653788) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1135030259722092640) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093893) (lf 3277079) (lf 8707610878401625505806) (lf 112710479093893)) (node (lf 12416491657) (lf 86871083188254) (lf 12416491657) (lf 12416491657)) (node (lf 5704884297) (lf 7084360466799689891884) (lf 5704884297) (lf 5704884297)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3178821) (lf 6493992586751244533782) (lf 117108257235091)) (node (lf 105015105872015) (lf 1144037460319125600) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712271) (lf 954858786031042606) (lf 1712271) (lf 1712271)) (node (lf 68727060930605) (lf 792723704772952100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 48930482233365) (lf 89620399390744) (lf 1108015258624950304) (lf 48930482233365)) (node (lf 1499191) (lf 8265060162915189489688) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 7822320312737077985344) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679221) (lf 1130537661385048152) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1122313) (lf 1148555360443547838) (lf 9076861008551869251592) (lf 1122313)) (node (lf 319523) (lf 1135012670153392192) (lf 9002983999846767853648) (lf 319523)) (node (lf 8389107765) (lf 9297933719155262193694) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 828747552714588168) (lf 8389369885) (lf 8389369885))) (node (node (lf 1215997190170861574) (lf 3178789) (lf 8707538824106122330132) (lf 1215997190170861574)) (node (lf 11611234443) (lf 954858788178526254) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 864785693971841068) (lf 7047094345) (lf 7047094345)) (node (lf 893029) (lf 972862741596012564) (lf 893029) (lf 893029))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 9076734915458884042774) (lf 7822230218758660702340)) (node (lf 1369155863667154990) (lf 6715326495137909162008) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756680) (lf 7896071253637961613364) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135037413527748780) (lf 1130531060959739942) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007063) (lf 774708756306296856) (lf 8781587017975575740452) (lf 119309428007063)) (node (lf 135802102669479) (lf 1134990677303492632) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 8265105220901695832128) (lf 48934106603545) (lf 48934106603545)) (node (lf 1103514964915290292) (lf 1130538762238869612) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 974965) (lf 8559955857719852957704) (lf 1204357)) (node (lf 51129505521685) (lf 1134996726765027356) (lf 9076770953051996094502) (lf 51129505521685)) (node (lf 3825655833) (lf 7379508363183486566428) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493385) (lf 9298167929425630068808) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13490135177) (lf 925761) (lf 8707691942095406694412) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 900803498022076440) (lf 9076870070726705397868) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 747682759690207244) (lf 17114603743) (lf 17114603743))) (node (node (lf 114910844559501) (lf 3506479) (lf 7969786154746709934100) (lf 114910844559501)) (node (lf 103915728511117) (lf 900825488254632000) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486246156249423882) (lf 1135001672419770412) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1908967) (lf 1130522263792844822) (lf 1908967) (lf 1908967))) (node (node (lf 118208171548823) (lf 3309929) (lf 936845484885409824) (lf 118208171548823)) (node (lf 12282388627) (lf 9371729699350954491928) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 1135006070466281524) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584211049) (lf 1130537658700693552) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 106501) (lf 860249) (lf 1107960283042938888) (lf 106501)) (node (lf 52229017165839) (lf 94568939651116) (lf 8707836077074692112432) (lf 52229017165839)) (node (lf 864792845495992472) (lf 9298023790048298139676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007699) (lf 8265105231896812109908) (lf 1007699) (lf 1007699))) (node (node (lf 86321394720907) (lf 3227913) (lf 792711602964267022) (lf 86321394720907)) (node (lf 12416508069) (lf 1008892088102420508) (lf 12416508069) (lf 12416508069)) (node (lf 35737953509409) (lf 963857189192777758) (lf 35737953509409) (lf 35737953509409)) (node (lf 1013431976714764496) (lf 85221680873486) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1220629) (lf 3277113) (lf 9003056024455457079316) (lf 1220629)) (node (lf 25841409253391) (lf 1135019265948090444) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 7527136368864564609070) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133265261412394) (lf 138001057775648) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 18143619768341) (lf 3219847) (lf 1098992666072973344) (lf 18143619768341)) (node (lf 134702322573461) (lf 8265006119719660945432) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 9371846809433940754486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 972891879123910736) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617368583) (lf 139104664527069) (lf 9002839845076273135624) (lf 2617368583)) (node (lf 35736342749209) (lf 1008905283517022260) (lf 8560262128882793775160) (lf 35736342749209)) (node (lf 1466523) (lf 9371900838335818137628) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 85221547401228) (lf 1663131) (lf 1663131))) (node (node (lf 7526974222789667537028) (lf 3375389) (lf 8560226076996030562318) (lf 7526974222789667537028)) (node (lf 15637881009) (lf 810742500590780460) (lf 15637881009) (lf 15637881009)) (node (lf 1459212463857270788) (lf 9297969755648862617644) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1990887) (lf 1130538755930636302) (lf 1990887) (lf 1990887))) (node (node (lf 99516339658901) (lf 3342661) (lf 9002758787979561713686) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 5829873772398985314328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 9371954891426951331886) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31338296188937) (lf 95668451541038) (lf 7674593222366639472676) (lf 31338296188937)) (node (lf 30239992635415) (lf 7896161310237346398232) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384919) (lf 9298059838636526469184) (lf 14564384919) (lf 14564384919)) (node (lf 7852433461) (lf 1071984265065775208) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1188989884648439812) (lf 8523849841) (lf 8707529812508821061644) (lf 1188989884648439812)) (node (lf 1466531) (lf 1135023665269669972) (lf 8781713142954398154832) (lf 1466531)) (node (lf 12953559221) (lf 8264925058224903012382) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 972862740790706184) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731956871) (lf 3309861) (lf 792714901499150356) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 1144009972528431150) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 900814490990870572) (lf 7047028745) (lf 7047028745)) (node (lf 827429) (lf 1062934734143586324) (lf 827429) (lf 827429))) (node (node (lf 17044108140563) (lf 3277145) (lf 9076843001849941131286) (lf 17044108140563)) (node (lf 97318524526737) (lf 8264852997332330070040) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432081) (lf 7822320306140008218676) (lf 14027432081) (lf 14027432081)) (node (lf 69826438324271) (lf 1098969578946330662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119309428007049) (lf 900809545872900120) (lf 8707836070477622345764) (lf 119309428007049)) (node (lf 135801968418967) (lf 7379409283991684235292) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 1008911877164236864) (lf 5973401673) (lf 5973401673)) (node (lf 8523800663) (lf 1130538762373087342) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1335431) (lf 974953) (lf 7674521149379438624776) (lf 1335431)) (node (lf 85837127663781805736280076) (lf 810737553727979550) (lf 7674674293757002055728) (lf 85837127663781805736280076)) (node (lf 4362543129) (lf 810733702350274588) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905638552) (lf 9372081006510169096264) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 2885804043) (lf 3187075) (lf 9002947933666353479692) (lf 2885804043)) (node (lf 10847144912193109418018) (lf 83572548304920) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575607) (lf 9371810767442782191646) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 936833944040112140) (lf 14967038111) (lf 14967038111))) (node (node (lf 7674638247921714299016) (lf 3309873) (lf 9002803822876323872788) (lf 7674638247921714299016)) (node (lf 6936768500368374268044) (lf 1008911879311720512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 7527082325669036064814) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 3244397) (lf 1071953475719790624) (lf 100615985488019)) (node (lf 31339638579237) (lf 8264952076524132401176) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852466261) (lf 7527136373262611120182) (lf 7852466261) (lf 7852466261)) (node (lf 7584210993) (lf 936849887965347896) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 9463472261) (lf 13872483031964266987576) (lf 6494001586253917896712) (lf 9463472261)) (node (lf 86441664234464075638292494) (lf 819750800632234030) (lf 8707908134668730171440) (lf 86441664234464075638292494)) (node (lf 417835) (lf 8265042150715703230492) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 9371954912317672259668) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093899) (lf 3195149) (lf 1107963581577822222) (lf 112710479093899)) (node (lf 11879637129) (lf 774706006990356510) (lf 11879637129) (lf 11879637129)) (node (lf 96716463925156082222497824) (lf 9371954882630858309662) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709958062288) (lf 828747553117241358) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 29139004497941) (lf 3473723) (lf 9076897043945958047764) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 1135023663994601556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 9371810776238875213870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 138004279394336) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143619768329) (lf 3473789) (lf 1071975465952673824) (lf 18143619768329)) (node (lf 134702859460757) (lf 7527172385566955733016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 8265105215404137693238) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1130533262801600592) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208302727) (lf 1139548160517701820) (lf 8781587002582412951560) (lf 11208302727)) (node (lf 53328528777241) (lf 900819991971561526) (lf 9003056044246666379320) (lf 53328528777241)) (node (lf 2056347) (lf 9298167905236374257692) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 698136016694919176) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980976582788) (lf 3490077) (lf 8781623034677966864398) (lf 7527046286980976582788)) (node (lf 1044936280432230564) (lf 954857688666898476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1761481) (lf 8264961094718503436332) (lf 1761481) (lf 1761481)) (node (lf 1990819) (lf 738675560972320788) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 3244369) (lf 9002803823975835500566) (lf 117110136316053)) (node (lf 8781505959233624260750) (lf 7379400274593406222360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 7379517383576880857140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127590573) (lf 1107975678689460260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107210772) (lf 112159850332195) (lf 8560081973902582349860) (lf 84628054252200188107210772)) (node (lf 93694038668630720082395158) (lf 9371900836136794882072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 918839884616663104) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 1108013062084804712) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 84122371432583) (lf 1040481) (lf 828739301008474124) (lf 84122371432583)) (node (lf 10773132750418740527108) (lf 1135030262339436640) (lf 8707908156658962727000) (lf 10773132750418740527108)) (node (lf 12685058221) (lf 7822230222052832739358) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1062934733338279944) (lf 16980353229) (lf 16980353229))) (node (node (lf 10671480971) (lf 3227943) (lf 1044916484389994516) (lf 10671480971)) (node (lf 26941055082509) (lf 954862086713409588) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 9298077842039919706156) (lf 14564335817) (lf 14564335817)) (node (lf 16443613413) (lf 1130537656821645332) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447000599) (lf 3539291) (lf 792723697592205344) (lf 47832447000599)) (node (lf 12953460909) (lf 7379472332187444281368) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 9371846808334429126708) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541540398) (lf 828759098861748272) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7969822186296669536392) (lf 89620399128600) (lf 7674638259462424887334) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 711654510547943452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1144019866925006912) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 7674476113383164837896) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 729663413244969092) (lf 7986815033) (lf 9076473698983914684424) (lf 729663413244969092)) (node (lf 846763051944411276) (lf 1008895937332641822) (lf 9002839867066505691184) (lf 846763051944411276)) (node (lf 101717107974297) (lf 7379517370382741323804) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 9371900864724097204300) (lf 778333) (lf 778333))) (node (node (lf 11476787339) (lf 3293443) (lf 666610812324053006) (lf 11476787339)) (node (lf 11745419399) (lf 774704907478728732) (lf 11745419399) (lf 11745419399)) (node (lf 12819292335) (lf 9371846796239801221150) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1062934733606715404) (lf 1843297) (lf 1843297))) (node (node (lf 82814444134824463330082835) (lf 3473717) (lf 9002839851673342902292) (lf 82814444134824463330082835)) (node (lf 8707709974640019669132) (lf 918844284810657864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241787981) (lf 9297969756748374245422) (lf 6241787981) (lf 6241787981)) (node (lf 1908841) (lf 1130537656955863062) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 3285391) (lf 972878680487821344) (lf 118209782210711)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 864791191529979958) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 1044936279022436408) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074117765) (lf 1007723) (lf 7969786148149640167432) (lf 11074117765)) (node (lf 855771350710796430) (lf 95668451278894) (lf 9076861030542101807152) (lf 855771350710796430)) (node (lf 1548459) (lf 7822338307344378200092) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 9371954913417183887446) (lf 1827027) (lf 1827027))) (node (node (lf 95118293082253) (lf 3424531) (lf 7969732108252646506510) (lf 95118293082253)) (node (lf 15637733513) (lf 900806796556959774) (lf 15637733513) (lf 15637733513)) (node (lf 106115624304824) (lf 7527055302971760164908) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 1044920335231418382) (lf 827427) (lf 827427))) (node (node (lf 46732801187861) (lf 3375425) (lf 972859988789952534) (lf 46732801187861)) (node (lf 131403519221903) (lf 1135024763506229334) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 8265060175009817395246) (lf 16040730827) (lf 16040730827)) (node (lf 1941613) (lf 138005084799008) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 3383707) (lf 1071984262045827104) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 900803495874592792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856315822102) (lf 9371954895824997842998) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16309182643) (lf 1044953871208480856) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1171591) (lf 115457101795695841518534718) (lf 9002983960264349253640) (lf 1171591)) (node (lf 10625756950164884652056) (lf 900825489529700416) (lf 9076897063737167347768) (lf 10625756950164884652056)) (node (lf 4362575917) (lf 9372080982320913285148) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 85221278220296) (lf 8389369941) (lf 8389369941))) (node (node (lf 9961448981879698046982) (lf 3440927) (lf 8781713106670514438158) (lf 9961448981879698046982)) (node (lf 1044936280432214152) (lf 1144008873016803372) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1761415) (lf 7379562415175108132908) (lf 1761415) (lf 1761415)) (node (lf 7852597349) (lf 1130500273425743892) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283269) (lf 3391829) (lf 9076626829067826954262) (lf 117110136283269)) (node (lf 62126769446959) (lf 702645112269930520) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 9371765743541136310324) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598572) (lf 1130517866820010022) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094462613) (lf 138549405024380) (lf 9076590807967389319204) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 9371909843336049639448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 8265096213702441074752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134705544077493) (lf 1130537662727225452) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13490004103) (lf 8523620417) (lf 7969732107153134878732) (lf 13490004103)) (node (lf 12148121765) (lf 1144052854756982908) (lf 9003074076237361938520) (lf 12148121765)) (node (lf 16980091053) (lf 7084369466302363254814) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1130537656016338952) (lf 6510338135) (lf 6510338135))) (node (node (lf 6420178585566483398790) (lf 3375405) (lf 6493992585651732906004) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 1144013271063314484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270217) (lf 954857686519414828) (lf 14564270217) (lf 14564270217)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 1098968476816801824) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 774702706307989528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 8265096207105371308084) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 972874286937866288) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 774708756574732316) (lf 7969822193439333613606) (lf 237595)) (node (lf 9076653869361651826838) (lf 7084324429206577840156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 9371864833728054919240) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 8707502788712033533960) (lf 140204310192311) (lf 140204310192311)))))))
set_option maxRecDepth 524288 in
private def p38912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177aa00c59909a54ffe30e84d70c2d4ff60dc9178a7f706dc8bc53f987aa4f7a9fbc07127eb25e445953f38e320ffe02c84e087fb0ff422283fea7e300dc08093b282ff0134115817ea6bf09949af53df84ce4f7a9f7c1a7034a003c0798090a7db099c194829901be4fae47b88bd934e22f29f4c6cf27cf173c27053e5801e002c0d053e38016068a9f0c26705324e2c03853df8e06014414d53dd933e231a9edc57526c10f16142815f07830f1421e83c0a7b319a49ebc68b0d614f560c786970bbd4f4e34686b4a5fb129c97e53d1835243c40e5919e835307240ea90f4834b06a400a81a4a56304840b047e98cd2183c35847e58fd21b243f24767803202dc95847638ece1b1c3b149b7936e24164d18904a79f1f2c3e78de2a79b0b8c19c53cb8e621e1a9e4c09901994f1e3da87e2a78b03dc00f53c38dae007a9e0c12103454efe36286c70f0d4ef649e8990a777126c25f427984ca00b417e8278a77304840b353b7813203fa9dac6930ca14ece04c80d090171ed43f34807900e1b3c40553b1a44a489c3c49222a75f126c26052bd840a4af432853ad82964e8a9d5c26b05571c6c15553a99766221c5d853a7887e111c35cc37709811ade35c86350d6d27164e2893b8872251449d53a587b6270c494c9ab12514e8e33a9296848b12941224225840608929d0c099019d4e7e1048203019d4e762c387c0a6f34de491142e784da0b9c00f539ba53a10b40b0539987960a6a9cbc0ef0231497e92f882b1052495292fd25f106a4a0a9cac38908b1493e40a8813249d4e4e2208453062d4e4613587170db14e3e13381b707aa01ac9c6c29b2717260445553898252171c2c75387a70e2bf43e48af6a70f1f2c3e78b36a70b01bc474c8e9270726bc4564915934e24529c0c725053226044c4495992f225629bfc9ad12214df64d688aaa6f70b941a64961935625829bcd229102248aa9bbcb191562092c56353758db221143dd86509353105c2078d9e84fb0994971827c9147228c4d453738c7a193c299537184ca09e25f7cc2317de093c5ab536f80aa02429b6ca8304962a329b5d36b1cb606bc72c536b838606dc76853698e161caa3dbc8450f6d4d9e37084e709a14d9645c88eaa6c7144429953618d1a1ac23dbc7b70ca14d7e1cf86e3006209ea9aec7dd10a94d6e090816281af1a74254886881a7034c00680d6831b12840c6535990861a543ff8866a6af0804246817304714d563ec87d30db1090e102824290af210c24e868f10ce1c4c23a866d10ae4d4e398816aa6a31a3c9a7c843093a21a29a6c5bd26974bac46f5349910221b4724534797c222045f15345a68a37cc6f7886f1be14d169a28e4910e6391a9a2c87d1112392a44dc67710ad131628a88470d321dec43484470e7905ae420885510ae1ed437b86d882cb0594007816a8987131421d84c29133002444d88988a57027429580d0919b26ac46653438bba4cd29a0c4a710d54cfe3718278a67b151485a533b8946219299cc5a90c2d4cde2e684e0a66b0fd499053338f6a0fa4404533187221162997c4f924031c3c27051ffa3fe2074900520f906a207c907532d87120fe2995c2f106fd4ca609081a690d7210c435492f933e24ba993c6710ca1230e4d788c2933726b44cd45438a7a150c2ea86509d8f3b1c7628650a64b4c8c4c5494d92f22532991c9af11d14c863da8808a63f0e54217531d8b9e13dc270531b82461162478c5cd1011228645088f081470824051496f933e25ba98cc66b0a2215b429953178502007a98ac547260b15141a948dba60a236a989c6f90ec14c4642182ab0e2e1c6c435530f84d60aaa986c12703414c2e09081a0a61315dc35848d78cde235a983c47d04454c164df897aa607056c0a5801e82ab051c0aa801ea603151c7bd42238cea088a97fc6710b59091634d820501fa0912973c20325cd4bf642186990f0a21a297dc26b0e3a0aaa97cc473098122e64d388b8a5ef11d426052e584064b924cbc9a7132d248e3da87e0914f229c49152f58cda11ec979c84110ad4bc64d78948a5df0004373874d09a2265c4d3894a92cf26fc4b352ed91a225f2480c9b3120125b64bf896ca5d7228c4b552e992da25fc49552dd84064b72973c67925cb11cc11252e3929a25e447740cb8cf2032a970c91d1356234a96ec67b25b921964218864a5bf25244d7898aa5bb120411252db86e24b2a96cc91d135626d296bc8a312520f6a96ac70d0e554b4e3628804a5a34b44414882b233d4b468d0882d23654b3e8d291b9106a47024dcc8a513714b363898804a59710b425d529b88524a6a964c44d06ad4b1e0638224a58b09b41378458a5870b9418e52c1902620448d952bf928223464d988d0a57b04a4121491b9366246a95dc5e50b02167295cc5810b794ade0ff866704294ad62bf8650a56711e40a79296915322a44b385bca5630894110847902cd4abe1c183daa55b10940fc418d840a063412152ab91ce26064d688f2912f225c4c086c2921b268c4864909937e2422954c121003d4a9e1028244a54b16142d752a3850a0b6a950c93f253f26fc46d48e192fe23824dec9bf13794a76213929b88de12ea94cc4770631032e10180cb11af11f411248a5914a235a84ad093210e1e3484a42238406054411152978406088a94ac08f03f54a4e39e84530ca1) (ReplayFast.packedGroup 6 0x4796074801ea3c30ebc22c43218a2e194218dc31b087e0c828e9c6390aad473e09781f492eb041c07f49398c6610e449c897491e713ac4795179806623ca8a4d411220313fc2e693f2a0671cc43ae493992fe24e24c8c39502cd23f649e88fc9307144429b495f84ce0cac3c993808ecf19e43b3429ba0660cec277829a929326cc4af48f38dc2500245dd2bf096d0a6e14d947923c522ce38d83e726410a6e19d93371176474c81988f30536012c15a91ce8ed7099c199829885370ceca08829b0ed6452403188f320660fa48bc948685371dac8a4806311e640cc19d88ad116651f44d78979239e252447d82670e060a6c1e39329220200948f280632652440419d8719264247a436f93fc8ed740cc3b593fb290d1dae19d88ad116a22cc4d7893d12f2260c4c888fb28fa473c133870327f20a649ef91eb078e1c64990880923d21ebc36f872523c2479c3b59408a8fb51f447954898f1e1c92a43c07320655216133829aa8af099c3819456860b1cd4182547d91760ad48e95179a65245e2a0bc02900e1478619d8713282d0aae030826b07ea0aaa479c8f323c1000e001806e917722eca3cc82f0675502e01281cb00e14df6133940a8b7716ec4b5c63312d626ac4b953378b9a504285ec7032831268637086ff0f261c9245dc8bb23c523ce418833a91770d6419d871f05be0b6481988f3229201840f383e50e3a173c97d84e1034a0c8c07e84e3045242f4023802901ce01bc9be88ba91e740cc9fd903300920d6419d871f05be0b6499b84e300ca00a403888b5127a268447991eb0b9a09ac19d83e70556201c191878510b6479c37f87930eed4ef645a93bd0e494cde1ac833b0e3e4cdc16c5473a77a22d2a14c7852681505e9909416a7cf1e7c392533780ca1c7427085cd23cb47ac479c817067751cc19d903305a6479219dd1e5067623cc8a4806327ce51e2479c8f328fa0cec1ea91eb285251e22ecc5d9266d50a647983c723ca1c3c19d84e3285123ce19d91e509da478c47991492907018c9f348f3a3ca51cc16791d3005251f402582672906017c85e8329052a23cc4d688ab27f601aa2d0c5a10ca1520e19d91e509da478ca3e804b04ce0fcc8f5870929060a6a2a9c5530ca1520e9fd802911e626b4455947d009601aaa40c70f0e5551fe03185dd09c151f68e791e5057a51caa3dc4e328ed51cea3d91e50de651caa3dd1e50e1e508419d547989da478aa3bc6f30e5551d611580e6932b26bc4ca5473a3d2209c8f0547181c651be4d688ba933b269c4ce545385f61b9c2939452a8db4dfc1b2545b84ce516aa35c77311fa24f44d0543f91e626b4455806aa843138c395499f8d1e1ad2498c2fb0a4e02b2463c9bf126210e2405c8c7133e22c219dd1e50676508402f90bd00b240cc031914900ca473c022943f28d6478c0df946900e60f5445688b323d626bc4bc894911f6506435d880aa8d750fc27e82670e1e0ca4a0d88b312f223eca0c82950e120f1c8f594298b9a2024364872aa8434784a1491e10e1e13f439586f3284151a6133832900e64e2c14a5467893a1302a32c8f3135a22aca0d541984ce5062a31c7b5100551663788074a84b1bac9fec59b09a516d60f5803901210cee19d903323ca16d416991e08b6b1c3c28084e10b6a17748f593e728b116d616991e1285216d428083f3229247848f583cd057e0ff49fe8ba08b6b47848a48501057e473c1e48089160650941fe45b18b6218dc2da546188e20c5aa2fc6910d69517633a8220a8b70a641b3937fa6fe23caa2cc82123c523164d688c48d7f1afc35d945787920a6aa2ac5110aad4e661339398a8a71cb43a654518f7a1162a20c11d030150ee01e92a8a7cf1c3c27e93e6a8671b4400f542587e650a299bc5d30ca10fce38684fd266d0cee8f283f328490c1619d8305013e0bbaa11c66d27b50fce1f986db28a250ec8f1538d8f7211621f9c6bb0db651448f186bf07e6473c025941b115a22cc4d78979129223ec14d8299078e5104a1991e10bba4e348a443f3a8461b6ca28942887db0fb41f98458a8a31c3ca27c4fd0e55190632086b4a89b4e0c0365179a202070c8bc544b80320352a24c26700964e66384939880eb1cc43b0407380e6000403a54478052134aa22c70f288713f4a1ec6f10e554ca60ef9328a857501c3ae5425a3ca50948f1943d239e012ca1591e1283622cc4bc88fb115a26bc4a4804b04ce202c8f5870905325106a2091e7059e0cac8e9480b8052134ca028599101647a41da9100a883155485e8329287f0b3c8e9543da856508aa1dc81923d550e607a8118a86f234446e543585da1162a19c70f10121ed4a1691e8a863155408c5383a7062522a17c21b02d150b60149404901700a426994050b2247a4379880aa8575094a14c83323c5509638784fd09c2173c2e6914923d60124a0d88b312f223eca1291cf284f099c38483d50535509638784fd09c217348f5881b28470af48f05421904e47a2a0fc59109a550762588366a83700a4037538d84ce06f41e4938d00e550661948298861f12a434e824286070c3c1818458a82f208c8f4541580160054a09c5a9076a059aa08c81723d5503e40388090e264d42a06c6410a61172e36987868b8f172c2e38650a8170cac14c540984ce1c0c36154078da61f82a02c6eb0b2e134aa01c6070b0a)) (q (ReplayFast.packedGroup 6 0x23ac2a5946f122a194407188f9012a427247cc36305e2038c04994b30cf203320c1c8f5264609ec36d872a805753ac91f91710056427401b89af21c6013402c94cd2512140415f9201012248542db81ad05a60ca492e83c9052a23e49ee94f10305533694094cd0e065326a649214a99b01648b889af21c60134015909d006e4a04a75923f299a4854194829911ea4bc4a658091128a533aa65c4e32995533694094c9857653224d7d28122e2473c8fa94eb247e20cc92e82bb05a6485494480510dc626bc4af94cc935f13c4a6d416f86565332015d2810056438c0b789af239f0b1c16594e0935f0294a75923f23ea0c6c17b94dd15a50706377937125c6134a0b7d281011e138c8b894eb247e05bc90a81c124ba0b1c16991f5251200b417b86e30e0625c4991898b0e4a13ec3d592728383100c0e083c907fa2a2a0b7c0a529d6473c91f402b814a45c494094eb247e0254015816f0452023c4d79215239f0aec158925d23ea0c6c0e082f7150926bea75923f135e1c0c280928882df00ac047802b012a45c4026816e8bd306ec8e3416f814a140427d928924e614d40178523271e275c5608a91128e05bc44a402ba9d648fc0529171250200ac02c8091007600e48fa831b226a0bdc0da8a84805753ac91f80d922e24a04015913503d2471c92e84af045617a42618abc8bd308fc120940909361a5c5878b170bd22c52015d4eb247e02548b8804d023a00ac8e791c7041a0b1c8fa826505ee53ce05588b9001153c611591c6a99713eca6554ef84f647d2a76d3fb190153ae166925d05a253a64189288a9cf151494754e585724a22a71d32304f55386a649288a99f533c89a54df8d36090aa6ec4e529b7151c93954d9906a4a22a6bc1e329915356418925ca9a7053c23c8679252d534601a86e30e4a262c978932309a24dc428c82f127e1533e41a81e924b953362aa928ea99749cc94090e327d248fc16694c9906a49724c8c03509a609ec2c88990a7d31c0c9f454c789c613dca62d2730f224f6207ec3e501fa478a29dc92707b514d629a86390a75528e01994a2a98709ac38e80fd27da4c3a8f2c12123ca4f029f6c01f032e03fa07ec29d01fa06922d0d3ed271d06ce2d385a082fb04740d9817ca98316441ca8164a66b1c6c99a54bf88b252f61848735013552ee3d5879123b552e61c483baa96f0e4497d40e785da1b62072c0e7000a0392a5ac32d0ee552ce1b180e305e2024c06854b18d9a1d72a57c7390137026c1775475809a51d2a56d38f0a465292a55c5ab02cd47fe24d91fea95314849b354a78d4e159aa52d4110ac9528e2cc84cea943128c22c549f8cda21421f0c3e1034d52760289456a9370ed42d5549990664742a4bc6690b594fa685e87ab27d12e8e0e083cd0b722e8aa4ac7a727b1524e3358530a71f00bc9c75491a3a206e48bb548f977a50245b5548d8dc2257aa45c43b0801521e19492cea8ff08ac5b3547d88e64a5aa3cc49b047d518e1c5812ca8bb16649f554538e1651daa14c70d28c55056584817b1679504e35d84d0a82325444a554098d2209029fec0592401091e34e8246a7f71a6c12053ef8a4613429f6d2df27b14fae9ec86e10066262c97884d2a7d326044c493d88c371a3430d50bd809e42f29f3c70305314f864ac898ea7b31b84392539d8e2a13828f8c7ab0f3247c29c7c52326cd4d76090920ea67f02bc00f53118d224a9a968c09506664b3e07193eb05314b1e34d84a9254d4a4e5d78b6f04962d72927cb5f04b22ec2907c1a3034e12848ffc69b254d45e638e84e0937f036c44c49b380924e3a4d7c04f27d926b602d93ee9357012c9f0495f8e06257a4d3c6dd27cd269690791fe934709ac9884993908e4a4a4c3d2d1259d26160f6941292ff011c85e49798f1a514a4bbc04b28311afe02886be92e72044927497184ca4cfa0d4c1cf0351258e420935c90af215c9a8421583fe085211ac201046908ee100823a92af19e4963484d9072213213bc26504ed09ee132827a842f07fc10b421983fe0862108c1ff0421084e0ff8212847b080411e4239840208e211bc201046d0a5613382948533099c14c429784ce0a5a42fc83b10bd25162759178823f251408f48d9928a236249ec97f12c522d649e88b4913f25e444f49559346255244ec9ab113924764d5891c917f26cc45f49539366254a397c9bf0e5d24ce4df8932924b26fc492450f934e143a4a8c9a712ad23964d388e4916f26bc45b4895935a22523d9c9a50f651cbe4c9872e8d87261c3614937930a1b0a319c9770c6524d64b98632926725c4319450f92a2143a21cc9350871230649b8438917f24cc21c411f9182047a44ec8bf023d002644e8008912b2254004489f913e00229c0c20328b94d660f69414a66f180c9ec531d80c64fa297dc845273909e637482789137210444d52bf80c64c7246bc20311ad04b6103812c8f8321143e042ef84da0bba431c84310c5219e421886690d3210c434421f8406087a110c2030441089e1018226851f09a4147473d908e1cf242ac84110a9214e420885290a32104428439384de0e4a120c2050481091e1028246847f081411f4859908221628f5c699285147a638c947e860b09b418251e789464d6206bc84301ad478e03292faa293113422383f88677061400f429b85360ceca3c914923c5) (q (ReplayFast.packedGroup 6 0x1c8338047251e09dc94486ff0f2653ae03793f5131e4f62a6ec00720ce011c3ba806f2877001c833804704ee4a2494788ab13020ab490a937d86664f9a5bbc1b100e11dd6003802920cd0d06377940084ef1dd400390670a8e49cc13b80010092012c8b8921529062ddc94084f300e622b4978932329b6151c939800720ce520c94084f304d6017ca70937d213a44d404c943a84ef4a3c13b923f000e419c1a09135004a523c03588ab13020d1c90a88ad26464df4a6dc2b323e94df637788e311f30af492e43418eea151c939800720ce23e4014834091f3001c2749066868309dc91f928f0eea151c939879900be001c833806f115622bc4c0891512a20d1c90a826b11f2427404c803d0682007c090917091f3148c2b2434182da4a3c13b923f068e485413587750a8e49cc3cc805f0e1e026401e8341261e007c1598125071e0af447c83fb0876111c18c85650a32035247ccfe71fc608742a9c54d0aa50d1e383937c868300f413b923f251e1dd42a392730f323f9c7f1832306ca0d9c17884ad11f2471c257925d06820d1ca6d4341843600f404c805f258a007c0918143029211641a08401085d23e607a93c88eeb09dc91f928f000e419c871877524ba23e44c0941d057a4852a6bc56512a222ba47cc77524ba535c0039067008e22ac037806b000e419c2769281290623e2a6bc00720ce009c16491f48eeb001c83380290ee9507638389768eef0e84a79477584ee48fc947832d000e419c0239471115e24543cb941c8d831dd43608776a8e3001c833806b03aa06f4a384277a51e537413b909d0572485438394d729d64b4487154eb800e419c2a384e924e5535e94782b9242a001c8338277213a5374a7592732992535aa7bc51929eb1bbc26854c98e0e008ca6454eb858a53ac8fa54f38dda09eaa75c00720ce09dc84e802329ba01bca73c8ad25e2538637793ee8a27144c39e54dd800e419c02582b92429536e90a94d98e0e0a62995d28103a2471a13bc2cf24ba536494782b9242a1c1c003906700960b148fa827726560a6419994d78a8e438a995c00720ce009ca1f4277800e419c93984e9251e0ae490a8707000e419c02582c523ea009c167925d24e6532c87181030132535ca6c8071115a22ac457932313022394a4288c322e2016c07f82292906471c94086a504c212b4202932b04ed536600394cf20cd535e0039067064626aca67c1cf238d533633692f2a9971c1c02594c9866601bc9c58298a96713b4940548f800e419c0d881cb28e345c4a419280a7bb51c44554b77800e419c15e948324ba075494048f9a2e205be0db91c6800f001c0b78059006e2ddc92e81ef09fe0244086927305a64a24a75923f11f20aec90a87030dc2040487190bd13022624273872482df05bc84e53b58a464e3c3d594a482df2ddc92e94eb247e0b1c16982bb23ea4a2490a86e305ee245c47388eb1302245485e90e30a8e49cc3d5816f06c94dbe0f2936ea5bf125c94e4b77800e53a4284882725221bcca40493589a24b7c3924917805a0bdc9b848e380660e7c13d48c380a20f24a4245e98b3a176e4b08934837718d42ef402b831204b2003c007005647d20c1d32313161c920a0c585276902ae04a82f7005a0134132811d041a53ca003c007011202aa072c63f0d6102ae05591712502039493985e9028103960559171006a1bbc1388007250253ac91f810d213a0c6c8e382f703764dc447388eb011a51bc45c891501ca2dda0a0d28109ca02ac8b8800729d6050408090e3238e08ac352808d291d05062ac8271247e427418d853505ee148c5bc40ab800e4a04a75923f00aa060c055909d0202043487191c724e6139435288c324ba12bc0e9814111c624b42ed8261041608a48e7913503ba245a8e7c0350dde50041cf8ad7929e228413d4917a5624c2c1ca83c70831050601a86ef25e24c8ca0084d304f644d42c8839502824ee2461d28124e6139446182bb2429230ea75923f27d20b4c94445db895e074c13140aba9d648fc0c180350dde001c94082f726e2239c47588ef28de22e448a894d01ca500426984d1226a164429181dd26b649cc10581090156025487140e5a50253ac91f84e529ba49cc8718095238e1514055928f065a0d8c12580e48307020c003414183ba078c92e839f226900ae8e79280800f00ac02a928129d648fc0038021007600e401b91f5226a427418d859905ee05040c19289240217542ed82f70dde3f9c7f181c126e213944779273129a14f426a865115ae1464334857c830713ac0e0414189c60702003c02b2502060c871805529d648fc9ee9215000e138c28084fb251249cc37087030f561c942d0898b213a4bc404c94d1128a47d489a82692551001e9ee921500aa53ac91f8091035a07740f1913524ba471c25794b325120b2c2a391f524e615541cf80310d4a4a3c19587070f320d9ca2d8913122e001c4618959028217dc2b354b380aa535c04853dda9d648fc9ee8547057e49cc94487ab09e22c929eec2bb24ba1404a6c418380564a0406c81830a024a24a6594c88307015404881e324ba060ca6c49af809e0ca4381945a91f31eac3c994e724e5060ea75923f00aa02440f1925d238e12bc0ee91351fce3f8c15f870f24020b2c90a85d50bb647d40278329073e00c40c194190d761c1c13d928f11ce) (ReplayFast.packedGroup 6 0x4a04279940082fb22ac4628981115a099c1e4811d052a26fc0be54cf87fa0f2458154c3a3ea0e7ca7954b3858a53a21b1d23f06520d8aa44c37f058a0bc49b891f4a89f44d4a279289291248fc1a192150e06001c833802521c6011ca61806f27ea263ca47927329661b8c16091f4a9671e9c392548f8a8a0382a44c343242a001c833802521c6011c07090bd11f64fd4035806f0362072c27a9171250249cc38a92bea89f523c0039067004a438c023806b068648540039067059247d4070870b004a438c02388ad11564bc44c082cf247e506437686bb25221bcca27928128425222a27c0e10e16513aa44c00720ce0094a00547b8d4615a247cc4e327ea01ba1a1d4f125120d0c47c46ed8dda0e94035947191d209ea1a1c34329e24a24003906721c6522491f804728f647d40139471115a22bc978932311ca1ddc94894cf22e206f4a7d8395073e1bbc89a834929660592a67c00720ce533ca789289000e419ca44923f28f647d401390e3008e51c445693230eee4a4437992f10686038438b94fb073e44d4090872b09c653e484e94ff8dde245aa7cc03d13231bbc4c854db8d2e4a9aa3dd4f105664a221a1d4f12512001c83390e3008e0d0c94888f9000e419c0149471115a4c8c3bb94da868706b4a78928921c60acc8fa94fb000e419c01490e3008e522491f81ad01c21c5ca78928928f601b44569323056647d4377891706864272a59c20b238e08ac257825c868753c494494f9072a001c833802921c6011c0d680e10e2e53c4944947b00da22bc47288ad26464bc426984d10b221464a599281280244d401e82b323ea4dc41788343289605a2a59d4f125121bcca4480e10e2e001c39582b30a0647d49b882f106860fc608c80d28693001c83380290b2216a4a5984d28687522491f94f125120d0c8b881ad21c6082c8e3822b04ba12bc47c4343835a53c4944800720ce438ca44923f01c21c5c0238fe71fc6018415e925d07e24c3c159832306920d0c8fa802700d622b445792f1264624543bb929129f60e541cf913503c204848e39281095e0d8c13a82f7213a13b42698591285e1164a7ec7b907250fc6a789289035a438c1f894db29f7001c8338047004e01ac456932329e71bbc13d43f187d60fc40039067291248fca789289035a438c07080471fce3f8ca79845906860acc8fa802700d622b499186ef000e419c01380e10e724dc448b82f101364272a79c00720ce53c494482bd24ba06b4871804729e600a403588ad25e253ec89a839f29b553ee00390670052078494084ed09a653e637794daa9e753c4944800720ce438ca44923f008e16441ca8187000e419c15e925d035a00a403588ad26460acc8fa839f0dde44d448b909d285f00f4a1754f181c21514a61800720ce438c0239489247e00a403792730f561b8445692f109a2146c269865d115e25447f08fe50ace17cc2dd8119164a135c59e45bb8cfe16042dd54c381c2001ca619066a9cb1b8c48b54dd922a0d92a6ac6e32779531e39c82eea9135224a7254c58d324fb2a61c4f5296b15149395489856a53529f6c4a310cd4cae092858ea51f1b4c36387e683071b8c37f87930306245a35ec02304ef011c03740e1a51e09dc944878f01c24fd44c7948881c303848b893ed0d7a4274947827725121bfc0039067296a012c90a8073265649cc3c885a0a6571c740039067257e4caaa5ad3ed000e419c35e909d02df008c03740e1a7da001c83386bd213a008c024816f0d7a427413b9289115a4bc4070938f24e503869fa898f04ee4a2494794890f26038491f5489a7da4a3c13b92890dfe4f62070c0e123ea001c833804927da1af484e928f0a8e438ca6482ad24290386003906700924fb435e909d251e09dc94486e328760384939416f82de01c2a1dc0230dfe1e449ded3bd00dd0386003906700924fb435e909d004601bc455946f0a8e438c04a94f101c14fb6003906704ee13bc94453258a7a1dd62e485c30ca11af613b9289000e419c277928f04ee4a2437f800720ce1af48fa86e328761dd40259215264a0ad491f87930e4a263c9fa8072a64b001c13b86bd24ba0b7c00390670eea011c871809900964854135804922e2011413b92890d7a47d4371928f0dfe040c19e91e327da151c01e9273226a1e449ec932511c51dd6a1d827725121af48fa86e30eea4a3c37f800720ce522403854a78a321342a1dc27725121af48fa86e3251e1bfca53943b29134fd44c79488a94f06b400390670092012c0239171242a438c8e381d1039e4a0492e85cf01f950ee3ba800700de419a35ec775000e419ca5390e3008e01bca5390e3251e09dc94486ff11564fd4a1d899b131e48fc3c987250d7a52d2a53d4a7007e0264a6291350eea4a3c13b92890a8e49cc3c8805f0dfe001c8338b2509ae2cf4a6e9281298e263c9fa806f00e6012402581ad22e2530c90a54dd8f22072c03988af12a217ac2b354a7a98a0414939928f04ee4a243c8800720ce44d48e381c300e622bc4a894a6a98b00fc1348775251e09dc94486ff000e419ca6e90e30132017c00f812122e2012403793f5131e53cc08294c4a9e7001c833803f04d25374871805f0132007c090917100921dd403788af12a2049413b9289251e3f9c7f185470aa649cc10e87910aca14649d054dd8eea53cca6e923ea9e7)))) (q (q (ReplayFast.packedGroup 6 0xb8c1a44363804e4e14a7243498e06012c9f394850706122c1a1c339121a2302131c7030dc61eac3924261a89a501212ec02528164e0c479417d807e046a003c25d296a001c83390e3008e00a403788ab13020d0c90a817d23ea0b24160928912fe48fa0bec00720ce00a4a5a90e3008e01bc45692f104ba05f413081ed25025014a7c84d109a6471c0ef9171045606b42019323025e0d0c90a8fe11fca4dc413d846304c64a24167923f05e651a41e783d3118e0cc648c83aa84c722bc47294b30be602a412f426184ba52d4003906721c6011c014806f1156260445692f102fa0d0c90a8fe11fca0984a0c923f04c64a2437084d30b220cc40b282c123ea208ca599291014a4b743f2433184ba52d4003906721c6011c014806f115a4c8c0be8395076253ba131c343242a001c83390e3008e52d4014806f115626041309419247e0b3c12e426184ba52d4003906721c6011c014806f115a4c8c978817d0686485435d870309a24a2428c82c923ea4dc417882cf247e245c84e803d13220064a4780d084bb52d4003906721c6011c014806f11562604456932325e205f40978343242a099c7f08fe71fc63f9492e825d04c2098c1e383fd07f20e3ca42829516ce05b41c083890d761c0c1918329065e0cc4269928900c648fc2c894832912059c94086eb0082164c84e91f5012a09ec1ce889c84c709842598263072e4a9c34d839684c705f4259925d035a07848e3928116ce52d4003906721c6011c014806f115e239445692f1280a4a44a7c84d302fa04841a494e906c617cc206826296cf05f4a5a800720ce438c023802900de22b497881e12502501494894f9069253a40d6812104c2097492e88ab13024c8c1a192151fce3f8c14a9469106a0c8c91f928900c65224a7d86eb807a50bc0b492c5267d12ce92e94b5000e419c8718047005201bc4558981068648548b883c928ae4a24375925d068648548b883c9000e419c0de826121c6471c11f947e84c34974003906721c60d0c90a84b3238e073ca60826122e20f2411593fb16cd0986259800720ce49748e381cf29820e5ca76822902fa0484a5a90e3008e00a403788af11ca018c0d385cf250249cc2068260a9db05f409094b51742018c26b81a6a983001c83384b3296a438c023802900de22ac4c0817d0686485407083c707fa128424f84a3290a048437e87032512018c0d1878709ae1b1c39544b3a4ba52d4003906721c6011c014806f115626041a19215096645c41fe83c928ae4a24375d1c7045607e427e94ec896706b492e94b5000e419c8718047005201bc45788e5115a4bc40be812103c2471c9409405252253e4a74834924e60d8c25982628d7f1b4c3f3436382fa082ca81816884bb4974a5a800720ce438c023802900de22bc472817d095a471c0e794c10906125c24d836304160974131822b22e253cc1cbc17d0242018c0d04363800e419c25694b521c6011c014806f116224bc45692f102fa0d0c90a86bf06c64a44375940509a64a040f091710f9e4ac21b1c4ad296a001c83390e3008e00a403788af122a05f41a1921529d20e5c8fa80410df60a3c178837706c50e5ea7494b5000e419c8718047005201bc45692f129f2134c268865d02fa0d2435f81cf115e23949918fe11fca4dc413d8463072e53c412e82630d0608ac8b8812103c205a4940803d0b26427428e82f5127153c617894e9000e419c01494b521c6011c03788ad25e253e4268851902fa0d24a8180a902d2512c84e54e9a9f252d4003906721c6011c014806f115a4c8ca78817ca983001c833925d238e073c25694b521c6011c014806f115e2394456932325e205f4a8094c129d2048434f826304161afc0f09281280a4a44a7c83492a0605a4a78c39529e1540e0039067005252d4871804700de22b497884d1264605f4020803d23ea42740549370aa03001c1be948fa91e0462a7dd48f022953ce0f09273250153a6003906724ba471c0e794b502fa530409094e9151e136426b920ea9d305f4a60800720ce4974a5a90e3008e00a403788ad25e2078494094f909a653cca7452738d4a523c93954f9a96a001c83390e3008e00a403788ab13020d0c90a86bb0dde1b84a0c91f525120b1491f489d8872227444c54f3800e419c01494b521c6011c03788ad25e25014948932302fa17cc2048af929e309ec1dc91f4a9d317cc2f28b07032a2ceaa60d1c724ba0d0c90a90e322e20ff411f83c904562aea35fd4b5000e419c8718047005201bc456932325e205f435f804123ea1bbc26994c104f51afea5a800720ce438c023802900de22c449788ad26464bc40be8343242a1afc1ca92b122e204849ad89910b2247d426983b90dd64a42958c1bd0792106235fd4b5000e419c8718047005201bc4558981115a4bc40be8343242a0594958859122e21afc26954b581c2001c83384e92969530e0bc8898a9671b8c0138703008e22b44559323130225c413d897f27ce52141c18463065e0cc4a27c8c711fe0c0289ac39503da05924dfc02509da50020bed135000e419ca27925d03920d0c90a802521c6011c03588ab130205f4a0c923f137e52cc16d49bf800e419c0128047039201ac4569323058a530a0bed0e3000e419c0238343242a44d4012944f24ba0724a47927300d605f48b888ad25e21aec38192892906) (q (ReplayFast.packedGroup 6 0x2162abec0c125cd54c61b884c0927b54c4abe8c991912286c42b94f08c630eac48c8921118e24f4318859caaff1cfcabd557d911a326a94dc375253555ee171835d060155e63a58663109955de24092f2aaeb14aca6055738a2214c2ab8c481044555be1d5891d120555a62c085e50b79558e34586b4aab31bdc03a4abf8d6a1adc34585a90c31259655f89652a63223c64d4abf92ca2afca78551b9102326a55fc965191212742388abf2a2b0dec26054f9884212eaa78cc9f29db21d464d530786ee130a8bac4290985297e26184712a612596a78917529f225945d48a5f1b965454ab14a5fa9da4c1c6e380cb08fa297c33788d7252e04bc0a78d612a36373caac8dc90c16064c03e81f8aab337142c087d108ce19742f2859d12c226d442687451b99546ea8d847d1b9a19bc94b812f019637149838dc70cba178430595591b9225742c095690b3953b6a769545961e55146e7866d2ade1a3c2ba86b4aadf55b46e6555994be259caac8d952ad655b643a8dd0aad719b423f868f09464bcc43388690ea25502a93c0bb2a4d559e172836f01ea1e142538352aaa309fc1dd554f8e221caaa93c0b1003d259612595432a4e54fcaaa48a7914e2592a93c2530496549aa7cd17529f2092c129954f29f245d4aa88bef2a7e53caaa8d4f904965544a7c824b155211f4337929703da559ca8d8b26aacf2aa433788730d661a3c59455658cda2152aabc66f2a1153e68ba94f1175253e4ab3956529da5454aab93072a02373aab3c47708fe35843e58dceaacb45d4a7c94f117525594ab38b0eaad34c1c94b8dc7029e1f3c6b05565aaca1f0c3088dc70f9221546e75567a2ea53e49ed95658cd219b46e387c91b9d53e68ba94f1175253e42158d60aaaf11dca76814f2aad235e33788d6aab3178430586111b92371c343817b0fe64ae2a86c68f0d6553e6a86917529e22ea4a7c8dc7260e53b4334861127b62c3aa7cd17514be53c45d495451b9e11fca8a866d29f2235c3308c22aa2b11fca76867b213a2c3aa7cd17529e22ea4a7c83832a8a373c23f955914be100c33688d71846119458783ab01120de449088a504320294a8a48d791ae4a5c01e80b50286007aaacc12f027e308c23e9557843e02fc587550da2ea53c45d495592aae54346e58b0f213a19ecab1c8831b9d558634586b2aa1b45d4a788ba92aae5564a86555f891a1a1c0bd87f3047a55761ed955b9252237aaacc47d2aaf53b403e8b0f06f203bc2ba8118aa6b1a3c90a550d8cde543494b54f9a2ea53c4a9a94f9175154d6a9a9555911e2c92aa9c885164d5546aa1953f88fa54faaa7d52729d95506389816aaa6b45d4a9a847f2a8255366e7954591023732aa0c47d08fe092caa05535a2ea53c4a9a953f17de5514a7c554b8d1e1ac2aa4c5890259551e46c8964aa8b092ca9f9543911e30e2aa0c885187554fe337909caa6b54d45d48253177953b6a768c2304a630daa9ad535084a36a2a93d52725ba2214707553584a653e62128d94a2eb45d4a7c837b2a3f10b42615175a2ea53e423895352a3e19b442a890d2a36182c5949539a6a2127434788670e264c82a8fc4712a72519ca8f953d91022c9aa9dc881187554e68ba95379c2e220470a5535aa662ca424e953508e21304a9b8e0d1102383aa9bd51f110e2c9aa9ac49d08e254c42605533964609345545531a5ba19ec18892f2aa5f09fc1de517590ea45d2a96c47106da4b928bad17510ee3832a95c0bf25b954a626e86d8aa4f30dc05f8b22a2eb53e443a9174aa3f0dec5925175aa3e45d4a92c86d164d45d6238890d06f6130c21491752a4715d435b517590b6182c30881e7100e1f944369174aa431fc46d351759b5a35d47048e030fe205ec3e79174aa3f19b4592951d8aea4f4aa8dc66d2a11546634595178c161acaa8ac5750235544e3059360aa23055c1df550f8cd218449ed4fe78d923f9aa86c1ed2a131a34359550590da384aa80c7c90f9635baa7cd4f129f20dec54754f9a9e211c45df946710ea2f0aa78c1ad049e092412894f12a025414a7c5507892e1302a82d5072a1221d4a828c38aa171fc41ed5509986e383484e867b10de383aa7ccbef29f219bc6e5550786f6541ca338e10aa0f0deca338c3d2a0b02fc7f05501849e2c3c1bb81ad29e2093c58795011649540e73f81b71e3d5406a3394fb90ea2ca2a7cd4f117de427458794f3957e093c54754f188e211f45f7cbef29e209541258b6aa9e32ea41248c88a9df1a440c654ed849a092c6e549c590761fd41c189c4a9d311d49fe525d894a4972a60c7b70fcd52d609b8214a5b34b641d5548f878652262268318a8ff12eca34c4470631515e0ae9296938b271442f53fd86ea4b9624c84c08b3f167c32852a98cde51f2948c17707b54a261c188c6a1c71a2c871528188c619740549273827e086292ec0f1262148fe30892158cd21aca8fac42d238f0df42615171893a19bc2398225021e1302871c6030d65427605f8224a0cf23444654fe78da61d727f2c29d06993f8633792e496cf092461c49918cde0892486c497084612fa479c1dd2781230628093fc913b011c03546eb8392238c4748072896700f40b48203043a1942070c05b2551001e0708555000d0f4e9c28916879f1aec14c439da98e11621cbc6e3004e22b44559323130225c413d93e708c6) (ReplayFast.packedGroup 6 0x1b643798ea5077a0e8466647058e0a3a9c1f985471d323a140ea889cac1b1bfc2778724abe31104229831d2bf62664a3595f52be23a34374878d0e5a00849b888eb132e24543a696012bfa57fc74255fd84120814afe55f18c7a193cafd85390882114c18e899928d657d4af8960b84f223ac4cb8978abff0cb41b255f1841208142938cbf065a020c07f8eb0a8d757d47a986e91d4609e447588ef1172253475180210c9e080c31e82050a72149c65f8c0118c2134426a946b1cf600e40428ef302722de2a35c64f0c8a18f432584e9015a3ee406d85471d8d2666afd844108a60c7432782030c7a010429c89991d463bcc29382fb1802083479d49998c7a193c29c95fb0882114c18e804100760084142899928d54dfe195870700960d949bf829893330bec10185270dce25e465f8c0119922664195894d09a2135409f8ed91cb20acc2778eeaa8d71e34396803b00423954373946b1d1e0acc74d84ef0dfe57c44d38e9713164bc4a54546b86561c1c025946b053157eeb0395fb0882114c18e820708920824aff960f2c1657e41a7560babea081c10495f72c1a582c7ed832b2bf23da2b06d5f7040e0824751832b2bf23a3aafad60d2bea3a7ab07c64f0c7a14e2b06c2f705f63d42b04d609065a0ca47b656098c9e191431e864b1d660cac76355ff8882114c18e864f0c7a3e1caff8e90abf71104229831d0c9e18f4afd8f871d22581caffc5391e8e0bf4b0555fb840e0824b0284490882114c18e95fb2c120d34aff864f0c7a583417d85392c1558367478e851d1a0ca417c95f6ac17149c5155609abfe1104229831d0c9e18f42a485370a92582c17d9608ac171524b038e8d05f25826b008a2aac0f081c104960584d2007ab01d38b00dd28ae10382091456007ab00c5210a4e3a5aaffc2070412007c2208453063a09a47a88e9f05ee193c31e85391456148c2a28fb4abfb042407f55fb840e0824afcc26b003d57de1038209144a007aafac2f91d1957ce10482070dfe09ac00f95f1804200ec0208e551d0e13bc392898f27ea57c40e482af1d2557c644e85471d0908de0ba823692c719cc23d8962abdf02a410b55ed8dee16aaaf5c8470e6f1cdc32855e984da09ac1a640a18cea028404c865108860892af3c65b2969579696e803d2b85578e12c825b150106760cc819d003d57862c286050b59576e1dc95d085d70bac1a955d98faa1f6c36c419f89421a5c0cf8242ab0b1b3c36287e6831f1a5c0c78240a9e71a5c0c7824297df031c1134a07954e093455e4965abc22594ac294f3140e2fbcaed95912bb15786503958512ca576caec8bef0cde547458755df8b8a1942aeec5810bce1672aedc25104a62ea2aeccdcb049e2ef24b2ca072b0a2594aa282532bb1570e33d95c2abb3223c70655d78d32219aaa9c45f06b6554aaeac67b09022152abbc67b2aed574637d828e829f19ec0a755cb884a0a8416a55758f861672aa2cdcb111a37321aac78506a30d542238350a70305449c04965940e56144b2824b2a89554e171830092cb281c4b295d12aa65644aba53db8c164f6aabad5751ba2572c33793d30cde57543559508abab4b7433795c3029a14ac420866f04061944ae181430902088c35988550c161edc2c75575ab9219bc101868f2a9a120496e95c32b8a088c9798855029a1bdcaba55558cde1ad2aa9c8792aaa575459495c52aa5575650395912ba156ae3ff95aa9aaf104c2068d56aaab15d4aaa55d38dea0a3aae8cc39111e308aae7c7ef2ad157362538868ab9721b46e755c98cde4aca0a7c14f2b85571e06092dcab8b19b44cf55c389024a5aadfc4812b7e4b72ae0c8751b9956fe296889aab7b21e470b55bb910a384aa99c0c1044153ee3e587cf1c05281e50394fb2a6556e624e95b0ab67108c261553d84e20bfaa9cc7d1075554ce8fa8b24a9f7281cac295b329f654cc5918473085a569c43d8b28a5b7126496d54fbab66281ca7d953d08ea19b442a950d2b6e182ca9c54fbab6653eaadbc475121956d62b686b0ab6747d450355b188de10a425f55af86ba0b8c3a480a9060156b68b6822b21b556ae0ca83faaa6b1844a9a55a98f862152ad3c49d097d5696440888d1c1d568e28b80a2a537126494d558f88d24a043e888d9137655e25b3c85525e62afe37b86bf8d7e1d82503ca0712ca56145b38abf04a2563a2e5c6cf0b95568633793daab1f21d423982032b1e19bc7f09297007a56445948843093a1a3c4cf86b310ce14ac32881b30b8a567e092959d8f76163aacdc8811c2d45c63379171133d563e591957d1102383c239867b10aa4bccaac958e957f2afc4468bbcab2f0bcc1d3558b87ca01849854abf88e6080c3378fe1252e22045e0884110aa4bcc37b8abf0a5a1d8439995090b521dd430c4a0796ce21d4503553b8cda5472503d5852b162d9cacb8249140e30f442b953aab3311bc25f559793de2f0c42b88811781565623793fc96cf5614aca8b67177d5656ac29595164a11cc33792972b2e21542ba8abeab2f19bc2ba9505133e3852acace0d04a22efaac9c8c711fe0bfaac8c66f2a39563e708958d8d324d3aac5d58b16ae09345de558b8492094461b5589917e249c1eb490f91c2243aac2d5851935561eabc89b90431438e33490e2a74711cc9d15585927a220464e558388e612faac0c6fb0df2))) (q (ReplayFast.packedGroup 6 0x330600286f1008614243954af59e8e3b74220844f01060b4c7bb83bb073e2bd2405c04b290648041f98f030b6e3e4c0d8811d2be20f54405818098031c1c9684931840a225e4b28f2a8a7323a40354005800a3a447c395fb0c9e18f437385270a72225c17e8f47007601047328edd12623dfc27681cb137e2de64a788b500e524c601d8e65004224c4268894f116a010476e803b1cca081c1028073035a06c478189958b9e068a498c4530892113c27784e91f063dec2a283f32906151c16482b3262a3e2c7c984011d6a3ddc7ac83330796349244bc63d0c9e14e40028e911f0e149cafd844108a60c7444b803b0082399476e89311eee07245bc8995050a33224cacedd0406300431e864b132a04fc6748cf309de16b430392011f0524c64988edd0766332416489951f0613bc67449319dba18f43258f8d0b6624c244bc63d0c9e14e40028e911f0e149cafd80210882114c18e8f47112e39940218ceb1982057c1da8cf310b233dc7c64ceb9cca3d1c29386e708a61124227827911de0b7c16a894d0e22134427484ed1ef63dfc95f83f3262a0fec9874cc18a4e1b9c66081ad03da077c7bf8f0309da0124a2684d09983149c373820302ca164426a894f114209e244bc203180200e476e820d1e5502ae2918ad480d3081445b4005800a1104229831d2bf601a473b803b2bea18f432785391d3e02ac2a28fb50a46225a055c0052bf601a473b803b1ea257d474f8fdb29fe33ac475891501563f2c27387931f6a57fc382c5471d8502ae00295fb00d239dc01d8f510882114c18e8e9f29fe23ac45c80212bea00e47778fdb19d6112431e864b11821c147da8547262a3b0c055832d0a0e16b42638cc08157173c78a80ab1e711c1631e864f0a72148c3824ceb840a060c7e58501116f259479c4069800a1104229831d2bf63a7c01080691ea201046758fcb09de52942aa8fdb0f261bfc2d088b6a94b00142208453063a57ec0108e9f00d23d440208ceb1f9613bc76186bd115a4fd4978898f271e3ed44d093dd8a8a3f6a675ceef19d613a42768fb51f861c3c2a28547257e3f6c7618f15012a0cb402393dd2be133ae0348f511dde529445688ab25e22604af98ceb07e6001c15982c91ed24e647d14ceb9dde080c31e864b1f8616b4a5185990a463ed427c8ceb015230d2af9c04b05663da2a52d4a525df57c47e194831e2901a6af994ff11de25349fa88e728de01a435e94e125dd01a627480691f6a15142a38fdb1d86580604a832d01c557cea7f88ef27ea01cc44e84e925dd57c602481b100d552960e58073113a13cc977cec3116f151c7da4507812a02b2002d2ef0882114c18e95fb000a22dc28382fb0c9e18f42938539040a31841018c010882112472f824b0982338245bc5070c7a193c45b47058406300401c803b0882113c04282d316f20eec09b8cc88a0f008432784410c7a113c72a803b007214e4afa8e8d294a3a6c38285072c0202141698b791d260eec20a8cc88a0f1c2c28394768e0b3a1c74684410c7a113c3258ea5078616cc38254a592e223bc4a694a90a8a3a5a977c00525de57ec01085451d2e1e94b0086e709d251aea5284d0a6ff149c27784d0a5df0014977864f0c7a14dc17d80670882114c18e937f0aaa045a9bfd60115a94bbe2a2800499ef1f2467b49958406300431e864b027e04dc6798b790c2616b24bcc4d1270601ba498c59b19e51c162cd83a5199500162298705064657ec220831d000a0084498878d132a395401d95f51d1a1b9c1b2937112274c8c48949318c9e18f47518e7b116f0bec29c8527112f020c56a400588a611243828353064657ec01080052bea25e4374937111d624541b2878d0f4a2662002c45308921c141a783532bf6110418e864f0c7a14e402083230042001445b878d1262225c4cb4cd587ca4f92498c78d00de22b445792f1122a0d9417d86e709a25804af982b31d3522de75182fb0a4e0a1414e82af199233542048fa6800b00149bf946b00e622b445792f1116e245497789311d454bbe024878d25de0d9417d8e870dce26fc38e84d11d324afcb00546b8092081c10281ad28d64bbc0d1804925de0abcaf885cf0392075477352ef8f1a1cb49778e88abe31e343968e9325df0bec29392eea8d73bcc0e482af1f4d4dfe4cb899509d226662a38fb8932f13a42a38e96932b1e3444bc2fb112d25e6afa8e8d1ea61e3444bc365122626544bc474d840e08140d681c903623d2c77e83e503411c16afd844108a60c744cc95f528d61e34af888971cc21c149bf8f448e0b2664af888970e0a39842208453063a57eca35878d2bea1c74987874d057a3d2c4cb88af122a0da42578f24932f0084b05806f00e601240ea8996ac1757d4010864f0c7a138cb05889d00d63ac40248efd0a8e45e40ca8537053614945bc560b83aa06f44cbcf4d29063bf23a6c0211cc20b7c7a783e51dfa01243a684ef00dd1d3636e878d0e5a22b44578995122a1d34aff85251d62151c14d4993a8e601ba44bc7050882114c18e95fb1332582ca354705abe21104229831d2bf62664a3595f50c7a1914327864b132600847468e550dd24dc447389810e0a3a3c3d7c04b068d1c16396878d1d1a1ba4010937111d6265c3a69323131623bc9fa88e704ca0044220844f2c1a3a6c38882bd1d26580438288970f5e) (q (ReplayFast.packedGroup 6 0xec6103820300820ec40f681608ad7114c2208e87000a34642b593178de2520278ccf19226a2b441ae8b18a26b0d6c1af8ada9e332b34575836115c1346627c80050de21d84366872a815b4d9405643a387463462753d2ab05313a962aa8ebe9d1b0104aed4e87862e08241038d2584d24c5a677c8331ccd2b8e10293b483032b8c2a28cc503012b8e0c08ae3198b13bc2738e6a9983046c07f4ae3830213bc57186bf1caa39ec730879305ee539447589152bfe151c72b4ae383021afc229844909de395473d87930a8e395c1a9832d0412081c134801f04062bac6058281198a02a42b78d408b7702a4566418199de44d435f882f0b762b8c6608209040e09a400f804108a611242a393151a4a22ac9fa8981118a263c72784f713423b14023897f1eda1c748bc92bf0b6e04767628ef31e3225fc08e81b11eda06041e3930e9c9f26847e24dfb808e012475e92bf1d55349601180730d7a01bc0d68ebd009226ac7554cef8a8a16ea660ce991a4a00a437086bf0f263302571c5bb0d7e2b8c3c98cef1a4b15147514cef8d7e2b8c3c985bb226a20bc35f820519de151427b89651e752b8e2dd86bf226a20bc6928ae319df52947a64ae38882114c18b82030a8a13dc5718c3919de02a42b78dfa9a4b3a6474686e3004e33062a28ea30dfe1c94a398ea48b771afc89a882f000a07f46608e4f1d323a5c3d58e871d1a1b8c0138ea5115a22bc9fa92f112a2263c39286ff0e023a8c69285cd0aaa159c2b2811709a6195428d85bb16793306327863d0412081c7538533000a1be4134801f28661cc466054338c9e18f475385330d7e44d4417871f28661eaca26850b0a4637eaa26c6bf105e44d475394330f565132a19cfaf1f721e4ca264ea78d7e44d44178ea728665292753c6bf05361eac7538f530dfe1682753c29b105e3d3489a8ea7295b22b4978938ea94b0d8c0c180471f8a155475e549b8da61d92a26c0232936262c4c792f127ea51349c780732be206b44d58f0aa9372684a568fb8a89b081c1048269003e01049c78ee49d4f008c03986bd00de06b402489ab1d4d50cea728363030623bc023804927ea01cc0d689ab1e323a9e2aa8eaa9d4b01cc03781ad00923a9a743c207041209a437c801f004201047438ea500e657c40d68ea793563a22752c8ad27ea4bc44c7942513424f647528ea30e021c0c3988ea71d1e1ed49c84ae38a8e13dc35f845308821124227835315c6582438e930f22f24afc2e683fb055e108418b8b0f06b62b4a89ad1351cf61afc3c9882f1cde3954327863d286639ac299852302362cb2a19c20509ee4ed64b28e5ea6bf15cc4b251359caa1afc9da85451cd522ce2e688b29a4b3a9c7ab83630306011c7f685551d9930ce10382030082058a1dcc3b902d130063989390976f135c4b24897840e080c31e864b02c6526c0b046bf912e1afc4178f82912f1afc7c18c011efe3a4444b8bb709de39925dbc0391dba139c795820d26023ad40428203040a26ac78181af04562d3a4d5c207040a265244bc6bf1f06300437080211efe3a4432782030c7a26ac01d8039112e3d1c76e8f7b0a664e3c291894f114209ec9af8f7703de2edc09b808718652ede0438bb693571afc7c18c010dc226ac0108f7f1cca349403788311eee22b499192f10042205c7c9941f226a010476e94251f1a1ed41d987e6a26b00841018f47008644d413d541fa5e20084a0f4d25840e081402580491eb23c0c2e781ab07ea0f947c9881f1eed26ae600802100223dfc35f8f83000a082410286db0df21bdc7a38f8d1a4a399402184ef286616440aa84d3129e22d445087771eee01bc0258049135550ce7c18e6509de39947a38203040a0b7c16c81ed2b160594781839504f623bc9fa8073036e3caa692cf8d1e8e110431e844f0c9600e476e85b30786166c1d2808315ed30067bf82070412007c6928af51d2209ac7ac92bf0a8a151c7818f8b1d6a01446004897840a141444b53c3840e08249e14d25800a114c10384410412007c13486cb0daa33ce18b8d248d7f081c10486bf19e6007a968c1d500e13496327863d0a661d82679c2690882114c18b86d50d7e2bd400286f1287a1d8427c937299d722ac0374af5840e0824a19480b8d9a1d9235fc021000a1bc4229844110163dfc35f873115ea399401d8039062e3d1c76e87610dde166428c84d5129e228416988e31eed2bd635f80050de21cc4405854500ce3dfc7488f7b26e633cc67546bf90163dfc7488af51cca13b435f8f7b0a4633cc76e81cb16f2528a679c4ed004208140208f4729c2253c45a807300de06b40ea81bf00963ddc4d5cf032b163d6235fc80b1efe2bd473284ed004200143788453088226ac02083171e8e1bbc67988ad25e24c8ca1684d109a609ec7c685190b220e5435f4cf39efe01cc0e88f2a9357202c7bf8af51cca13b47c580211dba010c0e58073115a4bc44df86bb05663d644d583330a8e3ad257ac80b1efe18f432580391dba16b42cc8af5057e3e2c22984491eb20d3cafe8eb50666020c5734af5807200ec57a8e9090171c3c4054af59ef64dcc2918af4901700840028e91101600e40208e651e8e33cc67bcce91ef533ce27494e1129e520c45a8f03009201ba675c04319830a043b0480b9dba0084660803b1cca13f440582b31eb133a637885030e55) (ReplayFast.packedGroup 6 0x1d4c1348af527861b62055c043040e08246928183008602ac35f8441040611241028ea30a0e22e417b856f159a00e40428ed7041a2a74540824f03012b3635f82f71a32010c56680aa9a33151c0554acd840a259422984491d6234647a684eb1e9e0afc98a94331599346610182050b6a4dbc76b8efd041a08ac54e48b9840e082468c82070406082410289cd156e2a7c00f8249010a2a12283c6bf0156060c7518519005e3c9417b94ff11d622e42838fae947700d43778a3b29fd3ebe2a38eae9d473a2c7d78ea3015615bc0c14faf8156114c22493690a8a02aa751c04301561afc22084492bfa3a1456683291d1e0aec679c4bb1e312b361038203041208145508ab9139e092400f8085150d060e002804301561afc2298441040608140c1803b0072020c042831719e601d4566943f2bfa3ebc7518e85065a2a1c550824915713ebe1018205289a0bdc55b8faf150951361018f531d623b5c196820d154150fe05580050882114c021818300760c5c679807508924da2566c0ab000a11042298043030600ec18b8cf300ea1afc2248e8b1e762b349b4c54706a52b3601d8f2505ee57f4757832d15993ef65038b169f5f092454f4cf3800a1bdc22084530086060c01d83170c7a21543b14183840e08240c18acf8d96007a0c1c2070412060c00f4a2b809e521a0c1c00508a6110413486d519e506062608aa68157010c0c0826b01561afc22982070882082415d82b1062e060c00f829b1f2e1104227803901063b941dd839f159d02ae327863d0086060413585330d7e114c10384410406082451582bf05620c5c0554a3ba5c61342515c043030209ac10282bf1d36139c5158087289928ae1038209003d02ae00f8083010e2aa4a5280aa83073a5c17b829a8303010c35f84530882112410482051f5e0c5c0c0818314560d3c07f8207040608241028a3b0106007c50a8a01011227a41248cc1a6d23a2a51dcacd2bed28ae2aa8180830706047d78cc10d7e060c7de81810d7e010c6608faf0882114c18b820504120c8c07f8a3b0c9e18f4a1f832b14563d12a1fc64f0c7a3d4c515c2f70a66148c0418a2a8307155451d81831e8a0cac7a94183a87e3d947b684e7030550fe1958fcf09ce1eac38185a094773a3c1958ea2830311042298faf062e330435f8005287e28ecb04818128665204a7288ef129a4e3aa40cebf06523d92a19cf4506523ac251dd43f0892114c1a684411f5e0c5c1019433144a28040549373147550ce66086bf287e1124229834d08823ebc18b8043000a193c103863d041214cca19801f29022b34a52c2f709ce3d3a566c08315995206327864528e550cea1f845308823ebc18b80430c9e081c101863d041214cca19801ea8e751642ab543f88a611047d7831719821afc002864f0c8a18f47478e850aae14cca1f945927d23a6aa1fc64f0c7a14cca2c84e71d3550ce0438ad381062aa658f8aa901522b4a9b4c2f71e493ef6002844108a63ebc18b81809f5f010c752c20704123492660c043040e08246608d2584d200ec00f4cc1998234947984cc199823a6622984490412081407f8e558aaa0d3a692ce9700861afc22982070882082418b829b05ee34660418089003e080c1028a1313fe09244f34cf3862e1d82660cf5d1d2e010c35f8453040e11042248209069a3aec19489cf003e00ec18b829b05ee2b32351c6f126d115ae013806f115a4bc4a7a4181a6e65162021c6bf0302010c3518fb119823f3c3cc8e730ad60824103826b003e008474d8fb1132e3d3c0208eeb0a4613a41578f9f039250ca660c6bf008606043518e731f623a6c10482070ad609ac00f80210e3a0014327863d0a66265c7a787310df209ac220863d055e0a043b28f9f02d6206c7eb499789d23462351c56b0086001422984410de21a8c39882b319e51a8e2b582bd0ad61a8c02186450c9e155c4cb863d0a661afc220844910d212f46928e6b1cf6399c2728523096239bc6ed83f319813496224864510d2193c2ab871d1d4a33bc1f98d25261e03d42748f971f7a12c442e8b1c99df13b42748fae932f265c72a46a38d7e010c677943f09fa193c31e85330882191422484bd0d5e3a64a398f971f4e3e6c29187990d46388aa39d47300e607540e78f32a8e7080c457891529023ee43cb9472a9031eb44578915040651ce2588c2d1bae02a41b44e998c7a19143578e971d463a4c74c879909621a8c6f74cefa87e13f46778e6ea87f15aca1f8004a89b2594745543f8de2553aa19d4d700e54ed677381d51dc13496224844f07e6520c1fd4cc190ba3a022b5c56b0086193c2298645089218f410482050a6634941a78cc10aad4d96025943f068d3a962748fb89a4b00143788453040e110410487310ec2349418b4e8780e657c40e58eff29063d8268cd4ff25c653822b5c04303021afc74d8e731f623d942b58fcf0096008c29184e900de22b445592f11302134435d89771d4915ae0258023068e23ec9fa84e900dd010e0c086bf0a8a15ac74d8fcf1ce6010c7438f6500960d1c47b88bd1a313a1e7e78207041209ac00f80411e9e53fc473946f1a3334642a38ebe9a33011cb0040438d7e06042b58e730a8a151c74d8ebf012a3f3c19680471dd6008c10382091a323d94135801f00860abc0718f9f117a0724457889c9a3302540238707290d))))) (q (q (q (ReplayFast.packedGroup 6 0x13e47e584f71f86138c12e8595808e1c121abc00509c6025c7da83570076010473b8eef09ee13e47e18fcb03962de44a243b989c601ba1abc005012e3ed41ab84f91f950d5e00280971f6a0ee473b85051f860b1c1ab43b98dc209a400284e3012e3ed41038203041200a427b801f1f860114031825d1e2a3bbc0df8071115a4bc4269942d0b220ee47ee4357906a3e8a133c0230d7a0254034c0df1155001610288b7000a002c224844f00d239dc277802909da3f2c7e1870f026a018c1ab8f510dde099c16794771f460fdc7ee88150e563f8c36488f084cf001400581351ed23d440318f1500be3b0c022845308823e1c18c832904ce3a7c04a891701be239a133c0050016025c1338fb486c71c244d94357800a018c78a800b026a3da402f8ec3008a0b147c385a102f30ca40de83c9113a4e2c14a406980b200162208203089e05e47e583631d3e00142ca835700d213bc73b803900760b347778f511e723e8c1dd820d073e2a8a1abc0971f6a151c2ca80971f6a081c1048545003e3b0c1358f6908a611247ed83570666273a2cac363000a05e47e580971f6a0814088859486c705e47e580971f6a08141b1810d0b290d8e0bc8fcb040a0d8c01b85959cee13bc45b436382f23f2c04b8fb50a8a3f6c37f86e1040e080c10480cd026a007c2a382f11ed209a47618f51009e0ccc01a88b884bf4aac9b8422d88a611041018209019e034c01f831882f3025c7da8179045a39da0bcc0971f6a05e401483631dde0cf47a886ef04be3da415e8fa30392238c47793f5113a1c1212fc17904be0d8c777833d1ea23e1c04b8fb500961654350894713020d1c9ee46a18dde00a44df92ee8b2b012c3778029115a22ac991898104f60d1c1d28fdb28a63f7228fc269007e007a1b1c25f012e3ed422982070882082401e82672c0a0c62133c203041203342b780d484bf025c7da8029021e0ae416282cf1ed23d447d1804b0dde097c47388ef130225349cc8fe306c60ddc1338eef007a4e7c2b685071e710d8e37782030412033401e8eef04cf26fc1f98fc284bf1bbc101820926e2238c1788eef007a03320bcc0971f6a3a7c00285470a8a3b0c7ed8095045a39dc02382b902f23da2116c4530882080c10482cb05a2010c18c810d006e033209ac207041209ac032801e812f0d8c7a886ef006a156431e864f0a622254761826504ce3a7c72981fd040608245348acd1cee13a4023806f132e22b445782f125e24c8c47280d529ea134c13d803d0a3e146c2318eef0b2a0e6409d813f026a226404b81191e720d64a278301045a23fc12f86a112652b3622984410406082401b810b06320352534c5590c7a193c29888951d860d8c7a882671d3e158c9cf82f1006e39dc2748047132f1bbc01a938526e122e67539370912b099c74f8559112a3e1c08185630412081402f836b01fd22561b182671d3e156432784530882080c31e820906b20c6444a853101a922561b18f5104ce3a7c2ac845308820d6418c8563020239dc79c8205007a3bbc27486ef0386259403988ad27ea4bc44c789bf1f8613f47e5855513423f6a2b1c64f040618f429880d286c7099c74f8207041209a401f801f008a0d8c2b18f6904ce3a7c01f85590c9e080c31e820900b2017c0318e771d863c54298802901aa0c2c7c3832927d201bc7e588ab13020a541e485a185923e8a1b1c5a100b20d8a2b1c06506c50e5e0de807286c7099c74f833d807e581a133c0a504ce3b0c1b18895067a3da402e82ad00090cf61b182671d86029419e8fcb00be0b14002433d867a39dc011804b295a01ba1b1c33d1cee008c1338e5303fa3d442b18fcb09ea1b8c45c8f69009650ec0378363072d22e619e8e770ac63f2c27a82671d86029402e80051e720ad47d181cf295a01ca2b1c5631ea1225619e85a189d239da2b1c33d1cee008c274899729c23e1c4a782b9116a3da429bc04b00dd0cf61338ec3014a014c45c8005067e0cf47ed8f69159a1c1c3c8831f89ce1682133c2671cee1564327863d014a14dc22982070882082402c80050a46158c44a8a69003e00ec18f456384ce39dc29184e30a0213fc7e58fc3271e252c4a885630d4a3ce2534c5590c9e18f4052853704ce39dc2918059000a081c1018209112a007c5348acd85a23f2a534c4e715a5225653482d109ce3f2a133c0a504ce22540328042912b099c01184e9055a1af4a738f5084cf13a435e938b012a011c7b482671e2a008c35e88ad11564bc406f83291f0e22549ef8fcb29c20b147a8489580460f247d182cf1f960b047a887a71571099e7b48023008e225435e88ad11564bc45668981290a0f1c1334acd8d764fba44ac4f509e63f2ca418fc284cf081c102806303562edc79c417986661c1c96740df84ce51bc4c0829501be05e444a4ab989ea1c0ca6a497586522b9245cc209040a014c4ba80048ea73314a754507840608142838203040a3ef235fcac504922aba283c507153a094c557450784b2092c562428192260d920c1c527197d06063c680ab865651b41a340878086021c02f8e56810f010c0318e5b1cca0194731832908920364229834d01b208140898e5f04562ae2021c0430156023c04680870d7e114c103844104060824102801f04d2272c4e489c7062e092466089cc815700142298441030602ac18b82830502) (q (ReplayFast.packedGroup 6 0x22bc978932312a253d49b8851905e2516477987990ace1a9476943b184c604740058043007e00f401082051db23d143778e87115a4bc4a008f6109fa259479343498e1e1bc4133c4f90e55098e08e84e303fb1c3ca1e8004823b0474277811d04ce00141d88067040608242748fb10a5a07f409a863283fb13b47df84e91f6200a427184530892002c01e85451dd63f3c2a38ebf06a6011c0fe806b26ca22ac7b288c50e3a45e48f192bf0b6e0f1ca208f1083fb06b40d889ab1e21047608e82631eca012c1338f830052001410182090692002c02f81fd1d7e01bc7a788ad11560c54978898101aa506428c941286930474133820704120d2428f8f4e8693099c131811d1eca3e0c025802900de22ac4c083471f9e151445692f100ce080c4cb94f505e21464a1880d284c704741338205026a00f401f8eeb1e9e1bbc37582631f3e01247888cd5035a079c0398fbf115a4bc44df4263823a099c09a803f1e9e1bbc01e8eeb005200140378997115a0bc4978932309a2134ca12827b0a3216447e98395157d07f63778029040608240378997115a0bc497894a701a9047601481fd04ce00141018209023a098c005804500be0d24296854501aa0bc418a806f132e3d1ca1984b286933dec2c98f5c84c704740fe82630a8a3d7402583490a8a15542c9cebb2c0625fa131c11d0dc207f4133806704c63d647bd804b07e200fc16c43f1800a14b410382030412007c06a826905e2265c7a3426387e25824131804700de12ce45593f51302263c9f384b284c73acc131804b12bd0fc603380d91d32098c08286ff0f263d740258752823b099c09a803f007a1b840fe86df023a3b7477289a10a8a3bca08ec13504ce00f401f86e10dbe07f403382030d4222b445592f126462604462859309a6251408e85550a8a0a6c4b882f107e10d262a28f7a823b019409a803f0dc21af401e806708a6080c224870506a6478c16f842507ca04747a38f7b1efe09ec27b813f16ad047638e834900ca26847278fb9023a13dc2db91788e0b036413189a126011a8609a803d007e1b8436f871d00de01cc02381cb03860d242aa826313423caa1a4c0471bf63aea131c64f0c8a18f432589991d8d07f613380290d42002c01e803f03fa098c3d583490aaa1b8436f89a127b23d4c77987010dd63fb47d383e727560c8c382894b129e245445a88a106ce01cc13d84ad035a4c7a382c9a1284a25147f488b31c9d1b7e00582051316263c978932327ea134c0378073009206b435e8ed119aa26ac9da46bd8d7a1d321a4c7ab007e00f42ac8067000a080c36f93670a32046406982f10e0a22b49fa9323131e25c44d093d91dae1c04a1283488e0b01bc03980471d52070c75746df840a253c97888b5131601bc03993d9008e01240d687011d563b341fa93e48d7b04ec13d43499ea63d5c7aa87310f6a1bdc9c842638d421b84133803f1e8e00a401e8edd000a3cac0e18073115a4bc4991941f284a09ec7c683950dee1f9c3da88171f2507f613386a1007a002c01481fd00de01cc0258049035a3b6477f89ab03963d820fec2670d4200fc01e8011005202949fa898f0d7a098c02581fc84c74fd44c788ad25e200147ac84b31db21eac3988715284a4f647b787010dee3dcc3da86d883fb1b8c456932304f625c423193f5131e22ac4c081fd04c62ae49f38e510f220b8ca5983488d7b3d1c7a286e10f561c0c39246a1805204d435085190d7a1b7c03788ad25e24d9a36fc20704120114025801f04d23d1235ec13500ce09c416c46a1826a099c033800504060824319c0d5062a0b622d0c2f101a916560b586450892219a2c9c51909e71b8426842678086019c032826705b10ec62778f8286af1c1c1a3829906663ad2133c04300be0194031804500ce0b74133854506ae3e2c7ac8eb51f063a4427794c886af0ec41ab8ec51d7e5234759435786ae22ac9fa8981131e12cc4bf941d1f9d12ce7b289a11ed90ec627784b300523a6c7888f652902025427683b0896713bc75f426780ce010c03282dd00be018c02284b304ce13cc75f84f51d7513ce0338cc51d363c447b294811f62008c04a84f30763037c7df88ab076257c4775426780be018c03280450b263a6c7888ebf1eca52041334593808a0194031805f00d2193c32285930aad01a675d8f0b1d2e3d741ab8023012a0ca40344593802e001439886f90e2a1b6402f806300ca01143d585931d663aac7428703004601bc45593f51302263c9fc87251d9a1b7c3da8ec88b27018c0328357115a22ac9788981217a4e3c747435780e61af41ab44b38086017c75a8f831d223dec27a94ad0d790e167ae83291d750d5e74581b71d1109761158f108467166476e42318a5a4e7a083c101020e010a117d36d1501029e1038209159d025e220863d0ec61d8437b8854800b001404b8fb5014e13ec73b411fa706502a053c3571ea200d400284e3012e3ed427b8fc30b2a029c03881d11e71029e2ca825d1dde0d5c7a880971f6a001427c8fcb09ee3f0c377803504ca138c72984570c9e081c0fe82030c8a192c10288ad25e24c8c26984d104f625c42c8865d0b260e5423184b31d3e0bd428e80a9014e22641c285471d86168454e8231023e18cc1178f38846308c411989388b43001404b85731f69165604b85951f69097604b8fb5000a) (ReplayFast.packedGroup 6 0x29c271838500fe07f4021407f80fe029e05380590085029e1c280a700b22bd20fec20904060334178939f0a3204c2053c005070a082410180cd273e1d641ab86bd0466025c322863d014e01649e18091026a0b5c215842d0d621f8c2838f3d1e6a20a479941318dde0d02053c385273e00141048203019a1d643954097812e0e1402c84ff026a029c57a8ea503fa1cac09841fd812e016427f8385026a0824103801f1d4a010c002823315ea13842e79101089e112420081fd0c9e191408085570d463cd475f825d04cd0f3e061875c84cf080c31e820513fa02244f282572a3a287a0fec043070a1c7c098810103fa081404484e712ca286c52b89ef02e63be20fec44908a60d341028f3104c63c2c75d822b142904c604881ef05ad025e03480050406021c732813109c613dc27e8e6b1ce61eac37081fd026a008401e803f1cb239841338e7d0dee025c1e7898b13421c9473d87010e624e443da8e80879f4bc49919367023a146417880d2812f0014034813109c613f473986e103fa04d40108087007a396401f8e6104ce39f437b806504d6399427b8e6b0f56081ca9380bd079e39ec37f89a127d6262c2c8932304f60e543f386d3012d0f3e09884f7286107f627e8e730dc2399427b8e6b0f56138c731870327d24f6472b89891302155402f8e630e06138c7328207040a39ec4af832b00a20a5c26b8e5b078e06aa098c069026207f4739417f87f6478a098c3f1079e01a404380051cca080c1048cc50a5a041472b8131026a035473182f1062a42f473088f5006a4c8c4b8413180d20fc404383cf198a041472b8e5f0dc2399422982030892002c010803d007e151472c8e611cf60d4c3c9832d181615ac13d8137026212d44d783671cc6244438e9179118a4afc2db817f1cb515ae10288e711d6260448a90bd06ce398c25782550496478c733842516c90fc61e78069010e00147328203262e39cc662852d0462034c010803f05e215142a38e6112e239ec72b88eb0f260cb4a6e43cf80d22b8a1c2c00b006e010a1abc20304120c540664341806a0d5a14ccf47006a0fc2133d425074a2b5a131c3851ef508ce0868230823b00d43779370822f3c2c0db8f3080d3098c002811d0de201a4387826680d301a41198341023a081c10481350dd6007c14c83cf026a0824103801f04d2045c014806f115626041a385550ad50f3e13480670406191431e8205009601247ae8f271dfe520c7b086b103a21a944fa8a0b143e0b54125842d14c50a661a081350532012c0238eb285330d0410482070dd6007c9e1806904d20d0409a8233005201bc45688ab25e2260408b82990a3253d42689433079d0a661a08135023a00141348117005201bc45589810e1e08cc378820304120354178872b132e135ca198299052a1c241e388091ead045e10182091e8a045c2d089968dd7047400286df8e1e1bc426c872a8ad7080c1048f53004e265c03782f1115a035497894f6822f15ac7a24069800a0474327864500864dcc02f8069272651ca034c3410466010c0349373008a04740338453089204d4031805f069a045c014806f115a0b2436f8e8f1d123a140bc8e928dbf113c22483f7040a1b7c77f8eb30a4602544eb8ac129862c1236fc7050dbe1bac75547059d6e1bae29189748dbf1124227840307920fdc2918b0480d3011409a806300be01a21a5c209040a0d2c02e80fe8d7b080c10480cf0eb603321f8c0050406082406780cd0a320bc418a8f470dde0d5e26892e326e108ce119835709da3dfa1abc233023a001438784e919ed08ce119805f068204d47ac804b023a00141f88f7f09fa1a8c7c5946506ad0fc611980631e0606fc1a081351eb2012c08e870f005201c445692f1280a3e3426c947684670d0409a8f59009604743878005040e080c1048043003e00a41348f470dde1af41f886df1efe1bac1198f03037e01c445692f1264653d49b885a18a321682119c26900ce0b547bf8f7b0c8a18f4325870503be16b41198f2b0d621a9453647059efe081c31e82050346225caf08edd0466072c4f846eb823a001438786bd12611b7e7ac8449089e0fcca4184fd1f26100478183d514ad1af637894208683047400283410d7a13a42768f7b1efe1c3c67446bd8016010c01e83411dba00fc7a38021023a1af415e8f77239e1a847bf804929063c0a35ec3410016010c01f8f470dde00f476e8021023a08147ac804b00de3cac456896525e213f44df8f7e81931c3c005804308a61124064855506991a862c981c927ee23ba2cac25904a62d3a259c24d16a90ec6322844910d10d060058043023a001438783410692510c025870f007e00f4010800519de0ec476b806f132e22b445582f125e22604a7a83470a32516477943b199de012c01f8021000a01bc45688ab25e226041a383b1137e13447a68fc50a32265c1789458876300fc00286bb0dde0a647a983230193004437884410c7a1cc43c385950eba03243af4341823a1c3c00286f104ce001408e800b008600fc13183b1288a008425982bd0d42072c03988ad25e220cc1a08f4a8d433d347cd86338dde1baa2c9c6ef11c5147e28f8a8902722a8a28fc13f02762a02259c11d0016010c13183b1000a00f4a228ee709660af477044b38016010c01f803d1dae1bbc7728021023a00140ea8073115a))) (q (ReplayFast.packedGroup 6 0xccc8cb4ed781f208fa768c05503413b36386886a9d9300dc0484ec7910232ca762c58f0ca13b0eaa395dc9d7f46d48db878923653af649288ce9d331a6c1218e99254d3aee3b488689d6f103c5d7435790ea392a145c28b06ad3ad600781a69d670ddc94e4eb185460fe2755c5e725713aa60b983da959b19d45664ea78d124d5a752c7ff10d53a8e0b682389d3f22ec1084e9b8d2622da74cc18501f13a5e223886a8e7b14543bd873c854b1a643bf82a510d61c3416d4e93850a0eea744c8851d113a463f591ea95a71f745694e8f911e3922745c88f18a93a264478e469d0f054c1dd4e8583ce090a68cc26f1a3126e64dc834a9d03211c17484588677062c19d40f981f24f1273ec27f05ad39ee97e8d3297df05645f74e77aaa639ce48288d49cdf1a740c64e678d3221a2732c7e1077d398e0a48159003d398620b840d1749396e33885309cb3166c9f54e5782ee075a729c44d087e114c0734e5197b205ec5b74e4f889a10fc1de4dfb828a007a6dbc243257a069a692cba51b6e05d464247c1871a1f0253aca750db133d63a38cf49a330e2c00f4ab98ffa2ae267bc149003d33be94b8cef0449039e96280e708b133be01e80d099ab089494b803d27653316aad81fc998309fc16c4cbf871a11625dbc6c90d8a20225b2d2a1096d2d3e00c81a68f771eec36c4b058d32218a57ac8811bdd2b8e0b683da95af027c1774ad38c2616c2567c69d095221aa566c15d044d2b063c086d895731fe436c47538cea1d4a551c77d0a252a26250845891cb11e44724a6982f61a1c11c46478c8e14c252bc769066d28fe23c92968ddb1a4c2ab403180621bb2459c8a1116505e602581788143080c0504a3d80964b4251cc4e727d11d9e0068766943f126ca8a43f18cfe0fc250dc4a32b5527be03e95ca93af095caf342378d0e08da4d9c465296926ae23b952e9333012c9be497f805a538241fc03328010f8609383e0907b013ca0c472f907e1cba3d9c83d0f6525d623488988dd71a3437549718d1a1a8a1a5c46d0695255e01a94f4929711d4ad3493989da50b2498c033284923ce02a88f2922311acabc48f188fa4272472c67528ad238e336950c91af126c98848c5a4be204440f881d24a50ebe1018956844711cc11142318df208c2091c3af024522e623a94cc916f01948bc48b38d3a035c1ee818d0e262022450c49b29e5226633295ee912f199445d95ee912b1a443acc6110d651d4e94b822501324c0a3a6c65f027211b410a470588f6055c3ee83be8e031a3c9f646eb8a2215b42ab46df8e32174c27046bd88fa235a351c66b2b69178e9a682388b43111c21d8379063115ae4b284a90745141e3438175047113c634d84b581e64a9a1f8c5e325710f7e24f8fe487bb1a74254886687474a9c4b24385889a10f413f831886af11dca4483bc8697199c10b434180ba4eaa14cc56d0d69091e123855684cf19e41124263893a2c3a12ec75b1135091e02f93b6846712a41234231807e0c54147421b8dee30020fec3df086a0f720e0c03d0436512ca174123824653f2083c04b27cd041601a86ef09a5032633885110281029e02a812103ba069a04bd0d91046434a043c6f7285501a61248251155d014e16083be80430014229820708920824034809700a6399473780211cae029c735810509ca021c731834d065203240838a390dbe007a083c06900a604140028021010e399472b8e630652029c06484d90892114c1a682070412007c08c89ce8193193c32280c90aad021e04b806900a639bc0538e6b020a021c2728106820b025c03480531cde029c7358e7309e239940108e57020a04d49f48e62820b39bc7358e7309e239943d580870c7a192c01e850b1cb216b42cc8e00814f00842298449260a008404b806900a6041405382b30a8a0af40438e571cca39ec1968e670e2239bc220863d089e192c09a84f9007a51dc72c85ad077639f42cc83a2814f04140348053012e39bc73280871ce6029c73d87930dfe04d401e8e5909d65172053c06900a639cc08280a7010e001429680971cde191422487310e2e1e1c98788291cfa1bdc03a831505be0f9c433410580d2014c00280971cde008472b8e63009e398c73285451cf604141a48e72820b1b84275895e814f01a40298005012e39bc05384eb0dbe39ca053c05300d2021c002800b0462397c102935e8043017c0538e990a8e029c1a5805300d239ec04b8e6f1cca021c1018e6b0f3204d4010803d007e396473084e50b321bbc0e084d305e2252c06989510a3251ea053c09700d2014c7378087000a191431e8205020a39ac72f86b109ca259428580a7020f04d415982bd007a398473391cf1cb1029e1028e6f0d4a081c1018209020e007c5058a1f0492092c05389f4820f39bc73280870c7a192c01e80c91cb216b473d85990f3238ca053c26914c601fe21682d480a701fc0538053020d029e002809700fe029c03c8385040e191431e8209008608cc3588135003e07f42248453069a13947bf8ebd1ec20ca451e8561147d07f62248453069a080c10282631e6228f450a824d1401029e03f8385040e082403c808d003e08144b28f2b1d5e112413595e914720ca4793407f870a081c104807f2bf201fc74c807f00860e140028357014e138c14c820908a6081c224834d03fa50cc4e7801e83fb) (q (ReplayFast.packedGroup 6 0x4b4aa7ac48f28ad12d634d849b096953ae467891929c9539ea6e84c2a9cb119409b89b30756194cad454e1a53e24944638235065e0f5aa6ec37d29af2d1c43a8b42a9ab0e0c9d74d2588e653e2656ccad1a49534e33d816aa8bb1234a2e54cd893a5222a64c49d2bad520637d87e29c6b520471a8d8aa9031f2ca4046a180521a82a63d243104e499a728c421084e0e4a07fc0ff0db10fbe1f78458995b32b4728439d80320e3c1ce4fbd8952080c4218481258a3ef2a53c0c5029a087a9f3c3e9085d0fbe1f794a6a7574f9c9d554c387ba11cc9dd84a90d3a090c1f492c701ae080c42194a708b20ddc04f47bb8f761942a5ac1391afd52ce34c8545269d0b5e16b82d5011e1caa7dcc20510864b147dc54ada3aa20bc8eb54a7824e1ef41c954a587064c7e246931ea91b10b425f40fb81f60d42939c4650cc249ca983c42d260d271617189c4a913109cacc530d80c24c32a43c49b29bd3f6e2478fda989304dc62454818f9235faa20c6f70d2651043f386d30f6e14443b0547b88ba0eaaa39c2f5074d51b6188837ea5b34b64a254325864a0f5a0c5c0f90316007a9bac71926e9519609d95dca8af515c753545d91be24a42da545791be24a4a29c7f10b69513624684951b7d4ebe1718463117d3aa623993ae8b6b0e0c2038ea88a0b14142da544b88ce2132a22c6c50df2015aa21c62926ad4b4e43a8d89196636ec5f092d3070612543f881732ab951060a080c91fdb14543b04e25880e0eaa006c00d0032059a685d5c32bca059a1cdc497084212fa17fc901117e0e6c17f4cf599ea389468587491c8d33d67f6874519e93fb67f68d088f731ee4560543f88fe1162a1dc1290ca150d63c79192a8671194a00934c81ff006c00b80fea85f128c34c941f0ef621aa78ac4a9108608149628f1525e51ae623886b8a85b101c1ed4f158ea23c52a15c92711a226caa12c587101138d63e78e34a6fb12749be528989164a22a10c47106ee519a72bc5f11cad4b8697089b2a83f1a6436c8ab90efe21aa9d0d41f274235a2a0fc41308123672a0ec39107f1474e31a91d2a74b123c7ed87f502ee4e92a0cc019001e033aa09c019019d502e22792faa7d7119472393eb17c1097623f825c9fb71a147ed4c4982763122571c92515c5500609f9304a7ef059409c90f0a7df11c41bb9506a7db00dc06752cb89364b2a9f5c137256d4df623884c0a6932f9409b84651c964df497092b686af4d241ab53e982ea075a9f3c413082a2eba9efc88f19650cfe06b833f258d4f761b8849929f14f263da8804a78b19cc42a4ea5893254c23e6c4a31d491f1e3e387cd0d854f0e09f93b78f9e0eaa9dac70f0db10ea63e183a8a75735a420b8b96a74310346ac4e73882612da44cd57b1ce622629cfc7b52b0a20126c6cd8910ea36329c9c475097d0d5e1ab8e46a7231234492929f07ae08d414880d9069933de67b88d2868b0cfc1bf409f868a027a9c2c42109852716245876d0d0a27129becdbf17ca0e0c3e5813707554db61c78458875309c41d453698dea0c6a19ac49106694d7e09f9538a69b1194330813f042929a62468a68a63f05ec34383db2ab608e298bc01305dd4c1697083aa91b3199c23688d906954c0600d8011019d4bbe23d8f4b097d4b8e3f887f31c7d4b4e5f08ea71c914b4622f82fe80a7014c1e14ac18efa2b0275ace871d6a0342967c19b04654ae622f8300a55740f43d39040a523002c0b14e878026002c0684285850a3a1a92fc689092a08e2929c47b0fba19cc42c509da58e1294260833f01ad3986730909ca3d7138c4ab5179893e43662378eb7883612fa730ce611d6d42767308d9ca0cf1264ad84fed8e96388a7f4c485096d32b60bb817319593f9636986cd10113f8e28a81409fbb1be43af4fdb8fea217a7e9c84728693f3e366875e9f97066c0cb801e9f8b034cad14cbf908a32fa749c03d1d252bd67448af49f87127494e409f813e531a7dfc5f91c5d3ef633d95771e2a1cc406b4fb98cee226c3a78f1497df19e423c8bee9f6b1ed496987e09f5f1fcc9484fa78b0a16ca7d1c58d0ca10cd694f8909046a0cd40b6829107ed295e1488a569f3f1be41de4f9b91be33de46681d68ecf239423c82030cf2534c1d7876719ee28fa7c9c5570a2a54a27c6c3bb0df60efa57acaf51be126de2358301136e2132544c38915113e2e43a8cb69f0f21d46864f8397ca3dfe43a8be09eef23340eb8f73825e570a775c6870bce3baa7b7d1e71c79015e16b82df00ae4c3a7b6ce7306013da624e95989ecb126cad84f3d9d1e3cf27b0d3b700164f227aec52112ad3aee24d92a68cfb1c64402418d8d36063219cc491253e242411d83390cfa3aea7acc87519653d5e43a8c549eab3bfcac64f538fe616042f2817b0b79236646c8ee0892712442498cb69d1f21e47474ecd8e163b32571cae304853d463f98f4f8b02178e34385e29dff1dec77f41dba0ce076a798c6611e613d369db800b27413d2eae183b52ba93d1609c8dde8317062c9fd4f3d9e4a37ba79cc66108c23cc609c82149e4b21d46f94f1587ba550406b4f11884e4c1a785c1392bb93c0e34c886910ce1dec55c4eff8efe576277ec4770fb61d5c4294ef39b7e21d46dd4eef88da4ada775c5810bc53b9e34a95cc9dcb0e241fb4ee19376213276ec24300b64a9a76cd183215e) (ReplayFast.packedGroup 6 0x112c421961d1eb61c0c4d093d91f521eac38a8787262a3e62b0ec8470c9a211422b86430c7609a4b0e93750db21c544d0881f1fdd587637c86fb2c321c0cb0dc82b1ee158664d3961790563f7ab0acf5b2c27207c7ba5611906a20747d6560f903e3f22b06c47510a9582e17c9370a0ff0be483f4913a6e2244c1b456098d5a1dd2b03d60716921d2c59656078e921d1c597560588e6087a38bc70b0e2e0b62b01c48908ba0e0c25b8f59127d580609c8cf71e6157f61218964abf71a44afcc49b048557de0b99357080e3e6a993c511264d09f6377827cabeb113c22483f6abe7009c03755f191a20862af7c43b087a47a445b83f6abd347a40fc55e799fe1d2c70d55e3964a156c59655e188de53f425e4b1f97922dfc0548b5e84fb09f426a45618ac22c7a948c0152521576e238947eab9b11bca7e84beab97084cadad2ed0d5156ae23a8852a54b19a430192a4a86f3bbca1b8238ab5326cca1b8506ab3315c49b055118712107ca885593911a2ac2ac5c4a710c955e643b8ab48a271d3c289555d8eaa1f6442c4f538d0e3d4a569c15715a555061279540847b123411e4aa385da2a8a44ac6691129287e2388a1e93af11944eb4b6788a6008439f84410639037e3368b66809b013406f51e580b6479244bc469112d556e259955981e60462145c6f30515554e2e79530a723554c06a4e938a2e3a4a82dc4e720b5483690690c521ae0cac865520da41a4e448fc55538032058aaa7c5570a2e0352658c01300160352015c14500551a0634086830cfe32c2aa0c4890a0d54e6321864d0aad54c603184e0aa5f004c00580ccaa531c7436c45fb8bfa17ec5e1551588f62162a7ec44508760ef2a7cc019001e034283cc52720f1539e13494e6959b19ec42c45a588f22b32034c69f00d10e361c685a49513081454454f79cc64a5aa72c32b29c953ae052821788c2085aa73c26d063100ae2c6802aa1270be417b9092a80f1bdca038764a9cb1c1ca2d54e18fe645aaa6ec13903ad2a0e24b849923c501a60348a8304ae2a72034c069049a2a02a6bcacb04a22a6a7fbcff70a4e4152a61c47b2bb22162a50c6770a61526e364949aa91f1484373946a9d273a4c06a40bd817a007a9a4c38909460fda97dc6cb0daa1d92015c38b0055202e362880a8faf1f7c1de45a58fae4bea2cfc5a50b3d37ee34c8acf095247a41214b6988564d2416a826916d12fb60c381f096d300f46fd459588ee523a259c595096616545b4825717d9165612d859489670944259544d89461fe4a0e4bcf8bfa2f3a46dc8db04712f3e2f58bcea897210c1c494a0a883578c5538257151950ce0ba913ea857016c02e8ee4940f281c12c825315394fae94f93569cfb10ac73e5189865a0ca48c4520d865a0ca49065391866648c23f0c6cf0d8a1f82133c0c104cd4d2621581fb05ba520c0f85303a1120bf48ea52d38bfa4b4a95bd2b704a2096c55e52d38be62eb295bca8304a62a32732cf8d1cc92f3e2f98bce95171034545501f881e2c025a7c013169d3ee61bc80890226152408d4f7fa86e29a27b6c0f3031d3d66248820129c108f6343817b04793b1e2548fb89b7b19cc34c84c510a24bcc9aa843b0efe21a26c5c4a109e135fe07992c6913302a43a48898996b127465a4ae3826e05d42f8849115c535362488506996b11c4a8a4c57815226da5cbd5d52ab255da1ebc67326aa21521abc86f17c50cbe197849d06ae0df497c83d70806130a1ebc357096a0df48fa832f0d32127443387eb269e1dfc3bd92fd07ae36245278c79172e346c60a8249092232d46ac817318ae11d40b586731afe04e4219c5f903ae2324465892511a20f6c2198f3098af315c6c44cb5aa0e11d462bc8811b150f5e1ab84b506fa47d41978699093a219c97e938525ee0f5a470c7cf28650f5e3f58cb507ae315c6de8be31a9a122c12485b51d8e24ac30f88e126ad0f5e3f5888107ad3d5e2da8383275e249a763d42b0b6932d67638cb49de717c40ba8ae39f36141a1ebcc5519662f846a5849104920f5c6dd83830b6a249c468891b27d611d4a7243d797c209248f395071c7a11d4283943727d50d5e1978699269e1dfc3bd92fd15f22d0c5748357160e2b8c2048357160e2be44ec849d10ce4d3c3b48ef308e6534c1eb4ef3958a27643f58aaf0d72119456c82e306ba3bcc5a2847502d619dc3398b2b166602a43a48f6d25013bce1ae82e308ca080424583831072199c3a388c708720d0cac988cf136224a4a2583db074a08ac95b4ae386ae2c1c57c840915c63636a618ea895c72be4557846525fa2ba434c934f0ef61dfc1ab8b0709160e0c4ec849d10ce1fac4408b4508ea05ac3398b33027e1f3c1d58ae312310f5e4408b4486af1084440894b16890cbe6c694dd29ce108421694d7096a0cbc1eb82032afa11cc260844b06ae19ecaea95772b864b74a9586f7288202bc3b08807034a32b499c86d30daa1f9c981807901de04642b989651de64b8c80f84ed22d50f5e1eb8be5196e092462c43d79eb23dfc1248f56865f5374a738403084210b4a6b84b525a632dc6df8383065e316410184730982112c1ab867b2baa55dca9594411c7e4b8c98f432f9b7e0e0ca26820117ca05cc232934908ea53ac94f892526ae08d41eb8629118e0b841978d4f09324e42969d4e70806108421694d7096a)))) (q (q (ReplayFast.packedGroup 6 0x724774445790563eea0dfc831004b211c4228269004a3e8437a93b4804b3d6c01180a71cd200947d687090e3e13bc16e81bf0e2a3ea422b93d90f12136c7d2445789de0c2e01482938096264a0dfc847108a09a436c82870615009642288430bba1c644014023814e2114225884308a20fdc14982c508ae39a47ad8fa11e12012c38180231f5a13bc012898f27ea1a9438c81bf101a17347ce4025908a210c9ec84db259a20f47d24023814e115c7348f5b00963c2414982c51f424fe447d93f5004613bc4088fab1d1a3b8c0128b7686172114420881129023eaa011c293058a115c7d08f5b1e124fe447a92f1014e39a4186830b1f4a008c74a483d8f123ea2011c0230dba4dfa40fc52709a1115e40d845689b7211c420830d1fb9115e14982c508a2112c1fb80a7108a210c22b867d1d05115e423864d108a115c321863b108609a426d8f671e023dd402481bd0e324dd440686fb0b9a3dc43528f63103e22b226dc04b09b61c647ec8f23293a06f447d93f50d4b13bca0b44db8096211c422884304d21b6437d86a509b620342e688450c86210c32488050bbd1a96352884510863c4c7ec8fd5037a203401480710b9a22b47e0881fa5e224e2352c845108613bc7ec880d09da17347e04293814e0b74387829289f7349c3f78d2a852709a405382dd0dea211c42286d8814f2114225884308a20ac416380a707ee19f414944db90563fc2257ca07158a2c5c1258aae874712cc949834f869e093c1248c2a869f324412a8bf485270b1c1498831102e3eb2053c0a709c60b1c158803b0896114402a91e907f20d3c0f285cf26de26b49ce81a5074654e21a7c2c7014e138c8f48293069e029c27182c723d2584414943a38c86112c08492a6869f583c7ce429385860b2c7c282b11ece0b1c1d182931ece3e8478983c908a2112c1fb845509b615541a784ae89b73d9c7d08f130792114422583f708aa13ea1d1c2cb05623d9c1638fa1014e138c1618455089611448f48fd907f20f2c1d184db09f70d34257cf851f42110c22584ae89b70e8c16582b11ece0b1c7d080a709c647a47ec83cb08a2112c1fc82c31f0a11542218555069e12be25d8f37095e34821d1c2c305963e141588f6705270cac14940a7858e0b0c15882cb089611444a38981014e3e847b38f8507463c4c27d910109fe3f641fc84db2aa513ee05382cb128e26041638fa105623d9c1618f8507463c4c422884309f63b04194804f107a0a549cc86fd078e207c7ec44fb85960ac416182c7014e3e144a389811f423d9c42384550c9a115c321844b0c7609a42aa834f1fa21c1c195829709f60f2c9ba8fd889f73f447e08f850c76192437c86fb1f9a3f542d58597099b1e346a343a380a20f241a3829505272e147e840a7928e260416382c3056234e4b0e898b25e2029c1498703217a0e8c266805111860d1c35244cd9e123ab478784fb1e46211c32684570c8618ec13493750df21bec78b8f1f099a151c78643a3a17a1c0c1d18f091d5a440479184fb87960a5c19585551e350e8e38188c327f244047d64293814e0ac478082c71eb6114422583f70c86192414987191eea0e8c7b185df0b720f345d1808f1b4d0e8e321844b09fe57f47944293908e211413486d90df6586a053c2b105860b1c69c961d13164bc414986fd0e06029a149c2c3058e251c69c8981108a210c14983a3217a52141e384fb0e32207e2ee880c89f7251c4c08347058e13ec352ceb90aaa3ea227dc94713020d1c9cc8f951d9d0e8e15882c71eb60b0c69c961d13164bc41d19612814f114422582b1058e0e8c1fc803b108e211431d864904d21b6437d82871ee224c476d80a703ba04842e794aa8747211c32684570c8618ec134910123d24dd47b184fb0df21bec7af8f6b099a3dc2149c2b105860b1c4a38d392c3a262c9788981108e193442284570c8618ec421826900020a4c38c91010bba47a49ba880d011a1bec14183c707463d8ca028f7087470a5c1918443089633ca149c2b1058e1a94149844b08a20fe44d689a5135a0e8c76f8fac874726b41e588351f910a4e35282b105860b1c4a38d392c3a263448a898105260e8c85e8ecf07963ae21d1c64308963d6c40f8f5f09f60e8c794481f8f560d9c2578f2885270a4cb0a46a585620b1c16189471a7226043529615217a3b3c40f8eb88d4b114422582b1058e0fe41618947130211547c082971eb639543528d229f030ac416182c71a723e047ba832b1f2b15547f74f8188a2112c15882c707f226b476f46a5935a3d8c321863b011e13ec7af8f290d621a940e98ba49dbf207c40e8f9c935b13fc2e781e513593a7640f8f949a733de440f8f95106a44047c04947858e0b0c1658841128e34e47c28f7910563e3c37d881f1f2a20d47c089230dc2164426985a900663b7a69cc989128e0b1c16182b12c3a34e2266c6e50b2e14842664d3985960ac47b382c3108e115432684570c86112c31d864904d2587c7ec937522021b6c37c86fb05063f042d58fcd1faa165ca0284cd005e14642908e9d1f664fc427d834d1d820ca469c561f85960ac416182c71f42211c422844b08a209a43f583f909b61b6437d88151fa92e1619485551d81136e7b383cb08aa112c38a834f1fa20cac69184db011e13fc6938b851f8216e40e68f13014e3bb2b0ec84708aa) (q (ReplayFast.packedGroup 6 0x1d2c3a38d7a92ff35f466787491b1d05be4bf938302dd3d7e02595f29eb74ebc4a04e7f9cfe3eda764c2bb069901560868ec8807300e402a81dd01213cbe36288029e5353eca808d749e3f049495e843b252d3c6e2c286030b55084e09c82129e2f11b40549586817b02cc05e4f0f81724cfa786c6f918010cf619e80429e13003c9f14815902a49c2780cf010a4e14848484f01a4c6148c84c4ef18ae6142a776c2e506de0d4a37dc6970df53ba634788629dc7258c30b4edf894621a2760c0d91d813a1674293ba9db71a749a74ecf88364cb2765d18b23920ccc85b4ec1a3123b6205fc0bf062d3ae620d894a9d5b04bc10a4e9d88d23cc274ac4950a0d0f861f084589d070bf417b92249cff000c14d82f91ef934e622a8d389ce31a44736c4a1048539a622184c09cb31f2484d49338b02146c4994b6596ca55024acc5f512b11bee07886fa9cab148c290907a9b4f15b4ae24d57abaa16a4ae14d43a0f246aa69cc0030631226623488989a57109c25e482986da20a2693c65b1a4d1586af1855f0ac1076e798813903b5349e12b86a925da275a691c4912b51345e09b81d699eb19843e792ba99e74d34aa3859c97eb078487a4ba386fa2e1621384c296f3120411343bf88de0efa5bbc4a929e528ee33c9532940f0e0c20487f3263d269e2b794a0934b19cc2d6498d870a26aa1dfc38908360efa4acc2570272572a4a3c6450d65230e336954a917b4d442a486b6907b496c943883524fd20ae24d94da905312649bd481f8cde1aca408c2f711b1203617c811c8ea70bdc84c427d806a09f237ec7c923891bee25292a68d9b1a3432846bf871211dcaa8464d86ea4b7a2edc0370a15159627a86e1005213449c1845089b709441268b5e89773104650824b1bad115e36286cd0ec1114602384f500dd0e5e0248027037a01c2185c6910d650abe3ee9510852711cc3a942898a4628ea017c6e7005d07862cc859721f50756374960a837f19b4b064181809606020bfc6430c761ad2053c7030f560a4a017c02f103d00962c085db2bb9008e03486bf1529000e22a844b08a2029c00182b3055a0abc01184e30e3a22dc0bf8e7509d213b47d980251f8105fe27188b70e3a1154225845109de13ac2738e711cda009698a95530b9a05fa011c269000622f437d82af055a0acc0118f851ef220ac7c7402384d2000c45e828705121bec38e8023101a0abc1598025037e075400182b3055e20340118269117a1bec38e8289050e00940df80290c86112c7ea8f13009201bc45692f112723f0427b95fd1e6d07560ea8f0900920c2c4d085451f5107564158f1f072e4fd44c789a10a8a3faa012c025037f3ecc22b8f98804b18ec32492bf0b5606fc0148fa11faa3f040128b79280906fe26d8fab10523e72012c1ad27720752011c2690006008c37d88bc8047203400182af055a0acc05382690dfa009445e86db05060a241438023037e1e74392898b25e220f20dfcf130052148402489788047019438e855903c212ec01181bf1f423eac771879d1cb106fe32687a50aca256c4ac88b5131e01cc4d381be8c9b3a747c245658a42159225dc5590e3a01940f0864d0e7e18ec29885590886190c225863b108212ec35881fb252e33d44c3955b28810786221844b0c761924090801f03c216ac285816723d213849ea8195097625944088f2e83c3190c22585cf03c24f0407b92a6907b00a4a544025907a1bf44068003055e0ab446186f905120a1c7d28f891fbe58644c5898f25e24fd429b8931072e01cc2c88ef1004a3c5a461c00304d222f642388452a5120f600182b3108e21141348fcd0e3a230a37ec80d00060ab41598847108a09a437e883d117a230c7e648bd80060acc15682af101a1bf4134883d108e211445e88c38df21b6245ed6171f4920f641e87a50f3a3e1241ec6bb00521484a35480d814e000c1598e75055e20c4734430b8052264a011c5d1108a210c38d88028007008c001830b101a208c7b846c18462046a33ec845108619f2185c0a70616000c36088231cfd1b0640680228a6f1b8427794468617008c406830b130226240018703058213bc9ec87a910790c2e00184ef0046211442086c100460b0400188bd06161b840258347217a1c0c39287ab128e00a4083835f0a6e22b497888c3288d251e7f58fbb0a923b2a461c84110861f3c3e488751bf2109c6c948bd901a20f64118f8e901b211442086c085270a4c39246c187665202001c80d00460b240538e751ece012c1608f8500063ecc41e86c10aaa3f42360c70706560d1c3cc945b11ee25444ce856710fe1b0241ec02305920b047c280a71cea3d9c40680031f66211c22a8845089618ec4208269069a3b04a9c83290e2a1b6437c86fb050e3f34ab98fd50a42350c3e58d168007012c2a285471fa23b04383834711f628ac9fa8002901b008c16480a71cea3d9c02582c11f0a00a427484ed1f663f042a28fd106560d1c47b88fb117a4fd42a38ec1113a06b44068f1300c6173c79b935d03863bb2406d4751e6d06fe0e48eec804b06b49dc4023901a06fc0128023108e21144218269107a1b6437d8fd51186177440148c3902a3f6241ec719037e2034012881b1fb120466ab8d9508123582406c2690dea211c42293b48f13040c9d946a5824207840d344db906a20ac7e341d583aa) (ReplayFast.packedGroup 6 0x204437493831226466417c917e922709a44dc8913206926e617c90471227070c9bd46e9a20a445c80a86e90f460be401389129023005c00e826927664e644258a53141e1f3c09b8a6f0eca28a41248a771442438c0d395fa8ecb43bc17c90ea87334d4c3e5933a841f0084962820f00fe2044261847308de1b543658011003a1b5c0b089b90fc60e6450189c913c650b421089f3257a1d9489981c320c927ce50289e3002e00740d089fd02e640740e190e8873311bc4dc801d08e600440b088110986100c22d8017084227fc5058399144e27e49cc89ed0cce21341c189b1136a249448e935f13e2438c0d389f32bf64abc4f24a27a88e04dc36586d70fc6004400d91332226402452382f71499282e36586d70fc6007400881610daa005c00d89d114a6289c4f58249142e57ec95e81a70eca035452492a50152396452549ff803a00440b086d50d9609a400d89ff0492282c50b89d1144e4af43b280d5149202a484049ff84d21b2c36b87e30daa4e644ff4a0b8d961b5c3f18269026e44148819009148e4bea4dcc8110986100c239846f08b610844dc8a4f13ea40345058a7714b204dc333838325b128a69cc82572859083e26182d3041d26e64dc8257141e221c50649b993f2221c4fb420f80424b1423784731022130c4dc8403095a004400e808908424e6c1078a0313d6092425a8a16841f1b2c36b87e300424b1422d86d504d20e641078a29273250b452381370eca440a514c6d50d9609a44ffc75f23e50e664ff8a31270628a433383830f964b62107c6d50d96004400d820f27320e941cc82f7285a291c3b28a4d81aa41ba523c24904ae403495e87cb14410e664119110841f1b2c36b87e300424b1422d86d5041e1d7c91e42f389ce24d2107c6cb0dae1f8c135826d05e60bdc5238101069a26bc1cc8a4d13c627e44f689e903fe083c41c848b12763b824d7d12f221242843d489ae949b04dc500835d1419291e36a86cb0ebe426a4dcc6cb0022007436b8269003603344e489d1139a10b49cd89c70fc6402409b9071220a0bdc88b4811937211cc261946b00ce11cc237845b095a1b2c008801d0dae09a420182d3085a10849cd87e3213e27445298a2713d629140468a470bfe076c525881122fa0d2c46988cd03b205dc4418823149a293c30191b290234664408917ea13f1b2c36b87e304d2516c84f919921f645fc09b82f711b227e284fc26b04d240249cc813721de43b487590f705ee1ea483689af0202427aa2dd38321f6208c87b49b988e611bc1358011003a09a44dc8a2713fe0b5403f939b28b6279a4dcc47308de116c1358011003a09a416a807f08424e6ca35917d137151ae5078881141926e6a3a89b928d551d64fc945b14a545f636a86cb04d245f2a35c6670da21b5c426939928b621b43e4888314aa292c5278fb721c62022a2dc6d50d9604dc3af90f8a2fb1d7c8be407f84d609a403f54478daa1b2c3af542d8f96283aa0bc011002e006c10180cd0085412e52887cb14f5403652787cb14ed40264ef87cb13a1074e0e989ea853319ac14c41d3827e278a0d4c1a9038e07440e99008835306a482581c5201906a60d481c32235282609b8a08a80b283c3a389fea7fb1fd498f53f98f860eaa9f1c1390276280a7d4c68702ea3ea29eac32b10bd4eee101884109024b129daca530e8e29429d9ca270f9628c29ccc9eb0f9627e29c1ca2713ce04dc4ff537f910228c29bdc9f70e8e27e28bed37b22fa0bdc8ca537b85fa0bec8bb535394a61f3c537533f88760fda99dc7c914954c7e1c1942ca62b2ae499d52ed8ff63eca786c49f05ca0d4c101847d08b20e3c1c88f0d016a031400f52cd853a4cb256ad60715aa2b6c3a28adc819f004c00580cea58733dc777430589361a4476e95fb11ae0814420847511724bdc25f830507c14abe0bd84090fe612349574f518bca3d4295ec6911ec5144e1768512a52715bc4c1509181e64fea7f5d0911b763fac8c4c8911b3d4246ac88b08a0f31bcc4914ff189320dc494e4feb9fd62e8c5844feb9fe236ec7f58473161255f4a9595231aae037a7f8cfeb2baa55dc42084730406570c96e812316124ff4a5e8459093a3f727f7cf7110cd3fae7f58b0885331a3414c4feb9b82220cac88dba9fbf220c6e04fd188e619bc4c88fd1252d3f7643b8dc29fb31f3c2ce4fd58ff61fdc36c4fd1abf63e1446b4fc98cee557442082050d364c9c2c385110aae3d9c72d4f8fabba3e3c2834f0d85ca3c32776c2e51dda0dbc786c34d25863c3418b4fc7a58e3f062a480d69f7717e420b96009f6f1a3c24e88669f671a544314fad8d224c4407082429a534bf46944fab8cda1aca7d4c24f09123e6e7cd82389f4b11ec42a4fa18d1e19b44338f7110d13e76337950c99e719846794f958af61ada679c13f19e53bae0ba8eea9f1f258446f43138efe1dec36c425f804e012c12f9484860f0c1c18984588f7b1c343de86d892f300a4274804b12f13e1604c803d01c13e069538f79887608927bac66d0d22120494b89912bca4c44121809901c13dc6389935325e53dae02783469ecf1cc438a86d89ec719ac2bc86b49ebb061c0c880bc91b71a0c46d86a88a2b1a6428a877b0aad35f6404944b100533262748f5c937f01240de806a8f130c443c4411f823e26fa4bfc97f1afa33243a28ccc9afb))) (q (ReplayFast.packedGroup 6 0x11fc5219527040e4db2521c47f1082127c1728b6726623bb2520ce83210d0c1e00183069023123440842138cc2084a51bc6651e2d1ef609f8cf4841f19a4107426f84de1ef251ad3bb1ee928ce12a8f389463125c7674a2f8cd23c6a157c47b055d28b633b955c94531bcc9e34455888e1152513cfeb184128962218d389447000c7a442ff88c60bfa50ecedd1b6d037e23a80de873b081c1ce47b984de1ee24e2c463138928665a78eb4942f1a4c7c94a1588f253da509c4a3283d283e3789444941b103c7d743d3881e395a016c02d07a50a2e378828a9417125c69245b5891a16d2504c47f1e290a1621582848c27128c781445588aa394a045c08b0c263bc2502c56f0192081c26f80bd26e5280e34a93410a263f52500c5110ade1bb24ffc6951faa219a4fec69513ef11d424e89f59fde4d3a4f9c60b2a4527c6136826f1086127422c43cf908250fa05fc47d017d0c5e36a86cb04da09a418b83cf29cd27b64f683311102299a4f6c33114c902b601680ad26e127ae7608ed9216a0cac85649e78dde25e24f2c57b13c7185435b49cb93ce278c4f28a651396279c4f28a6508ea27a44ec49e5911a278e4f289e713b2278c531847510ea29e424e89e986fa13024f2c9d90daa1b4436586d713c9279e4ec86d50da21b2c36b888f11222796a9d8a7493c754ec4ecc9dd13b2223c4ea49d993ba278c44689d893c72774336887513c24d442a2899e93a71cfcabb49d1880a0e0ca3d49cb893a272a4e6cf271d5e0ccc79d49cb911a21dc53e49c98c1256624e3c3b5085d26ee34788689373544c0c7c547031d078e0f181ef0bbd26c62308665042911de23b83ba928f18f44a349af883a4b3249dc6910485244e30486b692231a0c9ab48c786b612da408c17b1ea11d961ad88968dd317c47d4464f8bf25802315c333065a47da235c6d10d9609ac008801704d2024439582d883a711ac0e989f088d74f8c5048a4a8663223c4428a7a847719ec5bc401b970a006a03fc86d135e06fc52d401b8036125c03f849d0476297203fc07f047721b411d407f8662080411d88390c9e006c24c849d090629545198a4308ce0e0c1718409127610e44f089bb123a01fc48883ab13f629ac09b957d14210f2e36886cb0dae20143f1924104d647ec00b801d07aa0f2c8ab921f085a0682198c23b1092193c00d8499092e127424d84831426285c5118a19142a0cc450c8a230da21b2c36b88050fc61fc4920433187060b8c23589cb00fe279420383310fe218aa198c46b123226c41d58911026e2874abe89fc8477193c00d8499092e127424d8483002e007411d8a131442285c5118a19142a0b8c1c184630eca06844f2840706621fc43158919075604bc09b95c313f918ae41d89bd124a231c1ec862b27a90cc624d84971432101c24e8a2310760e0c24186d10dae20143f88f912336456446381af066108ee00d849d047629fc374807f13c11ba600d849d0932290c51982e314aa118c32786e906ba29f2374c49d092e29744fd840702e6007400b849b03420e0c10084831e0a231c48c91390756092409795c3142108ee327801b09321d9411d8a250dd2290211dc7650476006c24b848313a620ec10089d1139a271c3f88f568ecb1b44365826b04d210b416b423b8c9e006c24c823b144a290403f86e9892e126451b8a350706120c4f48173080e1ba4493950a8dd3125c24c8a37080e0e0c231891b075604bc09b95c3140108ee41d82010036125c24186e904761d9403f8811003a125c00b849b03421b5c24e86d1100a120c48989eb0fe205cc8a24913907608041c193af28ae279a3b2c76514b52046a9d89ae80ff022403f476594625354529423b8036120c34486e911ba08ec24c849d0daa1b4413587871d811ba63b2883b0402006c24b84830dd22044a9d8912902354ec52946e98d961b5c3748a53149e094412689eb1022280a374c83b0402006c24b8483135e0e0c9d786e8935f21dc52c49139462535452d47658eca21d452847658036125c24186d50d961d948fa891314b627b445c8249140a55f43b04913924e21d43f885b513ed1d968fa87649023088c3f395d48ecb249c3b2945310ee27d23b2ca5904a227b2374c8771459193e327801b0f8606fc24e843b0dd22154339887714aa1f3c53846e98f86293c3e793c514d9193e3e1801b0932125c24e849b09064ecc1cc864f25f61d9453f8a531442296c520883b070608049d7892710ee4abc80686e914e51d9624e87cb10da2952374c6711e35193e36b849d092e1b44402904b0dd21d1c32746e990ea29fa327c0070a631f2c52a87f11489083e3079598819b1fc452d401b9cd20044136801704de006c06684752776116401080430e7e226c06a40cd8d961b5c10786e9098626e4298846f08e6547c3f189c9095a0044134801b0c9e2044066810105a609ac9bd8765276a04dca028a0c8ecb26bc88b464f93924e641cc884b04d2294c5078913026e19a43b2824913be288446b869102121ad2298c6e9041e1cfc008826d002e09bc00d84590c7a080c3278043282e03540868530841b422c10691169393004400e81e902c126e69bf8a2e922709a45298a0f14ee04dc12b87649023204417e82fb23b9204684182f921151ba610784c1098611cc23786cb0022007436b807f08424e6c3f184ad04d2) (q (ReplayFast.packedGroup 6 0x13dc8d8402d820e001c08291bb0126462c02691c313424724038902f005200047a084f72362042403788ad115e4bc44a88537271e164483e854b0aa2159c34f93ff1062469c0f690fd1262472c10d80750f6e213c01691808213011c1a44107820a46ec02691c313424724038902f000213dc8d885210aca0d22082c04d238626848e4804d00e200042f085450a15024e038902f005201348e186e10096298a038c00109fe46ec0268106805f072487e4001805e024c02691c30dc201c4000902f0e4a263c9fa80e38052151c13b90b6812701348e186ff14b500be038804d238600048178029005e4bc427985370b224c8c3708f411e8646c429194a920fa001c4178831104646ec8d391cb00ea460413d802d072a213cac29553228a01249de87030dfe462c8e488b70123152c3ba4075876608c2038c04d238600048178029005e4bc42798519264601348e188230f521e6c3c791cb2336001c8e486f700ea0bc4186811d230100ee025810c805f00bc8cd898b009a470c41891a7006e4f643d3878f14b100de0268281238500be4c588ad000240bc014804d2386268413b8349239100b6978932312ae041408e85190b220bc4a0340018002462c02691c3057602b2000c02d23020b0c8cd802f000242da017c04d23861b8451c804f2362257c52d400180b200b48c0802f000e0b0c8cd803b009a470c38186e10aaa47244af879313420cac00080511316262449a914525e2260428c82b1052e41f41e3831f135a46c48dd8109107e00dc048402f805a460401d8269009a470c38186e100e21c944c5898925e22604017907d05860b1c8cd91a7217a527485b914502023e149b790fd128a46ea038c02d230201348e1879f0586466a016c04d238600b48cd82cd01590136026902f043a0b2c8c5404d809a469c03882c9230101c610e918b009a469c01682cf2335013610e918b009600a4049804d11f64fd4038409382de4604014821d231613b427491bb2362520c2a382c501264512026c21d2316012c014804d129e22d4038ca3d00e246ec0de94832289024e8cd8179216d01360b79181043a462c0148289216e024c8a281790099024e10e918b009600a414482b300de22aca3790b702de4604a4180632376024c87e811f29461aec373851912ee001c8cd830d28b1024e134821d23160104090801f058a024c8cd832901c50a260b79181043a462c2aa91c90f5e01320b7c21d2316012c14486a121fa0a5445688ab25e24c8c08e82f102de46c42a38981043a1514159d18b23923b2ca6c416f92ae146410e918b005a466c025802902de332483e8007007a51643c491c9299642da14ac21d2316012ca0d8289843a462c025802909c613b427491bb23621c3ca418547228a51dc1e491cb0eee239c4c082950a8a3b2a10ec711057e0acc15e902f2302469c014821d09c613b427491bb2362520c2a39145216e06f444e88ad26461ddc52a421d857e40bc01482bd234e0ae48cd82b323020a2445688af25e24c8c48a895703aa047428c800705e251648e487970962087427c8a4c843b0ae48cd82b3230253fc83e836521fa0afc81791b1043a0cb41b3428986ca43f415f902f00520af48d382b923360acc8c0826b04ee0e5c85b91450a8e3e148d8828920f90d9615f902f00520af48d382b3230207242c988ef27ea227485b8547236213a4319421d80521bbc9b882f109d2134428c803d216e026410e80d485970b44165919b005a46021a3c835056a469a140c703021b0ad48c54107905e470a056c831234d02ae0ea82f905010136162919a806f077487e402d805a02b48d8402d809a42dc083804d216e00b481787070f3202ac144907d006e0404a6891c30a022942055c799009a42dc016902f1e823d0c27184e709ca470c8dd870f1182554c2e191450aa6014405582f105f20bdc003907d0a5e4fc2083c555239102b602680958a8e42da026c329006a01348d88a392386025408e88eb122a1eb41b24095805a40bc280870f05f250f4003404d805a40bc026907d006e013c2a2810d23921c1c1a388f52646075408e800705e214b406880931455013602786ef05ee53fc04a88e7015a2604291834714b100b60138a6523861c3c01684ed09d246ec8d892bf0a8e451485b8107009a41f2016ca6523861bbc013804b005a41f408390b70a8e46c45278979132e472428c852105e251640034a658dde009c02584ef14c7257c0538a5994c647221a4c555216d041e19486ef14ca075408e800705e2299c08391c328b20d248e491b109d2293a083c04b09de041c4c08a5894cf146429689792361299602588e711de26049fa834704ee47242748a638a8a46c2026c035065253fc04a804d11cd296e2a291c894b3009c6754a55a8ee472a528c29100b2024416991a714a2533c8a24a538a8e0d42528d48303ba46ec8e790fc843b087485b80991e823d0c135805d003e04942a94a4f9ebe4e2c3d741cb8f261bfc13584f5277a1c94024898f228a4fd47c2807321fa06b40e580fd0b9e46ea158c2c305620c548cd918b27e23dac85b4a4da34e466c26184b11b99161e2c393268b53570caea85a911c5292e3398a46949312045664a478de61bc44284a458846201a521c241047e18d47bc4261805213b4130434d801e002c0d342e5893e0b941a682a71082) (ReplayFast.packedGroup 6 0x18dc0c582690259227e44f893694b735243f884fa94b318d466a4a55908a4cc2528c489090e31b2527d5211c15293633389b29487201c971800094831f948dc4a3d997e35f251cc3772bb528ae09793a2944311cc9724a1790f6391250acbcf0c2e4642509c883142121c64388e45110e390a508c88d1c8128160b988da90e321ec4388e40916712a4420820508ea3b6c459809f28a20f724bbd2a90cde080c421868f26a23edc4cf8f9d0a7e25dcacf865084d719bc4c89297007a128413580992621280eae1839725b927f624e92f693f72cf44fe89fb1102223c59f807f16290c9646e88df117e24a419249ff88fe0c5a4fecb4110ea2cf24fdcb3b111a2cf24fcd45d26ad0c16348849b08ea0c147428faa93ef3ecc97689de87931a5421d844110d257ac1e447378d2a1614339884110a24bcc3ec843b08820f2439b886893eb1dec1e449f18fd6575a4f6c673017e21424f0c56f28a91f062c587c093bf210c43483b1087601bc328873325e5031e30380c691572b3c2aa8232818f19c445540b7816e031c00f49dd8de61bc4524452f81ee14ba4eac69713a919d62c286750fba05742d949d98d2e20ac24d92dd2b860e5c12149d58cf603cc1208f812bca02bc09849cf8cf626ea4e5c58d03320524a3149bb8d320f5a0c8c18703220b2a4d6ca4301d303b4074801e9343126c0bc49998ce60f5a4cbc69908d5264e0b6830e931312a4a4449798a92235a4bbc6ab0cde51f4101884326a214fc0d9495f8cde4f4a4aec2490a0d255e24b90d892a30dec96f4945892e3ada49ac68b0db124c618785d107b9245e766872a91f74b1c2aa8dfa915f56fcae248ab8a2205042c2820909be047c2d6489d8fd61c0242bc24b10211ebe42d83c70f5d20fe41f92c6909f050c0c5483f9f82571241ac461082222ec4d948058892110418b47e3894e0c5a3ddc7cf19e51ebe40387f500011e261c4841f14351d9eaa38f308dcf15c448946d98cda1ad236bc96712b90dbe240831680230dbc00846b18cde1ac236ac66b26111b46251831687ab11bc9ca425f87aa097a365d34511224d1435ec88310ee37e235dc9b31d7a4c7a350c74f00a918ce206840f08122e4a309c05f2401164e33688588aa353f47724537a1262902298c1430595058e01e941302c509ae348826b048514be34d85110cf203e4297844b0886090c07092968a5f080c78f865088d7127423a867708d514b622292c889e754acae384572aed1346122896485cb0b942688b57027e2ee2268c137027630d2172cc0f172a04e46b7407389ea01ca008c01105c911ae00889f487af00444fb43cb802227f21e4c01113fd0ece0088a0287330044502439780223e121b3c0111f910d960089314869300447ae434780223d9a189c01106250cee0088fd4866300447b8431f80223eb218bc0111f410c360088f0c85ef00447e842cb80223c3a05ec0110179038600880e08527004414942b380222852158c01129850a5e00887ba852b00441eb42898022398a140c01129a509de0088dbc84db00449ba426b80223f2a0c5c011031509a6008833a843b0044509421b802250ba0e9c0111581072e0088efe834f00443b341a18022285a0cec0111dad05e60088e9882df00447aa416b8022184a07cc01101f105560088ab8826300440ce411f80220552086c0112bb103fe008952681f70044ab540e380221af2066c01123c902fe008935480ff004442b406f802205aa02ac0110db1007e008801e80a30144a134037a71a215200ec6350485006e0d98618802f1a44aaa40118022272c4f680370d961b5c00d80551396047c2168421084e1f8c754952d00de005c00e81a10dae1b2c01b826d04d2006c05f86d50da203fc3f1805504d6273c80483cb019a01fc4fc886d13f501fe4f0817300fd03368548329229d01fe4368a2080df01fc52e4011802203ec01b801b08e2539c39f802113e2033405289cb0da21b5ca8384c3084e01bc402800101c614c446c40e390da2842008c9cb01c600dc365801104da005c00e86d704d204344ea801b019a11c41788319260214bc28c816f085a1084213846b02c21f8c27181310b6216cc7d3860f0c7e069cafc802282631b2c36b87e3002200740b0826903a60e64098910482df038c08689d5023f00dc261410d93da00dc00d8471062d0426334951c820f0364aaf41058cd2186207dc9cb13d9038e4e58330819b00dc136826928c2006a056c47b0fcd025623c8266806f272c01b837d13d9024e0548e7712e901d672a8d4280e31fc4000406f94fe1b4436b8805019a000202ac20308e627c2026c4a7137500ee30a9598806f27744ec888113bd00be14f80fa805b18249eb4001809a470c056804d23860004277902f09ce46c42a291c900b213ac8dd84e30dc207bc1668055233641f43c982c72302245c17b88eb122a57fc04a4001809a470c0568071005a466c81780290076264c0268001005a466c01b91b1292a470a000c02d233601c48178001009a470c01788ab130213dc2a285472376472485b8999068e462a017c07101c640ba016c071205e00a4016898f27ea09dc85b854700e240bc014802d131e4fd413b90b713164bc4049918b04d601348e186e123624e3c2aa806f00e641f48e48049039645148d38f85005d00b602691c3020a46ec000802d0f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc7c98e1a9ecf22346d84f5187aa357e43b888d1c5533760b9840f1f350f5607483d51caa3dd22fdc6830bf6157c6c88dc3172b04dcafb45fb8d06236c69381731abd0f56074887707aa12d476b43d59db23dd4420887701d21a0c2488f510bf63e8c10195772baa13ccae192dd025e52f466e896307aa2e547d093c902e6000440d8f9a99bb55dcaea86f70ec21ccc33d82031e1917ee7a88ed908ea17ec7ae8963128a1a0c66e9357111a237471d8f671a2117ee34185fb1db13d467a8952b1f47223462e4f5186f612443418ed91ea2258c96f8b951f4205cc46d855f1f2638ea7d0c88d1b853d463418ed91eba17ee7a88d2709ae17ea7a8c4d71ea13d764468d909b6b1cfc7ae4cdd8d0633746da89590ab6135c6d74f93881e04e47cd4f9191063e164468e289eeb03a47ba8f81896a2cfa7bcc883111a343a7bac0e91dc21a5424e88670fd6479c7678ba3061934ae767830d08de220c4468d0f06f634aa186c683110622341868dc09ee3020c16c4f6b896a32827b3c8d11d393d7e33d83ca9ebb1f0cad54a0f884e283a782c37d270918ae782862b21920cac861407980f20462664d0b1199246da7abc7450e922e02633c7450e92319a7aac37d25393366513897519b10a3607f8a71063a0c6c17482e7051a01527a8c55b0abe38527a4cbc3098e2f5a7a1c4151a2d3d06632897517ed16ee2dd8aa09e772ad40548ade9e0b489c903832921a139561be89fc906b095441a484f829a213a722c5cb1e0907363d28e44835306a40e64dfb88fa39524fac9f52b1934be2328dfa957300fc55c43d5892e0f523d7c5b70f5d161e422858695eb123c69749af91162bd21f5c3eb261900ee337803a893f127c4d74e85884e1f9269bc4052c050bce37082f29a5f05dc9fe4d238492348a053c4f5014d31ae12495a88503120414040e9912203a25c3c487091231c244fc47b021a2152074c0e9113e375c502c55b09ae373244fc55f1e2903a6448889f1d0a03a46978b8718d6195c69b91e71a421234502489f9122355478a889f01d23cec2654a058bfa281279dc5fd0cae479c24888db02e622346cf489f9d0a2cea265c88d1761132626584c9113d3a164488e849e730d6c5bf4d3790ee34da4acc65712b13c9e4468d349e3f258c6b54e859aaa12a42788b3c92b302a44ac4e2588f61f6c42949ad850e0f0a1a2c1391ac90566086885281d322441a240b98d2e272c0ac80b9015e03a409882408c6320e43e88407070604ec31841598d2e272c0ac89ad026203a40514c31a3ce1b2a1a2c69f18621b2c1a28c31275209446bf8e24986321dc1a2869f1d0a095c1598c311afe0e8a742c877068a2ed46bf84b305674b74057952b0cf6080cabb95d50dee1d84423928f09be0aca0acc47902b2087a1a2d441256e3a7c43b8b1d01ae4b1c7de83450a923a1278dc87717693c5e7de888a9e2b22346eb4f0f9a221d1468940a3a54e111c0518f80851f0a3c020803f04753c363498e7729813c169df83469d0b1d8c78c8ad524492d9e0108e8516cd3c0e462927a806301240d880309d3f3a7c77fc88d10ee2d2a423c8471fc5398ea0e91491cc53bc64ee872a84bf1c2412f4eed9696157c5984037908255dc33d80369db321dc76c4ee1911a21dc4418e4c9db322345f44ed7911a32ea01bc03714e13b3e446888317cd3b2e43b8d5293eb12744fa4ebd8cb2195c43b8e2c9d6b11c4a834eaf88e24e9c18c4e9f9d3e4df459e4ea9910622346a84e9f86ee2cf274cc86d1c5520a6441888d1c710c364fc8d8e854f0db441482a706193a1639f822c9d071f3c654411f823e07ea73bc8410ce60502734c65b12b1398e538831c934b16144d24e598de24da272bc63528191f3634a87cc9cab4eb453a4d2585063492679ccf3246507369e89003204607348134e538d8a52c25facbf50b3646e23c9d3b11c8a49a43c9926e9c8b1e343cf926a9c87081c98d4e259106325270fc8831ad937ee1c181371c492cf64488b3c9afb0974445c8911af91af635e889310fe222c7264dbd88fe19cc39b88550ea202fc6dbc77f25d935f644688831be9355643b888d1bed352606b83dd0fee0c4a6a1cd991b2e131c6ca46478c6e191a69cd3e526b534961748054856319dc1584cf583a60eca679c59b221d162e2c58a7095ef081c7d1451f8a3e2ab4549813715ed2a2e5458a8c99d7105c80f4cd5885e18cc8cf4cc9866646125c8c7090dde097a319ccc90c66105c2098b90999318cc5cf84151aa932fe9e78d6d0f9235920ddc637037531b62f985fd152530d63e4859c879f0b9c1e74bd9816a2f62610c0f90b1a154a607c9dd00a92f660628130814718e40514b5783262d5a53ac0b514e92e562f985fd17ad2e1632a86571c3d2de64468bf696af062400f4b41910622345a44b3f9106223465c4b3d911a2c6259dc88d19252c564468b5e959f00540058166959b22346574ac1911a21dc7214ab9aba208c45244a7f979e3efc5ec4a7dabaa2afcabb4a7bab7e1ada53cc411026e3a7a252c4a5146929de00a84e094eb031400f4a7391a253aa538c7570ea20152537c47f083a0e244d58e810fb61f5410e4a6d911a37a2535c88d112237a2136cbb71fca09b2533ce430fe236e2532c38308122382531c47106ee4b2a52ec9711ba524de23e94a684d302dc973418b816a) (ReplayFast.packedGroup 6 0x5d42f686830cae1aa469388db12f635ac24889631fde34d2153c2a704ae09445bc42a781d20a9c186888d08ea12746578f41119e259c56386991332219c65387eb07e205dc7ea8c86861b223415385bb02ea17b434183d50abe258c75c830d11ba234466c8975102225622afcfd10abd16ee07482a7111a1a0c23a8c511a0e25d4467929f26ae36e47ea89fa87ab127434c92fd1332219c7c283d51895157e2af88cf11a64a7c46685071ed6124409b92fd1a39157e0ba85ed093a195c4d9869925fa26644338d1d1b020f563f584911e9d0a9e65a8e9e846f004434f8b85135e08dc0748a131ef22cfc153855f25fa3aa4248850711ba23444ba83539106316a153c1750bda195c15388da846f1a7c11b8cb500450c369ab8507092234a211bc2f101d2284c24e8b3f046e157c5a0837b061a23741a992df1fbe1fcc695435391a2220c7e5430d8a0e0a9e24892fd1d5108de59f81750bda195c46d84912a5a3aa2008c011046e189c55080e91dc22b04aea87c30cf641bc3408657054e157c7768cbb28fa05d4a74812f1aa612447c78f9b1c76239420a8f5c854f03a4560906f0d02195c354897b253e03a434086590a0e4d5c2488fa106a6158211bc011046e189c0748ee1158255dcaea86f70ec21cc436984570cf641bc32b907d0d4e03a434f880328fa000499c885c846f3b84008867b01d241bc3408657061a08dc43b88f11dd908de313907d0cf623c4a6b86a912f64a7c32c88410a0e08dc9ab849101b23e841538560861b23c44fd401181d23b84837868100222b04186855f0d4e21dc7768cbb1bee3174688847512ea233c94f895d0922354c1ba85ba861b195c84083d50d5225f44688fa312ea0c32840c65720fb19641288175092a236a008c65901d23b8483780110c4e03a4770855f0d4e2b0423f906f10ee3bb462e837b0b7705d483e8fa10b7620444b18e3aa0fb125c96f84bd1eba100c4eb9071826e33da837c5ed158100463408ac10cb2195c12881750d52236c4bd8491092a123494f823701b23e842b080111dfd412e2638964a06b18cc217913aa05f05dc0ba8c7e92674ba4755451b83fe24ca012c51b0049407e20a8f6a83fb102c0fe4ee5883a3b92806cfe52b1540261af8c0487530c641d4885887b7122c1ed4fef92ce378474883f0957705dc0ba8aba86ab03d41aa4fe3abce38e21f0c69d09523b7418792c7040a210c23a8edb1296027c1f0435586e60a741aa4fd586fa541a7e8c40312953f2e6c789d718b53f261c484a3083a26ac08687fd05464cb27dfc41515e1086ea5b821a9f5f1f3ca324f93a96e087251ec71314793dd630b913e9ed717b412893e894170df4505407b81de01ea78ac8911e2939464468ca09557095c5554d41912230b2685c89119cd2db633995ed0e6d2d663a48df485db103c231838302764eda074c0e9048a0bb203dc07b02310bb607492fd05d900be24084a70d2a00bc9a049ad911a2e9a176c2ed1db11fee57b8d0a85db03a497e82ec86a73b8423a93dc861b21dc7ba42ed861a3bfa175cc650e9632e2017c35305d61fdc3fd802f089a0bb422a8289021a26b2552c67b2aee115c44f430d861a03a454fd2fd0c4d28864488c928c4f22446aa45fb86ea2882186c0e9061a53a459f430d81d20c34a7480e88b77094432b8fa1091a17ea186c25109323b8434a91e710ce1facaca830c89b722346e043d584ae09445fd43cb87962db41268b588797095c1288bf081d303a431383d50796136c7af8b4089b73a7c34f80231216136c2dd8a8689b71a7c01184db11062a62485c49d0d2a090c0cc882b040a210c23a894b269e219c04f87f71ca2116226dc82b01b2127434a824302da067c1028e9f1086095c5528a9f0916103c7c9847513fa4d3c43383590ed2027c3f593cd08b2242c1c092d6879703a425a862701d20f546a08f6b079619ec26d8fa7911a2dc226dc88d09b53dae6a08ece9daf0b8c1ae89b69a83189c07483d504ae09446a083cb0cf62de26a0c3d5188b094459f4b8584a2095c4418bf88c4f3b640748627170a27647704b8587aa2a86128865990ee3b5a313c0e907aa3b6412b957904ae094425a8bf710f62fea2ddc25715410f561ea85bb111a35022ddc6590d2a03a41ea8657170a0f2c4cc867b1d7a311474f85fd0b763dac7c28627111a351a7c2c88d18153dae2af8aea9d7b22345c54c45970a196472a80e8970b0f54754485d90ba46da2adc9750ab656d232cc3d50ac3223476543d581d20f5432986570cb215841e58f848ac30f5432980e90ac211d497988550dee2e1475e8e9f1ed6311275ec56107aa2e1432980e908ea4bcc42a86f70cae196c75e8fad1ed71d841018846970b21dc5c24c458cae196c43b8c449d7b195c32d952b1f59158675e83d587aa15846364e69911a35ea6dac883188531b64468b2c8ac303a47b583d50ac125664468cfe8c4f04e473482130c4e189446a88d312aa25846da45618d2a2d041e589990cf631b47d3959312b2135c2b04959815222644ba8b35152e23544698959027225544b086270c4a36d62948db50b393e9e74f888d15b53e4e4418ab29eeb22346884f6b87aa3bfa7a8c74b1c990f560748f7507aa3d441e591e70cf63d9c7d38fad09163e4c074888d1ed53eb64468c409f4f22345e44f938d061a544cc85fd111a)) (q (ReplayFast.packedGroup 6 0x15d499b86631f6e173435b46639eae2fac5c18b8f06ba198c5eb8b83171e2d8c3e482e318ad2a1699b866f118e00b47a44a3190da2f9a37cc6f906ae54ec41fc86d10ea2f9a37cc05706ae1be465a8be92a7622045f546f980ae12d437c835700ae54ec41f8bc912ef22045e5483fab2220fc4bb888117d125de084953b25fa25dc4dbc9b711022f4a4dbc6630f9228c44408b7f17161d2c171958f136e2e641ac8fc294632d4c3318b5f16a23d5c76b497791022c7a41fd53b17ce2d845ee8beb17022dcc7ab80a908d24d447db92fd0d0e1da43f58109171a2f54248835d2af623fc4848967279a08acab443d78b0230d2191d09101e6018c9ce91d280af0d5c37c805707ae2ec41918977176212a44ff8a3087af0f5c5aa897707af1be41ab8057064612a427883d686470c8c54b883f12ed240e2e5858e907f20fc191822f152e240c518c8811765240e421866f0406238cae285a90ae24c9430c483f86460f5e4478a96864754fc1918a3116e10c8e440890280af0d5c02b883f07ae0c8c5428a8c87af0d5c02b883f109235fc1eb4a85911220fe41f8b8517cd20fe4818a99111e20fc59d8bb49207223ca9d8bb287a3035408a405780ae0c8c4408056864722145d840578df20d5c02b832315322cec1178481150e1f8c54d432386ae1be4a9d8bb316e6092cac88b6080af015c5e5953b1521015e1e88a9900ae2a3443e8a9680af08bc96e866f090233bc04e94f92b865794191837f16ba240c5da95d511c657143688e8d130a55dc22b8ce900ad240e420866f04062a5c54d8a850d1e4ad417187492b8604bc96e80a525722a6c48195d50b52238c4b087c31526178432e859c96bb2d7479c8bb096bb0d7c1ae8b749677216c4bb8b3a94632ec41258b5e8b8b17144ef49bd8b3e1f647f6465788f60c5a1e8d53b0cad01e6077807886af2a547c18bad196a0cde54a83d117ca2f841ab8bad29d20cda1e8d2fd066f2a545be8be117120d741718bc70e922eb46088b5d03fe11a4054957b11fe26f448484b516de12445f18be510761db4344944f066e217c14887eb07a20cbc5188ba497c72f844408e5517c530465d68f83139e4d1a5cec19f0609236e5c18beb173a2d8cac78bd6829311e451f814905960892439c487080a0e0c7ad83f08df3236c54a88db0df230445e38be1188a2d744398b7d06f627f461f487390e630fa622c8db0df230445f089cf187f21d45f24c1191b62eb65d7888f17c1236e37c88db170a54ec03f8875153515062a085c697272e4c3cb94349727465c3d491be87bf0dcc1ef42178cca085a46dc6f911b62e16a9d8a9696f314f42ec4b5590f22fa259dc87917612aae28f90f0951311fc3ab86f310b128ae93084ed20a51e0e3c1871d14a526665aa8bad027e2e4a4bbc88f10ea2ed246dc6f92a76223c54646f98df24d1a439c89925fa2e2237cc6f910e628ac37c88db0ec625dc43946fd8fca1bf24bbc88116fe1d2c4bb8999151125de4bb857516fe1d2c463899f16be2c7c33488d90f922f4a544c0d320f62a0654080a9150928ae4408bc89333231c4bb48db9332236c54b4999996a21cc46d897790da2fa246dc88110e72f9c439887517d521ce5f38bcb10e62a62463cfb70d1e4d4442182030cde25dc40f899f0a7e577a439d17116c232d45c0889925fa2e3237cc657110a22045d8465797ce223c5d943d787ae2ed45f4888917d50f5e1eb886f10fa2eca1ebcbb110e62f9a1e5c6a7046e03a41eb825715560f2c46d84831b690f5e11b8f15046e3eb44cc85ed01d208dc353895d118e1be434e83d70ca60f7476d87131ece2edc7f2880902ee1ed432b95ab1cd23c443b0499981d208dc4bd46f98d3a0f5c32989990df225ec73489b311a625844468faf1c35231e11b8fad12ba1a9c515894b080608dc074865b151206944fd85ed118e22a489f823701d21a7c7718e689513196c201841b12f6394473485ed14af05d44544a2b81d21a9c4ae8483046e1a7c7d6865b12f617b472881751456069432b8e6912c6185c2f694331ca128ae4ae8a1f88ea3f524bdc88d1c41257611b8f9092b3101c454d0711365195e32b89b28c43188445448db84b6095c61248c782ee05d46414401894621ac52b840090bb1f4c3ec821c8df3210c23d8a891db6106c1ee87390ffa05540868e250df2393a398c731182204ec61f4731826e04e46bc46d38ff21ff469246a7846e357a183d2530fba1cd41de830726251a0624687f30bc5146e28d88ce8caf04dc20a8cf68b7712846e1455f807a4e42259d2a107e3117c24388c6846f224411b43e18822345a11bc88d046e00443138d7f163108de074823707e2004425983e08a37259c75544b39d3e120e50f83e087e3004425a8efe87ab146c467430d90ee3d72153c8771f4508de00884b5168100460088237054e273c186825116750c360088237054e273c59d8011046e0a9c4e795772baa1bdc33d820301d20c343b087330e6222344218de90bda05d434c8e6710c6194424187eb0afe178a186c88d002208dc15389cf163208dca9582a7802208dc4458c45167e03a450981750bda1a0c239849d0d324bf44338ea9097e1fac24884031dd63e6c5158828846f004411b82a709662cec074888d0cae30b46f4830d25fa34d42488d230a0e35ac46e896311a237842918212861b) (q (ReplayFast.packedGroup 6 0xac2078c78513c1039e7478107111e36ec2428d0908be039c65984ad0a3202c40d68e611f7a315412a8975112e233c18d89251a960f7407887eb046605b498f8d8912c6193c719430190f23922083ce8f01ce12b428c80b123ce223c6848cb31c7a117c20b8fbd0be23154332825512ea23444a083f11a9603c4119816d1152580454240e79d1e12b428c80b1035a041c73080e7111e36242568519016236ec0b98d0908be093c97e89631a9638cc1f885f92c02250c7bb8c54820f3a3c25685190162093c11484a3095a1a64518816b10ce1b1436382811d15039e2568f3d095a146405881ad072a0c0421784110912093c10080e70cca20d4796831b25fa041c50d8cc281cf0c041ca84ad0a3202c41278841063a129c4478a2718aa2a1c10184812aee575453e8e3d08ae1bdc3e98ee70f72039a1a0c33110cd0c762088395111e093c6848d4b0966093c1008a272886041a147c4810cf656041474301891212b428c80b10602199463582df1d1d0c061808e8e86370d7c1ad8d0886030c04447957718a90c06447816b18aa1bdcaea42e9927e4a7c28382df911e3dba14bcf53269608f2141c2e306b6247c48289d3060109de31785c0843b2edc14b4153aa560a92058c0b11c46223c6ea41138ae60462058c0b1021f216c79e41079a9634246c488731b7502c64d7810f00ae16c46f9821d2a5630ac33280b105d235fc64886991b3a54ac615847f06f202240838403085635a4232838302260b7c05286d31bbe19cc42c87d90fa602fc189886b088e0ea448c892509ba0c72089c3832a5630ac20182e91afe324408980a50da609dc6ef411386f20c6c089828301b20cecaaf8de6820f02241bc9567020e35a413f898d0fb6054a083c08906f20ba4ab38d9d2a5630ac23f83830812041c16f80a50da6377c3398859017e478c38782dc863b4abc6f342df86f21a6418e8fb91d2d041e6ce84090706119404483792ace34cc6bf8c9109221fac083829106820aac1ec811303e2249c052812f2be1041e204838306f235fc64882dd05aa1c34141872b067615cc6f38107023102c608780570b6202c46f9428d88ca4f0a058c7572ace08741bc8089016210ac13f8152816302241bc87510e7e35fc64886991b3a54ac615866508fe35a49d08383051a029405d80b1062a1b4c6ef86730e360b7c6f38b5728050b7e1c1868702f61fccaaf92af01b2249c495811912a625b42ac85730a52372c31685ef0b79054e16f815305a91c6e037871b0e1a0b62369c46524e61f3ca00428d87060de404487570ea235fc648869902263ee406c955f1bce0cec431421d843a1cfc1748fc9043a1cfc1468d688c1b479c6f3428d88fe0ba43068ddf2a5630ac369828d014a0c246f3460d8ce61eea184d2732a8e1ef2146c7cd0efe0a3210ec4a3043a0c240028a6e86131d447e4421daa5630ac23f8d690c1a029410e873d24e6234c4b084c70f7a372c26b8de6843b128c23f87510eae0c44184821c8c1b11fc30686d28e7b377c339885910ba0ba6174873c8da71a6425183791f720c7418d86d310d518363ab816a8b6326bc6f992fd1be62a6c6f98def19ca1d2469985b1152630ac332897708d255ec48388a5043204bc47f8967124a36745488de7134a377c94084c71ad2372c306842b25292a469578f53152116c66728def1a660d743a484a31cde0a948f38c91185625dc6f384910cca11a444c86872af61a640b58e6711fe241c43386c70ed224244b388a50fd64f3410c822b025e55a46ef867310ba16cc2d8857f0bc216f254dcd7f19212a4e6ce92dd2b8655c40a780a5025e377c6b493a10f9e118c1c1956f2af51c4603b801e821f3a24087888f1c921c4452acd7f19651c46a958c551c92092c34c87111b762a1c71e8db715262a6c7194711aa563154724824b23ce295471e43a988fe0ea20a9c71102a64c3a4e8cefd02d5054e395807b8ae601ea087c057111e392497e8d091a960d6c6bf8cb30912043c62a824b112e10345188dba821f35fc659867b2b864accab8812f1b1238cc3e7810f1b76274448c8925255e0acc71e410fa5ba570c298867b25662ae408789ee828b05140a9801e96a30ff4a1482da854b19ec959957114f9043e07780770cf64acc55c84a3021e10941508515054a513460782da9677181c2c28b6c963f30ac67288991cf52a6e5328d891dfa2a6443187f78fee0cec53884c495331dec0e5831306761f02549c47f0e6e1d4414a4a1b86c2225a4d2c60713490a363ff8195084a286c1fe838f054203fc3ff84a308fe0de42128e6314360a841c8828c9523377c4b18d68950f20445038a859c66258c6c449b7996e36fc4db8d0c94ab11fc724816b0d8a1b1c77e82951b121be47194a319e7a4bf40b5888f1a122e1c6a5835b0126225c39f84131c4a36224dbcf7f12e925de67280a918551eee42e8858843b008452a821c8df316042f287ba86af38bc9a68d8480af0d5c02b86630df1236eafd854911ad150634588410cda1b642a08faa8a934d447db85490ba21ada37cca970df2220454c46f980fe2a6c43a8a968cc70d5c33186f92a7628c237cc8750cc71be402b83570aea4cdc3318cb5179a135c7a446638aea4cdca9d866317922fa45f388c725fa2c7c4db4663aa7625dca9d8575266e2a14331849925fa3d5446d4663aa76) (ReplayFast.packedGroup 6 0x1fcc0bb85f1141a249c49588bf12da18bc2de418591664b1a0b7cd7f030900be01784b502dd0aa631088c882df3cf46bf802f82de039c672802f055210a44a58f86855305bc073830082df0aa40b7802f01ce3244214894b1f150aa60b7802f066a4a6c07381ad01623cf415482b11b3a0ce46f34335805e05bc8fa81ad0162039c2b7847b08560a146ce88751be6144c6f388111bbe1f741e283130e0a03ac0778d18850b06b405882851e7905be01780e702de324423a833525b631ba19ac47518f20d74216837d231a541c2048c8484673cf4078c1ad01e202c20b7c02f065e06b40738841016235a4ae38c2b046636740b78f3c846729945038ddf018e379a0b7c1ad0162128c34c867702de1704433416f8ade55ca017c02f1f0e05bc0178f8a82df21d40b7835506ea08cc017833510822f946df8173081e0e44abe8c5908d2193c71b92530e7e00840648a42872336fc20783751c4e1d2401085fb18b211a44ba89b70cca02a432788d51c7e38dc4aa867324a616144238e770ec21434af685290c0a1574708435590ea00bc0b78335046630fc6a78dbf02e6103c1aa957d18b211a432789631c6d0d56713889918b219ec47281491c6e204426f8e3e84e34d5c4fc95f711ba204c138433582de08cc326887502de08cc20d8389092e11d4017884117ca353c1ae82e30926282c62c84691132389c33b8335119e23fc74e8e370fba494c1de873f2a790cd66a7929f066a141c06c8e3f14020e741d342f59032477a119c32f02df039c792802f81ce08cc0178ce518c62df44e7849d1806258c67e813902de335c24681731022341434a88670fd6103c219416f88f63f52017c233005e0bd41aa847b02de4bf44fa839110a50ea60b9840f0c9d0e461be8a0e86ab00bc4cb802f05ea0d5411943578be229fa1aac49d08f61a64ac6816f10ce1dec4298bb70ec100be17a823301ce32441aa8d33005e03c46ea402f81ce2c7c0738baf1b3a39841ab8de70f0a03d41b9802e86af19ec0b9848d0be2204477986811bbe04bc2bf87dd0b650d560738c91175e0bd46ce81730466210434c83550a26379c0d285f110221a046ef857f1df24c9a1aac0e7175e36740b9848d1baa22646158e610672379c33a8ddf0cba17e4ae1812f1f36075c31288cb129255d4aea43399022258c6ef42f5846611ec7ea82f501ce32445d7823308f603c428983391a66379c61584910a0e23744688e9d0436377a17ac0e71baa039c19c82f518550ce6119847b0cf615ca18dc39d262e068a138c91b1a5d08ce073831b04e2039c119832f175e324409b833901e234ca19cc491082a3bcc19bc5131bcd08ce19780e704e219dc61580c1046509c6073827106030cbc6724271866e039c138831b06020cbc6488dd51b3a199444c848d02e61aec7488d328603039c180431b865e35a2180c32f1baa0bd644c83551a6509c6073827105ea2e5cabb95d50dee1d84abb87332baa1bdc33d82030d32218c7868fe485eb039c13882e98cf612042b94271865e30aa073c88f01ce0c02108c1ff090a117c1c1813707ba1fac98f86bb124e24a431188d1123610e4a3982108473121422f84b705ea2502073c88f01ce388c0788e8f111e039c7118d091a9608e46dd8a552b8e3154125840d07e224fc94f8a690a2638f211cc88f047232cc0738e230cee0ea211cce8f111e34246a5848704722f84127841705d20fc211cc88f1a12352c171831b08be039c71186772b8e3154125823908f60abc20f8e330cc20ce446788ff042a04bca5c92f304e2161a19cc88f04721e2471e8687083e0e2423d80e71c46571c62a824b094634246a582e30636121c94f83d9066908e644780e71c46352c18d8d092b8e3154125848708be3624739888f01ce388c6848d4b0636571c62a8d8923ce38f4343824b09460b8c243893f12824a7c19c88d1047203649a6816d07220d5a10dd2530fba28b42e0821a87b308e406c816d07b10bd60ff82f48da703cc34d856f1c8a51521d4c4a101e608fc0cd819707510bd609b838305e9172e2b7867726c5127e23d833125e6300499643678dc651c20c2c2050cee210428884f101e61a6c2b78f6d2122515421d8651030a172c1b3858e876714441d942a98cee107c15495150b82127a154c47b094e1f6c15445b18f7a229c14645878e7e4b4228ac86b0b82396a1d9caf7074f15bc5008e4509be16c2158c2b10e9e1d5467a833b05ff1f543e042b18cee545455182b10fb61e041d942fd95ee03bc22742f59236234410a8211074e0eac31182fd05ea0bfa289c6950cee2104288856f15ee137c227c0bd26c5100611e890f27990aa63ea840103a64cb428982a902190a1623d8389050a022420f84a3069250ac075801f028a2fb21a4c56f0112109408a834907220f62189ca2d0d3219dca2a85150efe0cc418980bf2816161a200c6770662144c0aa40f18d3203d407843918ade109421e84a30cee0fec2e0957280db138c03643579282234449f8909253e1a642b794550a2a12cc6a2835705c61a1c75186990a22128c33b8841073a0cc42598401089e0e4476244b38cee0cc425945c18e9e1d540aa45b1817a260a2b9c85525e61bdc0b544b3945a21747c943d98ade1a64251867710825154198839d07fa01941d4c0bd04650c7620b86e8846715bc9b141078eaa)))) (q (q (ReplayFast.packedGroup 6 0xe9e0a7809501d10e761ce83c3074e56e42b043c3874e3af47548561139e265c1e543a791223c9a1d1c09507450d865fe836118150e764468d1c81930e746bf80c8830b223457d40c9830a0e9c0648a6311220f0a0c2c3a70192224457883ef030a2bf44438afa87df21dc57f43938f7e0e4a1f5c8fd0d850e9e06483a707b322345cc43a7874e0e7434e80c911220f2c1e1846b077f220c1df43c3911a35aa1dfc88d1b1d0e9e1ce80c9112236347de8e1e873b032418643258d3611cc1d7852f1d75032619284a909e2032419284a92b622cf21c8c88d185903261928d7f01910d4e12b85f502723a740eb840f19b5032619289890191069e14387d6833b22341a940c9864a224474f869d09520dfc78c8edd0192067478b944101a60f2c83a8a811755067678c837f0d3e069ca208a1512c626ba064c30f1e320dfc2548843040a03a4064819d25a651048c885d12bad067634e84a91086081407489cb17de144433c819d0ca2175c1ee4325864a22447b28d54871f1fcc58643258716224435e847b06490e2e24d9488864b0c943538f1a870b1a9c76c435f877e28721abc807000213ec3f98a5a86ab03b4967432786b64022192cec70c4d08d61008173064a08d419483272b110b7e24482de813f081442184a901ae0f74963809f061d047e303811e869f0e0c24593af0a750d266bf86ca868700bc4d742df849e2d92087c2df021d0d0601786ca867310f4a454337801e002c0d54335a09a468c0e1911c813f027c1f742df89ca13ac515410fa0b64142058c063034500be01780b9016212d40588d7f1e7902c60878ba31e7a00bc08780b11dfa0de413f847f25e6214c1c285a10c6a18f43ea8e8110d2219c0b7c71300a902c605881ad005e043c16f952b0746258c3a8816f066a04346db81ad0746069419b8ddf111e38ca0b7c02f06f2043c13f82df016206b423f87510eae0cd40b781a51a721a5419d87c1078629c4222838b07d63b3476882d882df02c40d6816f0c2e0cdc89f85f11c5d05be0178751016206b40b74337835a185c89f85e714fd0cd60b6802f05be02c40d6816f19590b7e087802f12a23cf408789d1005d09de31e864506820ec211ec00121ea207487b4233835a0d5a087c32f021d05860058160821f3cf40879567005d043e79e810f046634cc6ea8335016200bc6ce8def185619940d6842f047a35fc1a7423d9ad230ac09b84650706122c203847f042a299446788d31bbe249448e867310ea28346978df31bce1f0c2c288590ea21d5c19d823d115605b42d585e1115108f664881731e5a3d62119c10f046602c468d8d591b120cd460a825508160d7c0d6802f085e0de48c6423384663a3c6bf93de84670cd408780b1035a10bc208802f0452093c11e82771b7a3a3a0b7c6930eae0cec26b861d0bbe13742c5410f821e05bc6f98d33153635a405881ad275608a4248833518560e8c09b8ef30c1905be19b80b1035a4eac017847f1d1e223c16f84a30d32479c2b98d89196617c443386730cf631240b793e702ca08ca19bc0b1005e11fc747888f05be15cc6c4831d0ce619ec6244277835a059413b90f1296a3052061c58112d63d4a058c02f0172198c058802f06f645d419740b981861d6c05c4335aa5600ba004c50f00110c4e24a87ef1dd50c0609194be85d310f499f4147871e051caa442b38e3e52b2154c68515ea1fd40bb8932850b118c48d9597117d09de0b28c4921e108f665681a5206908ce30b911a833302f429a416f81e608fa073c13703ae0aa4454402f82de00bc0738ba31bdd05be01780e7065e37ba089c511134d02e633b9292805f00bc5d180b881e303d4046811281730cbc017c0b9046600ba05cc02f035a02c40b780e701e2367469980b9005e06b40588c9103321da43b68df30d32144c288856f0aae379c06c868702f61fcc11e829711be377c9758ad30b7e17bc6e5419981ce32440788d9d19ca34cc05c802f035a02c479e808909160d74ae38c2b08d2144c6f3819901b210020ccc56f08f606641898dde833319dc7a989690d3214442b789010aae04540e580a52afe5452078c0b9050a00ba05cc0e71e4a02e4078802e817300bc0d680b102de039c79280e71a6632446728d69005e06b405880b91ad23674ae38c2b03fe0cdc1c184910d0e05ec3f992af124e24ac9d7896d04ed02e68f3802f01ce379c25181ad0162571c61586990a2215bc05c8ddf06921454077856f0a221a6433b88410ef612cc22086510b12113a05cc309014a172a017c02f048a039c69983011ad20ba46ce82b3005e2ebc67280f321220cd46f380b903320ce46ea8677074d0ce66728c2b08d225dc1338665120e229410c89631e890cd6848816d1be634cc3b686850fea3f6c4e089c312024bac7558ddf24a623943698c2b04ce3752180c02f048a039c1748d9d07062ebc2038ce508c60acc6f9848f107600bc699835d05c61db49d28de70d2e0c046ea86772b8e30ac0ff834301b209040cc83a686033394171835d10761d244ea8ce5185625dc0ff944e85d3362c01742b39afe00ba133c4692b5d00be79e92fd01ce0ba4672802f175e0d3c24082671a660acc1718c91175e3674246834f0902099c6ea82010cf6379c34383011ad223940a48ddf09b2412a180c46307060c02174c0e7175e00bc174834e8603) (q (ReplayFast.packedGroup 6 0x124c2ac8c931b3e0e4c1028677043a30b434e83dd01ae0d543fe85c10df2214423180bf03321624af5416ba49e095c12d8c2c81172244446869f072605ec6cf821d185a094c445867f094617ac34c816b10ce1b1436382591ad61be423189ed149617046eb808b0872373425e8ce684b3107c1c4847b1c4a1f6c7cf417b84a6222c2628c9314d2237c975817b0cfe1fccab48a071e3e118a129c21d0996224c43f825904a60cc46bf8c5c89970874265824d0721132e01584c58d3e35fc1c943459332127c1a244bd8cb6156a259c7ef0fe6368a24fc1370276309a249c17712b1087610e849f2afa273c2498384893f0874ae3823709270874247d5c702a5087610e957d1115087610e91f51115121641c87d10bd1119e31a8224846f3c5411b80b888c722346f0444f84160934198443988fe19cc2b943d78cbe0f5a1f0c25507c100de23e803687670ecc5a144338cc23c2a078c37301e1100634295ce87df15d4aac43938c4e3cf213bc44104ed086e1ca821a80230e54008412b82560e4a11bc519046d0f2e0d683ca868f0d1c97943e788ce18c21e2c205184100de10180368787277c43143b78a6e0a6a1d9cac7049a2ac21d3c3a726060bec83f43a7a3de1d4c91743a38f9e38721cec37528710e663a58b58871b0654956437b8e8e38b20c3c56f0785051e0c3814686cf061c00f43659e762cc21b0d24705f2485a1a9c383081216c2193c32706c10cc65fb8259192501a61ca849d129610a4977821b29d201a218dc8b50d850bf67878cf8856320446cf4107876e4782074c29f05b5014e1ca805301d2041ca9680b8820f0cc40748d7d05f903a608380e9043b257476740e9820e0e54029847b070a03a41c49179094e09dc7e980b9154a0f2a074c107070a03a41ca8053043a2a945cb900c843b0f2c97e8ed8820f0e54029810725fa3b82083c21d072a014c34f847b12c6226c33b81070e9e227c18d83310172189c01582b10f02185c8db83652b160694386913f236605cc0ba878f1b710cc61ca8ff100a50c6e4b18bcf056210e2183c88d1fbd041e36286c7020d0bbe24c929c84a30e3402a421d872a0914029421b8192014c10d821d1db108ee0bd94e0843b08ec24e821d049a086c76792ef162908ee10d80b8843b3e9c10dcaa1299a096c128869f256e0e8c11b8c8a80a70044064805304363b6424e846f1d9e258c75b8fa7111a2e9c4088bd28437014c237894500220e74064805304763b844ae85b7043605d41778671093a210c4ae81a51df21a64288958d0efe1dec10e886685df1274248882913e23baa11dc0c9002216dc0d28053043605d42f6869f12c63dd210dc957167e258c2db869f0c2e06942f6913f02ee068e4468c8680a7222c02980b99122132a029c05304ba0bf2029c88b0c4e032405c847b002216dc1ce823b09220c1c1c484a303460dfc20e821b0ce6494c3ee83c5034e014c1de82ad26920fe4066815506621cd44e6944a8437107425183890b6e1a7c5e786171e66512c10d82ef02da3c249ad8f8d29720b1415683f90fd605547a787390e6a3afc5e942ef883a467c89f8ee5055a0adc15c917b204e46cc0138367137d086e20e85b702ea44fc784935b03520b0ca5c41a3860e11ec0d18b5d0796086c34f830703462d741e586770bda128c23d88410b6e185c1778f3328964bcc2e0874f06362192183c9630b6e069434f8bcf0c2e44fc0ba817b11222e7a177c5b70d3e2f3c30b8a15227e05d45ae423b819200aa0d1c4a3071211ec2db869f142a3cac339925328961cd456b82ef215e004c00c81a304760cc42e08ec107ce0c1a11dc389083a0fea05cc47b00220324101867b00565754abb87db0faa02e4251944b297a1cd411d8365076a127a05cc5b70d3e258c30b8bcf034a44fc0ba80b885fb08dc78a40b982f63fac4498b9e80572234510401180560e9c0648011159a093412880b907de2b34128824d017210a40a7894b054d02e65ed8b5b0172273c560401181920e9c01582fd1d3e0dec8ba80108173221c5ee401180220d4c0088e9f06f64df41d94011895a02e428c8011111a2f6a05cce9f2a5602e41e58bc485fb0e7406483a700560bf41cc8519095a00445ed8b7b10f622644438bdf16b6273c5ee43efab62127443843b3910e285a1ccd5b915810bf61d3802b05fa284a1a9c8831c810bf64bd867713762b02015c3a70056146407491f51dfe1464adc80e880570bf41d383532b6212746af95b1093a00ac770435398da100477f42fd87de0e9c07484332afa0bf4126825101d23b6434a846b03390bf61d383ef08660e74237849106a603a42b785110d263b84420867705fa0eca1a9c69301d255f424e846b23ce3b3c1cc88290bea0d4a1ccc84307310d4e441819d09b604e4341891102e6237446f8f9b11a22334201835306f612f221cc5fd1db110ce1d38eff01d2100634a846b16810fbe1d380c907dd02060408710805715bc288802b0cee0ecc07780bd0a650fbe72886590d2a11ac59f43c38cf203049b143a7819229ac4468a21167a22441d3415988f613140ac43a78c4e1a7c4d789631bc219542f983a7185a09341f78f151b6e10044ba83c31a15100634188d112fa281435443ef8d3e26bc289862687873bf454c87f71f650e1e3e285830fda0e1c3d943b38d26210433b85130765) (ReplayFast.packedGroup 6 0x9363e58e82848f091c78188c524ae208494542478f8625cc462927d105a496211bc68b0c163eaa111d1b904464702118d19304472074000410f821e13bc2748a2a843700446e5801110f238420bdc03713f605ec008832f029d05ee345866f2a2d053e04d80b78cde00dca8c89fa806f02dc01b9067029e02dcae4817b0345053e0a780b68333363c074c8751b25037e4428222816f037c01b80b708e6126495484bf03da555a05cc82324f902de06f866f016e054430886b30c7e16b205bc0b901be00dc07180b702f1038e4428198816f4b74aea95772b0a08c4ae181432baa4b7407182a514f602dc30a935928ee07ac07440e3abaa55dc37b95c302865794071836b00fa0a7c16b82d9130a3bc427c86b682f305e443a88791be905e60bc8df881f321e465d40df806e026c23992da81734bf401b409b8022026c58b403781f2572401b80b9118e037c4368afe81bf02e407c95c9006e2bf414c80de817302e410d422390f2364a10dc0f92b9200dc578887915fd02e605c8885017203e401b95c9110235aa05cc0f92b9202e401b8d6d111e363a0d1c011168905ee0088885162d03e601b80f9034600dc01d817b110a56e404f40f9802203e20bdc011006e03e601d814f1689028e0088ac510222c1a01dc01115f100de07c8885006e03e40bd803b01460bdc44a821a814700dc0bd94ef05ee16dc07c803b0966201c0518395109216443f287d105ee088c78c924084470bdc1bf403b807623ea0bdc0bf01f105e64478e4c8147028c01b40f981f205ec01b8223002e56fc0bc422381f200dc05182a502f103e601b817b05ee2c6c7de80f9163905ee0088037168a3ef45a3817b10f22c5a0bdd5e5134100de01b888502f508763f7838e843721b46f241a3802221b45a3419d9102324a0ccc881031721b46fb41858e8e1d14670417b82f600dc0c288c710da22045a54185806e220458c417b806e02fe0088881168500de01b80bf02f3223c5a4415380222ba205fc03702a621e4ae18481132221042568395040605e4aea9577017202fa0bcc4810da2223c5a54153806e026e008888f168500de01b829902a500de04d803702a605e42398ac916922bb4100890d161627149838adc82f30e5406f4153806e05360088395065d00de01b8299013d00de04d809f006e21d46fa4037aae24b74abb8395046252f4a3695d510b60a94ac280e3006e27bc25540f990ea2c6204dc09b01f2054c0a680110532392a0a6d2e70cf251f40a182230b6e080c420814d02d700445a3415388e61274a4640f99636004404d86790b6e080c420848101f237ccab889912b86050c0088df3029b1444346856d0ca2240c12340f9915e027a04dc0f9013603e41ca812301bf570c0a195e52baa19ec1119509130a297c06f412380220cba07ccb1b013e0e54ab880b91bca376c01d84c71ba102e6ab895d52aee1bdc33d82030d1e5714ac2928f0fce0a043db853f1dd1027e0088b16813700445a688c71689022e42087fa80d304ec09b8c4e80a74b040004011813e02e40458011013601a4adc805281932cd414b8b0881370044237809b213a0322008c09b0022061204dc09b0173004477f40a38172050c42780a3002629d205cc93702f2111423e821f03164a5a051c69b029a050c42780f9014500ae202802a8137026c04fc0111679026e1ca80110136022c23a8e9f013d026e24e86b9093a022c13b8475108602e40a9816b0cf65754abb929725ba048c22c87351d4a026a0b5c0110d3e22341d9415388ea004434f890d139e008a089c475073502e604580110172273cac940b9811600444dd8673017227ec8f38011111a031e59a8a65161102e6008888d0df22cd2045c011168100ae22e8fe88023022c015801101720efc18689cf23ea0f641e5846b0d2a05aa05cc02b23ea02e477083851db211d4abe86771faa0a9c42a80c708ca275c09b87c30706101c98240b980560df44fe802b06fa127497c91f50172044c767819d0d2a0c1c4eb88670706101c46787eb124a16d459f86fb061e3aa40b683da802300441ba815282d722346c3415385de0042089cee123ce02e2063cfa110f63f7205cc88301162842015c627112200ac045888d02f62a7c008402b811629b48f3815302d60664089802b0d06031c05c888d0bfa35045ca9188818f06640a9816b011629b48f38843111a35048c48a65018e118a089c69f135e054c0458a6d07ba044c3aa874f067506660a9869f2b8e26ba0b5c08b14da1a7c4d795c7111a35040b58b77089d054e0458a6d23ce1a5434f89af046e2ddc0cc8153111a35048c48a6508c619cc2c28b3b079221543e9834713ed066601582370d3e26bc1268153072102fe255830081171a7c04580bf072653a4770417b912235aa06bc6f917a502fe97e808b911a02fc10e82a701ae3b6410d830d0116196c7658d23096a196205fc08b017e287c04580d704360874767819d1d520efc32d8d231f0102fe06b821b0116087405f83bf04a60f6205fc0d7011608742db81990906095c0bd89d7026e02fc46988cd203e068a0bdcfa702f626b212bc199162a094e4cb83ca83333b3c183819d017f095c32d80be82f7093450340d7a3ea022e4468891011502fe2f684928117094c045821b1116087433f869f176235ac6168d350bda0f2c32d8d271a46))) (q (ReplayFast.packedGroup 6 0xcf45ff8c05069a302403f8881180d0d3643a8c04867b223c602402b82e6093c0158d37127e18a49f5433589223baa192c2eb1a1e21b468842eb90ea2204689428986e20df40a982eb06fa0dc4576837d06e201fc1448aee85fb14442b6868d05f90a2643a828885fb39142ab42f78ada0c7a175c88105110b863628fce852704dc4b1802e85130dc41be8aea84d30bf4134874906f509a67a88e2a8487319c63087471945087e1758ca083532b5445c851508721d24297419b82ea05dc6434197a6d63b4c72f81b11df1049e3da940e81ef010c19e84530882008439f83190ac503860b5887d0a5d02fe05f81a30a5e21d44e7816a819714bc43a816a803b126c27882f7003a2764062c0bf034502d688991950386410a00ec4b513f600dc07b9487169e00740cb8473064a1a6c50c80e1043d007607b84b513f600dc24d8473003a0d3406284670485007624d8473097e126ca6f8473093603dc00e80b5096a27ec01b80cb00ae091417b91ff072e280c02d947d034629d46fd86530a66054c09384fb09160b842f383e7084e00ea0cbc0f7096a27ec01b849b08e60d341d7947914b2090a00ec225003a18d476e40f78936537c25a89fb006e065c0cd920f096a27ec01b8197033609a402b82f714060a4c07b960514ea4fc40d44233866a08cc81581c5202108ce0e481cf21f106a630b82330352106c1e4853b0fca417c0e1912a81ef066c17b80f70512048a00ec21f044a4ca400e40e189363aec07082428793185c119853b1481049e24d847304060f2475d8243024e038422c863b28f90f2624d84730c6a190c721947c839b07343c987990f564a121c8c4e9291d0a566328cff1022341a12dc389092e106c4008eb0805f120c0178c7b052a363c12d82231ad5096e14a8d8f04b62e641c88c17091e05ea1c8c02f18f6120c12d8b99052a363c33683911372361a1c8c20b04b62e642db825915f5096e1c88d81005e31ec2fc84170792361c12d8487182e118443c960113263642243c2951b1e00bc63d848309023ef41358d910f5e356a12dc2951b1e00bc63d8255182e3ef412d43c9882e0e446c085f9095a0a546c7802f18f60f2412a8c1713aa2bea1e4c1ad005e31ec0cf842f1b020a546c7848319aa18246b983c9182e131c6bd95c715f50f260d6820b27ed0e4657d8483005e31ec1c892bd1af50e460178c7b0906497468e848707222e6434882951b1e105c33688790d6636446ab84a913fe305c66682550ec90a5614a8afa872300bc63d889509050cee7b68258852b00bc63d886d1afe3642017c391182e00bc1248b99049635ac8fa8afa84af161433688410d16201439b8b3b0ca21ccc1e4833b052a1c54774402f95f600bc12b8d6a805f00bc2418afb0a7e3644a9d886d1b1d14fe24185750d1e01fc4cf8f631b1e19a43b1897f0dfa3602017c53f005e363a29fc4832a762bea017cafb196a21b46c84011802200ba02bc01100ad14ee0088e348a6f0044744453380222c1a297c011168514a60088e468a2b0044595451380221802287c0110ad1143600885668a0f00446d444fb80222cca26dc0111949132e0088bd0898b004464c44bd802232ca249c0111589120e0088d8888c700445f2444f80222ef221cc01115b1101e0088c02880b004461b43dd80222aba1edc01115290f660088d3e87ab004471143cb8022383a1dfc0111c910ece0088e4a872700447064151802238420a3c011164502be2f08cdc81034e040a881470c2202bc0c8808103e50e460088d890cde547457d438f8c0625c2111c205060a57ec2a088d680a7014c111404d935e01341a14385823a47b21b5c88516310d56616824f17ed0c0634783010d6d0d1e442888f18b50d0e07181788203026408093ec8683005c127825517f10cc600b8b1a8647173c848431f8cd655ca186c6910aea0c8c35a43018c3219a435a42c1882a039a00bc011002e373c6f881090532378c2638dd8804b1f7c1c4841d050e069c1e0845b1d59005e012801106022ecc6f8857b1bd60b043078de3063e32540ba83311bb20d0400b8c2f252209249e08efb061a44f200bc0111be215ec00b434180220c045d98deb058237c43078de3063e32541988dd90af60d0400b8c2e8683092409c90f31daa0c32198c0111be205e4197c68f1ec50c7e6bf8178861b198434383d50a46084a160c0111f2a37c2016c5f919b900960088df10af6244a00bc0111be22c6c337830d002237c458d866f005a37ac30a860f1766005c04682c0802f00446f18017192a1a1c6f88201054a28ec6b68cbf0fca376409d91271dea0092160c0111be219bc016860f0c2a1364008812f002e32546f58bb302ea378c3438df1163608043378149278235b465f87e5082a459478e915d058203046ec80258cba0092160d01d22ca046c83982c12296148c4f382b5229d0286348931101420c7a00bc011002e37c2109c24904250c360088df10af64d82183c6f120650c0600889e51be10bbe23088bb14650b5e2a68774854f059455542a58cde28fa14fc01106810a5e2448cae850300441a1427790f2317212dc8791b210966447825304b2221472042598022094c4428e47110a096443c825318b6096c6bf8e4c84b732e412586f92a1e38e212cc88f04af094c4428d8e84a70044a9d802e849b093463b87c918f9) (q (ReplayFast.packedGroup 6 0x180c1828b190c222a5c12a8d57156101be2978611152e0024563802b1692180c1828b19082e27ec2f0869100de2c242508a35156221e45a588670cae1fac017808b81ce187c454406f8a5e180c4fd802b16920024563806f15623ef43d78b4a80df14bc3088a9700122b1c0158b490c060c1458c84170cda21e45a58a0912c62b6c108802e80570dac037802f0f9600ac54b8009158e0074558813708da199c29795fb11ae016c0b688490d22022c5848d2f10da2464490891d1696249445289b5269e3edc5268219109a1c4c3f580a5263e122c575833f2a5a2b6c56a82fb0cd61acc2e886a526420832045c06f005e1f2c0158a9700122b1c00e8ab1026e126c29795fb10da2d2c7db83e9097e11c456d8a37019101bea6681ca80570024563849b005656c4017402b8a5e002456394ef161222844fd801d15620d4c44a8b34801314bc0158a9700de022c0158a970a5e01bc00480c71692036c3358669165a030c59a40c7818e27ec0158a9700de56dc23a941502262b6c0938ea515d5049e037852f00fe2d2c41d802b152e56dc58487f500120804204834e822701bc0159307152d036e33380c713f61a1c0158a970a5e0024100886d16961a3c35985e10c222cd409f85810612121428e80c985322cb2063c02b152e14bc345860b0d660024297866900de00ac54b823716922cd43358b2d0187563c9838ada81172ac44638037169627ec11b80c280df2c64064806f13f62c640158a9700120e54114852f02f62ac49bb88851692479c12b80c680df14bc3478b1900562a5c0048229006e2ac49bb88850df22d2459a866d0eb100ae0158b4906d601bc4fd81750d0e0024297808b1696231c7db8ab10fd60924057c5f10581022e01580c280df00ac5a4852f00de2c640458ab1118e072a045c08b161205cc246806f163200ac5a480090a5e092433381370d7650dc3f586891f6e2d2a045c02b1692479c0e5406f878600ae0d68009072a14bc0378b19049e1044089808b01b610bc301802b054d022e0898b0902e600241c180af00de2c64208824f091211740d68201045227ec0d2954105be022c77d88dd08fe0a1456d4113801202bc0378b190822093c24481131de627ea089c06f163221e48f38b4a81b714bc336956080571204004806f16321044127848908ba14bc06d8b35027617e443c8b4b0fc61b442788aeb16123e6c01583830c5208d206dc06f16320324240808b13f614bc0378b1900121f8caea86d10e6e2bac3e98b090056089c89a408b80de2c64004852f2a82237c49492af10f22c243688b4a80df01bc4fd8009011617c420a852f00fe2d2c24a81ad045202bc779811304922c2440381a51562355c11d40af825e04dcae18ab0811714bc03f8b4b08ea2cd4154839b161101be297866d035a00241ca868b00de0924045406f8a5e1a2c33681ad00120e54037808b95621b64871853d011501be004852f00fe2d2ca7a8b090a76125c20a84650a5e06fc3368475072a1644470864f251e56141c0816d00de10841fd40098a5e00bc0938b4b0d12125400480db163204cc5848311169206fc3ee80af166a2ac440889fb046e2a5c09c802c815f14bc00481331612036c58c81bf005e1f7459a881113f61a2c33681271696125434492b32552207c54b812f015d04ce06d8b1901bb255c01740db824e032643c8b4a801300bc114852f001212b412784828013049c5a5852f163200240df80c280132c6429780090d16049c5a5886d169221043368fab0db2182c54b82491562080c99240c390da2d22004c127169627ec3f787c3092a1a24017822912ae2c24a0a880706222d243ee8b35019210044b492eb12da25244e1838710be002454b81a50492103c5588f4b22bd002601789571612049c5a586891076080429789db2b9256c455884990cc22bac95d80c301b603743b8876f027a04cc26480088623049c0e5c86d1695049e01782290a5e121c0e5840706222c647db8957024d0c4629784ad07cd072e01781cb152e56e458c83c30a5e00bc0e58a972b722c6424495c91562121c336847b0fc64bcc3ee87d50da22cd45848811081a27ec305822715b63c6444b8458844f36dc53841cb890e00bc2978453156219bc46384791632105c278888516921f8cabb87dd0faa1b445758b35161217e440881cb13f6237c94f88cd127e075c0ec83f1025e019c56d822706220c54538871725d913c6297817316121b441e1445388a613c40b991e7161113c6229802f09e214bc1a6853ba1c62cd2229c487005e27ec2298b091022533459a8b190fba0f0a229c453005d121e017848709e3533458c44878a5e00bc23383c287cf0f9c241d3772b922a5a233c66d1f4911664b88b2c88a714bc2518657169253341b544078a5e101c58c88c72b722ac454b824911b62b1a203c52f095a0f9c54b95c916ee4dda1f3c52f04aa093c5588ac708f2264415292c7072e0c3a0e5c3e7163229a44fd852f03960f0e4428b48839719bc34795d51b6e072c1e185d310c50f9e53489fb0a5e01fc46395b916922ac454b846d02e6103c3278b3513ea083c33485850c061f7c59285af0bfe04bc961434980220c8e25a8348861b0f9c191830c87cf0044ad243c9911e55b21d7c8e32b8a15ec30c43238aea0c8c35b437b88c20954b00434d84aa11847dd433d880e) (ReplayFast.packedGroup 6 0x1f2c3e78e3882672204099432fa46e1e2c91c43278cda0042191c24914ad0c5e4368caa862b19ac28886cc84af210412b43118e0e1daa157c009055e222443e8b4c861717e470242fb868a127c60640db805e04dc06d42ed8f361e3c83142af963621bc58e41418cd20502154c8852b790a7e004888f10ea2c72142cb2710da2ca20acc25505dd027e0a887f10a0d027604e8323002202762db8159013e223c04e415982460a7c154801102b20a14152c88f00110566154815912160a7a0acc29f05520a946db815885530d2406242a791020022152c7571a910a7e06584b5053d063e43a800881c322840c7860b01c10a5661e88751871063e14a818f0d6d0a5645080e19eda027c5bb8f6d01c10a4e3aa86a0850b35fc04f42838692027a13bc41d0d7d095e421834284830c341c9420184022fc412a8c8a81cb18dc072423b8cda2a2210cd143043240aa11ac4df09b2186210cc1b121f108560ba8dec84230d5412a8249192508061278200841b54ec1a1420184923092061c0c31c6107f644080ae8227223c08941cb8c7219020c3c259197d05e60dd951282ef182c098cc2d027e3142093cba3001102be1ea80af2a760022064c4151de502be7148e990192375c05784b50011039e36b8eaa815f0f540648dd7118e31047db87eb00fe38a4073805719420924093802f149a233c49285b51b62479c710868702ea02ba093c0e700ae0f540648dd7118e3104650824900fe38a423680090aea267c4ab86691b620ea470d40c98012039c02b83d5024e178406481771c36180c710841702f232840988fa882f321e46bf8e2a82ef032443c8e2b01ce015c51988cf253e05dc71095411afe32820bbc0c901ce015c230825510f238ac6bf91e719420ea46d840c990f238ac09380e700ae31040648e21110a0f54a9f866f0d1e38a45cb84f30b8a218a093c17907aa238c0934131910a0a4c71440e7830e039c0e58e2881cf0f5407380091bae05dc01795c90262030c710860b11c605e20c3c3d501ce00246eb8177005e072c714866d055e030c0c341cb81ce22146eb40e782ee039c0174177872a05dc6eb91f5001105de1ea800902ee3104337813f030f4f6c710417990f238aa0bbc20b07aa09643058885284638a209ec46114f104c66eb8db1026200bc09e84bb0676002209ec8851c520f5444a8ca110f2281c71582571c4104c66eb8963024f221471440ed8aea0022073c00907aa56e4715886d2a7638a206bc1390639030e061953b0186049ca9d80e701ae0cbc44284c71c51039ea9d80ec81af061c09880d701922d7a06bc13d026208a42db824b08c2035c0bb8bd30be2105c0ba954105be04dc44288df06b200bc71c88cd1252228c32b846703b2128c25387c300ce36cc6a387f306b607f441b82950522039a0bbc24b10ae1be409c8ba7005e128c32b820081af1184125831d17a6035c42b85e50cc200bc5d382150946234c32b896107ae2f9a098c13d030e16dc0d682590262279470088571b56128c32b95ba827b05dc6bf813d095a2214a9d817882ef04f4442953b197100ae09e818700562dc46538bf70be20d3443c8255146604e40cd8cbb0df2234c251802f12c2195c1eb8cb88057072c106802b069a21e40b68177061e16ec49d420d96aa015c2bc95c5040322145f341cb90f235fc71d4187841604fe0648130827b004425e85291afe04ce43683be8263030c2ba813101865714099802f01f209da099c5b7072a04cc12c8b5e826704c4ae3848f00ad04c6061888517ce316c0988e3910f239347ce86151c26131c0c38e288263316c30895a081f3572404a805681930024061802b035a16dc25680090192289c0d2819b08161fcc0988bf701f22394017842f22be2edc40385a919724f1c3e5915c81f306b42db888519720ebc07c4131849e0c745038811025e00bc152834712c6312a064c02b001256440644127895a0d0a089c885197103b64428e3881932fdc18e85f1082e21e462e84a3068e195c06480db805e04ec62540c98cd2128c3478843049e05d42448805062e27fc4338edf08b610fc3f582df0bc60c9c2bf86510a9e0f7a015c0091b1600240648d7f0056289c13b840b001206b46bf85f101b621e471d40db8fe600242db8d7f100e12b4472842f1aae4952064c8851afe21e472640c3802214da015c02b00222214294402b9b16497443c8a27110a35fc62e8d531c9a19bca9f92dd1a22029422f828305da00bc0a480ed00c65022004c09d018e2d2c2978009158e00ac5a485b7060a030a063c02b16920024563852f1f7a2ac42548657005e02742db8305163201bc59a86f906a60954063409d8a5e00ac5a48009158e02741118b18813b002456389fb033e2c24297802b169219b40378b3510821a4410284ad01b62a5c2fc80c915621294af28fbd25ba2d2c3f8811302622f6404e8f1906fe171c32885d72469044e0158b490a5e19b44fd8009158e036c54b80c9156257944208691078a0902073c71f1981032623080c900de2cd40048ac704aa193c43c816d061e2d2a06dc009158e14bc0158b490cda26e2064c009158e14bc2068417018f2c24a778a96818721e458c406f80de14bc0158b490cda00241858ac680df14bc0048ac70d2218443018a9713f6030c037816d02ee39b458440c38a5e0024563802b1692))))) (q (q (q (ReplayFast.packedGroup 6 0x17347db42ef83ae0aa40388263029e086c64f8e171aee381423689570752018210dc1d7055201c4467929f10da35d464e8957043508f611e953683af0aa446988cd028e1a4417783050d6a1adc33485e1028e57ec0b6829104c6053c30c819f0ba20184000840f0fe2075c09c8e04860b051c2a388d685df235cafd854905cb4d4414889790601054e4408bbe80e30b94469891d119a051c1488263029e0c74177807f037e01c43e1833b060a01840a994ed081234bca528bba8677051c46988cd05ca0c74177807f00e20a4419d8875177d0cee172814711a6233418e82ef00fe01c45ce94ed119e4a7c74a88751c0d0c7617288d3119a051c1488263029e199c4408bbf1c0e10542f88f4314ae05b4afd8c9a85df051c1488263029e2f0470485f11e8605b40ba95fb19390b960a38263029e1194469891d05220b9403083830812299418e82ef1a5e0eac5dc812f0c06161497f42ef828e098c0a78a6505dd0c76030829104c6053c02b8d2f05df1f0c3e581bf21c6380a172c1470d160e541488263056a02040b282e51ec6015c20a842121e10b968f382c5831e2ca215ad0e3028d0aa60a3829103210a5679490fa8523051c14890e3046e182c4508965052a018415484292b720ad47da80010fe254da15ac4c32b9a0b144c342a9852222844b281470c1608dc87187e51e5246e4419842d23490a5624b8423121a255c0ca843d0fca07e41fb82bf130d0a4614895b7052a01c411ec23d2a090a560a3829108462434af78fb685230a440a38263029e018414a953500fe0ad453282a8856b01fc131814f12ca0a3c1a982a99c0222047014295852201840a38263029e068c4b28305112a0a3c1a9823d1c010a461548965052235cc15a95b705290ad66b882a918ea25940a3806103462044a9a8d6e8553051c24d83052b620a866b98295910235d2148c9572b72068a0a3c14700220efc1e5424184820e4a147c9fb061a381a141d0e300e1098e141826316490a0eac8812704c7098c440833b0795098eac88263047a031c4638b0e84c75644063828304c60dba141c8752b222ca211ec8752b35031e447823d10f2031c594426b882e0bba11ed5bb047a21e41ce95c51c2908f62ba839c84373a9c03041918532015a05cc191104a203c05c419183224a2c40c927a8323205c4179282831306244078823226106268978817226d05468718e08827f438c70340d79a7a373c07a8b26810304bc95482e480e304fc6e882a91c1602045e18071029e04fc6e881050312035c64f8151032226c46ff92bd165106460c88d770312054406b8c9f0be2234c46683e107a605b47388060832306240a8866d08c211ec4b188551c0a1f0c3308ec31e61062609b81390311035e442831d01ae385c09b81899c0a258c6bb413f80e2053c7058081178617c40828151027e35dc09b8465082a062464f81751de63d0c96184351196385c48d93f9037d04fe082895703450416040815112ca2ca42ba945f020a1ada040c0810312259409f418982a20c14a9b413f834656dca9b408187923852038c20b1c1601c44b2801d16523744186813e80e3068c0388dd108e60e6a038c2a91c160544240826b193e01c40c48bc280e30544240826b12ca12b43378e0b006e01c49598081084a022496e95c3051e35dc70281910a62104c3e782a116a246920c4cf73063902060408036830737341868b0e82f748341d38183245d05e68368ff3036e41aa0b5cc8f049230a20a7d543184610140a78c3b00fe0a520a7c881187103c63ff87cd0c1606542a2817880e354fc0a7406180e201846d64071960654ec2834061910236aa01dc061057a00ec07882bb00e206240b582b50236046404c801f0bb6043c21686b7043505ae038816b085605ea0b5c6b7004501c601d84d700e1027e1278255153901c615d82bd021e1c741f28061261e09140b6829107ca00ec07880610e3a4c3c268809f0baa177474d82bd261601c45e1816b084e3744a4b8e05069a1ac461e416b978610bc6bb92a9187a04dc11e407189a2027c0388c8124be2374468816b084e21e46ca416b974210bc9548c1f05061aba04fc403013a027c0b542838cda19a46d2874d1b5905ae4b284c502a2113c2838689198a4d5a078c3e525fa478a01dc3e523c64bf435b88b707ca478c1f280f113f6049c01d816b006e069443e801d05050cee00881468347201c0008153949e1fbc3f98dae80470024440803b0136008c1ee81a3024e032c34a846b0a2a054c19d843882a7026ca1080ca8147048c04d403b8196026c01d812308063da404d403b813627ec01183af02a600ec062896309f6255c051415393f6031401183dd075e124c04d8475140e14cc486815315c60f6a011c3af095e008c093887502d61274ad8812282a7054c14492e4877f220409343af8726026a1cec88f024d0e4e1c9842702450e4e24d82a72726068a19dc89925fa054a114c33b005d07ce30581f2829b4b8469740bf845206b405f8022824f0e4c0a6802f024e0e4e1408008870f10540174375a2221e74889417daa0a3852041c08302f903d62ba849906ea130421f84c301ea3b241ce438190ea220465e436b849a09243e587cf18990d6e87481b7202901a609b813b00d221b46264355836e40421a7c165036648521a2c6c91e5d0cfea5d91d68677) (q (ReplayFast.packedGroup 6 0x87688091df00ca205c8eb4065874e40c427e83a923be0fcc2e692d500be01943788345217647348ec885b04e2087414d854523b50ea61d39031013a520c8a384fd07520af48e6802906c645da1d4d03114463d1c8e882d5037a22dc30585c3062a015a1d3c09d1182182c7a38a230b860c5402b9483228e0b4ca48439dab2202721c9c2990139032612480c887231c542aa84e1071f32c408a438b849222621c1d52301390d7e7b09318869b008c182c305194e0d7c26d807f06990c5e6538317111e323218bc317194e136c03f835f910232a21a6c87519550c5e18b825319510cfe38a953084a30554128416f8f6a05ba19dc33b1622369c00e433b803a5714197c57100450c9e617888118590c762b889e2862311c4486430d948e4b52185c25b00110c16646888f194d06ee0dd951883c307845fa42fb947a21a2177c66d06850b968d985b92281084e1098ac2858b1adc04e42b589c61c92154c4e30a250a86271850e852b138c286429389c6134a148c4e3099d00b6276802c851f13bc016428589d600b2141c5f700590a062ff802c84e313a4016426b89ce00b2131c5ef0059097627a802c84b71c8c016424384aa09aa120d1f1067d06a639f81a8827b095409e415b84920ea2050c15b0141086e12a821a847b00a41c8404f809e0c4211cc6570189089e05f9514843f25c404e421d809e0c4447b899d06661c1c39687788437102c11c4161802a058210ac4e5005905361248137091a05cc0a6861f04e1053620a814d1152204c35d40ada5e602b44284213955a092c58941d7956a092c58e409d813a049a0e6c243043d068e08c801c830707343c9832f0f261e443ce923a82fb1c3c0b6c2d709c1054e20b8fbe82a3080c102809f813e2af41248aa6829f27ac1ab41478f5a1e5490e410f821e142c0164141911e21d410a8c96827f1574016413382661ea43d39216826749143d69218820b324c0ba8de88187030c6f040df992637a42188ef281af415c8d681c32249032e05a80cb0f16463c81e81c32219032e8cb904503864452063c79d0f3e463a03bc077272d0316008801c817f0c9c336801c8147016429e814109c1027600e82810246027424e8f550039027600e8011026621d41d9409b835a0bea045c1370272332a040d11f234a070c827406188da0182038c21d13f501a603480de80df33ac5454023898e00b200ec09b003a125c051841b004611e425f401d818a032c011867b0a66028c04d801d2566258c7af849307b613ec4fd80bf10210186327881b0a363cc2016c02d018e5534063802d2a8a01bc6e8868f0cda01844b2856b1f821ad2030c263029e031c01680711b8a1994aa2806112c6358404585e10c22180c5d48dc9082a295c0c18c8880c3031c0168dc700c202046b04061818e00b40388dc52a8a19b40378dd104c6053c23387d50cae11ec25384a309524bcc6968061191220446e48dcd1132089c66f408b818e00b4aa2806f11c63742040c0c7005a01bc6e88263029e299437c806123ce3722038c0c7005a55140378da71ba101be06395c1005b01bc016824112c901be0168965096a01bc016896500e20b940824071805a2594111952480df01bc016809d12c901be01689650446126c34b95fd00de17447db8285061a05f2037d523005a2594111882b117a0a12016c147005a235c040806f0a8e4cda037c147010219a401682230d2201c41488263029e01bc351808b1dde04bc06b81510a2204fa0a8c843047904fe24d82050b3e0d7a06bc13f01ae2bca09fc263029e01c40458eef052204dc0a9408b828e00b4348806f0d461784111828f2bf605b41488263029e2f0409f8d75082a022c3f587ef1f6e385a09fc38b005901be0a3802d0446126c038829104c6053c02b806f1bfa19944ba89b319e23acc6ba406f8102035c440806e81af12d40164081805a01c4131814f01020aa43a68b21061a3802040c081028e00b4111849b00e20a44131814f1782380c74e8eb319e102060a3802d04460a4413187e50102059414a402d805a051c03f82c502a200b2064c137019100b6154807104c6053c0168a4d136619946fe934d1c06105409b813f028e031c06b8491071e3bcc704402d85422e8c0d1813f028e0a440eb807f151e2ca424a8689028e06fc3ea88b900e2098c0a7821b02723a741098313005a0184141825d0526096c6764283a5be098c1bb8aa8843721d470041d783460a445478263029e01c4593874d1641068e4ab94cd056a068a09fc29116d601c4131814f127a32745268c7529da533464f4071828e04fc03f8071044653c2038c147027e06fc3e1807f11a62584467929f0522098c0a7807112c6075c5e18e05061604e4330859d0c4a4d5c14141d780e2233c94f829110ea255c0308ea7177d01c60a3813f00fe01c46bb8875005d0546a9d8146827f075c15488cf253e0bbc10d81511102326c467929f05520bbc10d81d702a222040a392fd1a76353409f4151828e327497e8d3d1a9a0542141c95700c1086e10d82ef0506051a177c1d7055201c446988cd05de12741828d751c0611bc4ab85f9097e0184201831c860b0c1417781d72a360cec4408e008677098c0a7846d0552234c4b08147027217e41d483d700c215d48f389fa863b098c0a78c9d1c0605cca6e4305828e0a4435b861905de) (ReplayFast.packedGroup 6 0xe2cac88c28812b0dcc04e80e30aea004c207837d082e348404e891306fa367c04e9337020e307404a8d42820f0df41bc8cd3074e31fc009809d0492226414c8d9681c7027407181110562558a071c09d070615d407182b10896112404880e308760e2420182b10896112416b809d09be04f41bc81150dda1bac74940e38806038c77285dd2659038e8f383890026105c201837d013a0a8c15682b901c6005c23d83bd07760434420881b10624bd439a8107128e17347eb40e386fa038a09ec66f0291032620b801280c3042404e402b874e0df4030832700c20e7400981ad074e0df41bc809d06b2105c447811310f200ac632821119762fdc4b1802f0436321c38080c906e62e1a064c013013a0d6444b813d015e02942bc85c10a6901861ce801306f20d6416f837d04b6032400981750d0e0e742db83a706fa027410881311bee05340178157066201840848de082af11ec4b186d102ad05360ba86870be20534160889d1b3d03261ce85b700260e9c1be885b10ea12541a1821102620324189802f12c6378216fc41705ea0b7a193cc9304b7094c440801683e3107c0f840138726004a07cd3f30755004e009809d00ae096c07c8383013a1854044820b084a22dc19392a30aea22dc04e8379066e138434683b50e3203ac1b383fc866f017c1c7432786f2027490085750d1a0f1212dc09d2a46004c04e80570112082c12d959104b1096e04e8575013a015c30a83990d1e48fc04495c50691082e305838c835749a41389060830f09ac14790548243508c04e405b9ace1f3c6ee401384a60e7402b80130706027430586110c2a0df402d832706fa0b3c215818704b6082a02dc42b04b1004e04e8057074e0de404483af072215ec30a929503f2048419b81ab0026016cad083d087230ebc02b809d2b220e421a4c7e506f21d8c1be8349197e0efa1c8c089013a0df41bc82530aea1a341e2839109c21c647748342878b002c07783b4850b0f1482e828520c10f16147802d24ed0f0ead0809c830f09641be83790ec6061c3f28349250d02b636786c508ae02b21dfd06504e249c21dac1150722553a1d9c03505350ebe02b89f301390d4e04e860b0d6d082e1058259005e367c6f483531bc101b60368a6687533e5404e43a79afe0e6604e837d04190d562ba809c82f305e40e181af1fe90d261be8379030b005c0c2834919cd086610c8355038606bc80d435586aa439a1a4c747073202ba17dc2fb10cd0bd6230845f0679068e0d19024826f313409b82f39b0604e460c408b81160cf2159d2632aa6458a158c95723ce0aa2155c023062e09241278c26855302fc1a1429580ca4884138903e84a30e240d38250852719bc04e429186920072130c191013905f602f817c848b15e433581190236016c05e868d0a22081ca1d42418322049a10ec83f03ef064423141df8f4a08f20e8c7e1048d00de01b89fa83470a3c8d4415799260ac46f040c5916e0b72039d101075501b63f987ef1b85019610a802d2079013e387804505a60af40169037042a00d4377903d0a8e3ff439586f10de6410c82380470a8a4112023c2650e0e013c39688f511fa1f1ca71404580ca47540399031005a00ee01d8073206201948ea81d1008900ee039903100ca011c024804b2176451c8e6806d23a2151c01d406d80e640c402591cd0e3a01248a3806523aa20b441091dd2686477a022c06523aa0bd40ab91d70e1a0114039903100ca47545118f4709f200a4130806d23ba22c437987b512de015415485910b3241e406287e721fe230c336847b076a50a49e485d905aa1cec1f6415780ca0aca039c07300ca1404a56407380ca475414291d70e1e1cac03291d5050a475c37991dd05a620b48e8404580ca52b403291d504c601cc280804480e701948ea82630b6e068c039850109f240c40fb81df23a220b48ee9429118641e40ab8a28834701948ea85f112e2015a022c1a300ca47542f885e50b6e011426580570ce201cc3868241228e0874a4c4241808a01948ea85f100ae146413185e5206200a4148894f116a0124036421da6660fa4a1285aa808b01948ea82f500ca068c81885b7008a077c0fc41d183a245da0efc045228e012438781de83ef01148a380490e1e019c03281f703bf06b403291d5084a098499091dc808b47a410e802923d2019c0d6806523aa077c022806d115a4bc449c91dd266a0b52022c121008a012c8e683f5055609140d5421d80521c3c03381ad00ca47540fd9333057a47748e689390096253c45a806c83470194a5640c5818a248a039d1df00ca20648ea4065874e13dc14d821d206201cc03291d7034645dc12083a70c1218542aa90bb0aca146402b81c3036e43fc8a3806326b9068e10e9031074e0a6c03291d7034642ec014829512b622d422841a3843a40c40d183a700e6182430a829b00ca475c14991cd01fa0ebc8a38029075214641794293843a40c4025806523ae1c0c1d386e100520ad447c898e83474744032883123ad01ce1d384ff206200a403291d70dc20a6c0d1898b131e4bc49fa9367052614641d981ad00e50ece2c883a709fe40c41d491470b9e185a1d4c3a900ad0ebe37f855523b5068e0d1806523ae1b8414d83a70aaa52ec8ed86ff0569068e1d384ff03450eae45b83fc875306dc8bb43a780ca475c10e828f2061))) (q (ReplayFast.packedGroup 6 0xb3c1698119003a049c5724045857a0b3c16980790dea1bc437987290db60114023922900ca48848fb903d29064544018910d03da02d40db918e8037152c048801a816b520c8a88f7d1ef6489413280570482395c32380b524561ec43848b9100a21d041f540b587e64c9c11a40478a8e1bd41678045057a0b4c37886f30e521b6c0a6842d013a011c2b680570aea1a343568eaf035202d40028f8902b5053604e85750de21bcca4f80cf8012220405d404f801202ec3a281fc808f013c91991f9245e40fc01490cb008e151491840bb81760022015c7290a3215f409380170a320af416787290a8e151401589dd0cda08ec0a780d302ad00ae09385450a8e005c39480230a320af416782d30dea1bc4379814d0d5a19bc334815701a6033c0158159009e4e1c9194159a70e057c016800920ca1e34834414d824e151c15e82cf0a8a0d4429e872904ae1a3400b80230a320b4c37a86f10de605340a78157045a034c067802b0ca20bc490086df145e150c0ac938702be00b4832903920d20cac266415f86a248345734159808a013c81f91f9246a2e448a9415786a21bd43788e591e32013c0a8c17b2111053e0938547057a0b3c2a283510e52095c34680170046146416986f1290650240ab8f1901a6054402b84250c22182c5db821310c6053a0a8c1ad02b2056c0a88f2a82b714f4992801a82b30864293817920e9055e5b38e59264a033c900414d8a7a15142a382570d1a080c05b8057029a4c9490086190366088494b847d1d0d05361a88281241a00240a0c88115d9049e00b8729059e0b4c03c81270a321bd437886f3108222e44ee85930cda08ec21d844101a60edc7fb833d005a3c04a41817d047e01d455b824b15a1049e00b851912be1adc16780790dea1bc43798729024e39641db813d854e2b72093d483059e0b4c06980cf240200ac517860b270e058c02b912720b204860d89164822341640169266812b00244408b368057506421585952532058c0af82e6802f00ac21386f30de2089c00b80948177223c198402b813a1bcc0158a2f00f20d5404a87290046146416782d30de2044429387450e9204642aa80eb01e6425418280bb024254fc4ee8d0082430594305842d2a260a54336878d189a0cc412591ac8177035c02b951303e619b45ab80bb1a01035e06b878d0195044616782d3244a1e5ca18926e82133ffc01690d48057027439482cf00564802071d163235606dc82a4095824e1ca4011851900f21bc4379949f012a042471c80e3021649c45d182288213042409340e39c723f8c436810b196a38ea064c10b1c7102ae14a905124060be40558181065249942aa90cc812b15d40934093868e30b203cc09d0de21bcca4f85590e520c7c0718111024202bc00480132b2202540648c5b19722f9c3328249027a37d41a192fd1aa2024c03c8d0f11ba29cc72c413d813a527c5d1810904524712090c559013a0c7c09f87ad165e004cac880950192310c651805704924652088c8810e521bcc37880e3013a527c0049591019209040888ba30212059406d8115845244ca088c7290de2027437980e30ab20c7c057800901920904a4f80952b220844004809d042a09c42918023021628bc098834b11b2234c4668885104e04140ec410b910a3782064c0130ab201dc064952281c7156404e831f0f42148405740c98c16480204ac4b51afe0d0a03cccb91a9a390451791e7066232e471c8dc118b611840ad405ba1e61eb487740038006154a00bc881111e005a015c57500f1004e030809d2b220dcc00983a701c600ac52880c90215004e1d380130056038c1be8115185200ac1bc80e306fa338c6ee80131d3a234c4518961123a233c2348661027229841d38c8f022217840d6809d1bd2186404a864f02b622040ed81711b36005c0a0868f0e02128c76f87eb04721da46b3805b1fb20a341d6827504e620dc3168583086e0ee4390879b0e5e0c6a088c09d2b42044208ac16b049e09545f941118026038c01583a706fa0de404e811506e6044208ac13d01c600ac00983a706b2048408a8bf2824304f4009809501c600ac1ac848902b222140908c528217223c085413d812a038c0158013074e0df41bc835919f6377418b824f09120f0c62388970726386208ac243111e0a5a088cc8f19c637a46148d3107162972085c0e30056004c1be83591c62056409840e3813a548c04e857507260254071410384d640a2071c09d06f2038c49a876281c702743459555029a04f408580e300260e9c1be81150422027407182cf0b9e173433688410c06182400981ad06fa0444217822705fe271c3ed8075032e040c04881a0822306b420e816501b6044208ac13d022a038c04e86030c120e9c1be837906b201d4052837302ae008c6f0415785ea2e1c25b894111a2085c1a3411581c604520a6c2cd021504f607180ae822b004c1d3837d0421044687990f704ba400a085c0e3015e044404e86090216408c138919c8217042c8ce852320ed0446071809d0d16004c1d3837d013a5554108410d84e24582083d16d036e46f2071c88f06fa096a04ac02b00260e9c1be8379013a105c20a8373012a31cc0178cc71a2a359c2ba83931ac60e2c606866f266e27240118d64812b0dcc0098417012a0e4c015837d1bd234c41bc8ce3074e323c009809d1ba6) (q (ReplayFast.packedGroup 6 0x272068c0d10151049ea818f3e824706bc891412180161caa08ec7430e8e4dc208bc013023104461e088f30aa1042600986c105b103c63ef816e81db0e0465d886d1971010616a82dd0082574a068c13f001100460088195084a082c068890d09860adc17440d18022182c35b80ed0022082c042842501a2065412b82ef01e1007600e821281e314f42ec81352be903b6008860b032a06ea068c0f10021007601180a88023007400880132b65004600e8011186102ae00592d4815300741528b11031e2cc403f82a7165d028e3c886ff05424f8415a40798016245a035c4a90471019609e801d00fe063c56f4051900e01c4000404b965e2acc0548adc808f027c02b404583521d8c00340398b464caa018c00910ea00c201ac46f084e3acc13f94fd010e011a018c01d255205744638b39166219bc19793d2805b0a4400983ee805700ac0e781c5200d00ae81d81c32215005e009811a801b009c1dc400b8de21bd400b802b14721bc401c80050062002c37986f5002e00ac01a801d0ada56ac39484c32b9a0b440168057046600340b28161145e4802006c68d1fc2207cac1844b001900b600e8827005a18449c34031802e00ac261804500161bcc37a8017005600d400e856d0061011602286f3002e002c01586f10d8e1b1426182b905120dc490987870a8e4a3419990e0808b002ca59802a807300ac00586f30dea005c01a801d0ada00e201ac0130aea00d201cc4c300630ddc0d4402b8de21bcc04e949f001615d42b6804f0de200c4015881b000d00ae00586f30de21bd400b80310e520274a4f834300560b4402282bf25fa15d4430804b00720fdc21e844d0632014201cc09d0072209c41991c5226649fc0e281e50321012e37886f3176e012c14580519e32209c91e404b813a28bc319860b270e20cc93f4045813a527c1a192fd0aea1a347338edf10c653f400d8bb71e3228bc9c3923c80571a3437a86f30a8a399c76f886329fa18cc5db84df005500c639482570016005c37886f30d8a0274a4f857506864bf4018800524b60114168921b1e3226340519386808b0014346802d0a8a14f4b048edf176e218a018c6f10de60274a4f800b0ada15d4027402b8d1a151490088630c1657a2005c01700f21bd437886f30e520a6c0058359013a527c18f802b248e492c1b087a3109602bc6878023104a576c71c94c706864cdc308830080571bcc37886f500f2005c005803106b20a6c17c802b11d6245425887a306d100d6af08122801701e400b86f10de600d4005809c806b491c018c82724e1002e378831f0d1a1bcca4f86f500f20a6c00b87290db6002c7cc8f972496485c01a801305a20ae4022904923fa520c8ad80312232012c473898100a249342e68345176e3b7c25195ef07ee152c22681b305f64e1a025c0131f2e3e6413c9371211a0bc401e80d31d0e034433792010a2e1dd2005c6f1063e1a3437986f500f20a6c36d806500260b4415c83b3001609e43bb9371212e0bc4aaa80d28017239c4c086f1063e1bd403c829b0de61ca4025839507420e7c82c81112412449ca41944922ca49d40de83f300ae00540058611016e05a2025c6f500f20ecc14d86f30e521b6c413881b20b2044493a94830b9a2edc8b2834509463b94025888f005d01964139228805b4944016904c809706f413d88ed125e4ac420c9209079a22dc2e69274808f0ddca3f4045a48600b4824402b806a04741b0877724520be4938401b887651a200bc065008e006c02282bd0de2151400b832d0652484200bc01b0a8e0af4167854506a21bcc394804b0a32005c015857d001206fc0a0404b80961bac2ba8ae4809700742b783d8808f006c025806b008e151c02282bd0dea42ac85682f903024cf2035c5470de242ca025c0470052006c2a38045057a0b4c37887290096431c0849483214a06dc9b2854521bd012e02380290e5200b400d8547008a0af437a804b21724314406948311de428c9fa8049036e01aa025c04700521ca4016801b0a8e011415e82cf0dea1b142a28351009654c42e790bf21ae0be40c0404b80964fec07690c10156429a076c04b06561e349b294e5049e31c2055c1b70155011e00d8547008a0af416986f50de23fec7fc8fff101a239c4cd8545008e4002055c0270a720752032c01b008a02743d180ec801b00f42ba856d0d1a14ac06881b30019011e3c6872d06561c1c3b9401b808e006c2f086f500f20a6c37886f30e521b14055806524e20acc018912280cb01e415e8047290602ac05a801b0dea0ecc14d80450de61ca436d81d505f223bc9fa894d00d606b403284d50b2218642e681170b36048208bd10721ca097c89440b5809601248a640ab808e006c37a807905a60a6c02286f10de6415482c900b05f20e942cd806504f9011e37a807905a60ecc14d8045057a0b3c37886f30e521b6c088804720aa41440ea859711de253426a8065802e049c00e4047805a498c3d180aa803707b402282d300f21bc437987292906006c31c85a7008e524c30e401b8de255cc39481ed022e520c3788079059e02d402b80650035045e2e4861a816b210c4208a251cfe0c92032c07905a6045c735404783da015c023905922ca06dc8d7404783da015c2d3861d01c619b43d1884b1c72008c057401b83da01e415e82cf0e5205f400d862b06a2) (ReplayFast.packedGroup 6 0x4fd41dc80491e0e154a05ac6e526e204743a483a2801b0d543d2879f05360e840068049016a456c15e9160801b009c0ea88e90019048e0919119039e43ca091c1c30392467208bc521052902068168081038a4052029c17b02c60d54029813502c9041e0b1817b073a0592029c053011a0d5400b8107022e094c04681630466086421793e707c6575c1a14117811a05c40b18355002612d410d81190432053c1228099034a3ad406a4107811a05c40b1802d1e120862029c16304c100161488285022e014c0028e7900c6406c81590610302027429e85450a8e0bb49fd8fff015e08ac0118ca7036605f410c805680c7049c0314053824e00141478fcd00a6018e0318075006206b40944053851e041c1aa809d0a8e02a402b93fb02fa014a08bc291030e06aa06cc0d904564fec1828023022e02a204ec15b013900c60b7853d0061045653b858e80eb049c0c0931d0a7a056c018805702fa4e22019c76300ae059410c8123022a43e48a181b502d21cc48da850900ea034c0098032822b015c0b281230432045487381c701b605a48b4850922da147c3d5801322a9045602b81af03724474169912d0f4e1f9408a4123a356048c8b141e38e1604820eec1dd042105060a08195040208443a28340806319440ab8443006105b60b684dd0aa6162430c41e1838a402a0eec09b04aa04c20e6d01704d640620c2c1c3035e40720b6c05f02d905a606d813f0e61054611480db224d04a609485470a86483a0a6c0131182184c08c4141839a2b541278184813f027c117412b82de05ac0ab40978fca4e1c41e408584120c82029d1bd2b5a0d32008c29906a6023c0c581790706004415b85450362014c11d8377051256342a3821f016e0c2c069808505062cd4095876d012e0d94842412b8ec62b5494240978ec60ccc3b6826921b5021690592790666434a029c179043e0b340bc8383016e06c404780e1003a0c2c8d98833234100660bc821e80230a641a9808f002205e41c1854503620064a8f80b700a6177407081f5043e10ac15d8141010a151c04b801d17263b040f08d46810b4e7c0cb87e480a705e410f818b02f20e0c00c951f016e06c4047807d0a8a0044042814d08560aec16381e30256192c2c680e10a8e05040b4819709560f3c0698f1900a62afc0a882970461014e0298213051a33ca0b4c7e5003a014a0a6c1790a8a02140fa8b570412095c2a1804d817e007e58283428033062c00c863702f2055a00cc1dd03d206c4047807d002202140c58179070603842ef867d043e14f40a68019003e051457b80bf09861f9400e8986803300440ee81790316177c33e814d0a7a087c2a381e9036215140428383003208242ec84c3017e0d0c026886923c6111c7e280b71cfa05a214cc08f05210a5e05b828c80170a1c00582da814f029c2909194852b0a84a0891ea8177002444480ba833b067464a42918e1e048204bc097104a20bc86e41d783ae2b2a123c5dd048d0a36141821283a31c640e8409d863e0272145c35f013909f618e809c848b091404e427baa1a027205bc0b7013909e6ab2809c84eb0d3c04e4273862a027207ac0f50139088e111809c84cb558c04e4237846e027212fc6b10139072e0e5809c84bb0dbc04e424b85fa0272106c20d013905de0bb809c84871b9c04e42418db2027211fc8c7013908ee7d5809c846b244c04e422d8daa0272113c5a90139083e107809c844b3d8c04e42219186027210ed5990139086e954809c837f06fc04e4217ab92027210ad5130139082eae2809c83e722e404e41d9933e02720decfe1013903ee07d809c8377547404e41b1a1c602720d0d5090139065e471809c832b54fc04e41918fd2027203fc07f0139062e345809c83031aac04e417f8c0602720bec611013905ee307809c82f3182c04e41718c1202720b7c68d013905ae334809c82c7185404e41618d1e02720afc5710139056e2b6809c82b31ad404e41578d6602720a5c6af0139049e356809c81fb19ac04e40ed84a6394a072d195018e464a053c01322ee463c81089e72305028604e931905ee54bc17084e0813735fc0c582531be900ce04e9195235646f43d5812f006646d407281b50b322074a4b9143000217742f88e3080670274019812f232a46ac8de87ab0dc209ac0d6860901360864119902b014e00248c380fd0231026e27f826a80d3027431d86430d6600c62258031291a095a018c8411086087404e80310c06095c2b6809d0896130400988451082210c1cd8377281e01c40224031806202840b280ed08962104421851f00d227a404d40ed813a21043f28ef70aea4e1a050c44b2912095a018c09d01da0284ae4803104c103b6225801325f2095a018c84110860d0c050803101da112c25f84c1059a0b3c1858f371e2606dc73a4031813a2104421857700620d0a076c09d0142572431d9297044a112c4208843072e4c440768609034a255c1a140ed813a028447295c90163173c30c40a1813a18ec94b844b0c920d5405b81270142052c301826101620274093860f06aa180c4fd863b252e112c32480a11082210c15784bf09820b3416780ed02ea39741478f12824f027431d8225252e00f41aa80b727722b3c282809d032221043f29387024d053e0bf809c829b0274337820316f105062a28a52827b4f4c04e413592be)))) (q (q (ReplayFast.packedGroup 6 0x60400887b7006200e40f887e6806f22dc09384410672005401840358a8a060401a4029802e0d5400e854727f5005e00b8163061600a40b7816302f222dc00880050026046c03b8119014a13849ce80eb01da060c0298b69010100a600b8163061603f40b1817926c6027445b8011002602cc03b8b690211005e014801702c60102014c163002205e40be90530052001412b803724da22dc90291a906c6458201bd1a922c23ec438c801509c209cc02f80d9219d00460f28010802b1b7c00a959c803b05f400280b700120074109888f11020cec19840359dbe0584093853d0a8a218c1d8826c802301340af804d02b6004200ec005006d0046008801d009a4bf40b788b707fe01649ce85470f0614b416180510d8a1b3c026817d03d607bc0938035015a11fc13c84770fcd014600282a902ad013600e800525fa0aa409e401d8112007201bc04d001100d60028342803b001400e830f053d007601b817d002200d40478005016e0e4c00e404d90ea075a01ec0ab03c62c1201bc1a1011e03f40b58011006a001405b801d061e001405f82ae806b023c01a842501f100d601a82c5011e00dc9f982c50a8a2c1201bc9fb00fa023c1ab8807000222dc2a2932f0a8e0b9440e8cc8806b07bc04780350a8a01cc9f98b0500a100d603e808f000a4fcc9ce804d02790066148803c800b021421691f5006a058c0be800502c21274adc80792b4e1f949c384710032056c3b18ad5250e20c492d401982b203f4068876315aa49c2002c0950622001404a8085085a47d401b803502c600642618069056e02840514005810a47d401b803502c6006404b80a1012e00d400c8163012a021421691f502062b5400281e5020d025e1888095810a47d401b803502c600640388807260e02843b18ad5000d0216216803502c605f400c81bf010a1f5423a84bf089206fc0f986f709860ddc05f884102de0e4c3b080ad0e6604543284085885a06fc0f986f7006a130c0be928f06ee0e4c3b040418726034201bc03500320a4c01b8217043606f4478814300260d540f581ed0596046402e8040806b0214a8f8019006a0e0c216816f043e08ec04a958d299209ecadc95a70ef60b445db816b08e21d7c0d48096812b05bc11d821f010a00641c1951f100e01c41bb8044810b00641c189fb2a3e00dcadb8085043e02541bb876301a606a484c804b10da0d92042d5b700320e0c4fd827b2b720c440b580fd0fca4e1c3b181a9010902e64408875169902561318121012901a624b83f9087a243201ac27d02de055c00c816f047601a40b5810f0a8a563401a81f903a254c201ac06902de08ec00c8429148a00d2042c09524fd01a614884f90589006600c84d705210066008842d003100d63f280b8803300640bc81fb03f2064c03481450246085c1c18237021e56c42a384472b4600d4069406982f207e411b80690fca091a034c17903f2064c034818b02d61614042811e80d318ec0348214824705f4095412182d60872034c44300d1047630c8382822f000c30c410d86aa0992058c17102fe02c2081c80b2936200a05ac2170706007201ec1a3016a040a01dc19b1b7205cc657400d801a1e9c3d0803c801b003401d410789860adc174839a819b033417940d7a2421ea488640cd872a04ec09b40958bca0252065c24d06d6092460987c9183103160e6828f0219030655a8249159502d613881a281471d8c56a8004802f058c1aa8179029a005a048c35502b1005e00b808902f2058c041c0130189005e216817d02c60d540f78017014a05e42158083116e04240b7802b00a60202041c16306aa05e40a6408182f209640be80c302ee00bc1848de880a70d541498158805700ac1aa8013009250c40c1402b80060d54015805300760b4c0558121248e001cac2881480a700ac02487a7007901260018290807b004c3d6923680770d5400992250f5249a2015c7a100060a44006c7a30019009e02c8091273900361aa80130f36488a001c08d020e058c0bd8053001a000c00983550232098401580b500260d5408c87a5004d00ae0b1826102f60d541ce80db2016045c802400380260d5408c82610106000c015839d007600f406d900b201e1b7429080a30aaa404a01ec79f0f4a414a01dc3550026401c81e90410f3a036a015c35500260b2412987e5010208a401d87a50056408201dd04903c24092006c16304c2014c0bd83550026003404180030076012416495d30246094c0ca87a5007901260b1817b001a0d540098083000600ec08c839d02c60984029817b06aa004c2aa818304a600f63f281df02a1000e0098355023205940b3812518660a4c001403b801a058c130817b06aa004c01d90ef0392463416480e5073a036a01dc00d02c6098402983550026070c015910d05920dd411e400d82c609840b8817b0026003401d8107007a0e7406d911721de1f940f981dc8077041c0b1826100a60304129816304c20e740bd83550fca08f40a8400d80260d5408c801702c6014c0b8817b001a00ec13080c1045207cc02440c180260d5408c87a5016b155406b4049805e1f3c061403b82c609840b8817b002600ec01e802f04520e940f995c303ba43ba01ec01306aa0464013c555019500363e1801302ca00f40668167024a080c1498195018229244bf8229001a00ec01380b511de) (q (ReplayFast.packedGroup 6 0x14c120822504ea006409f80d71102033200ac01307060234014800d0e7e00841aa800b0266095c012816100a6007c00a80612202009c05f80fd0062021c09f9378803f0584029801104c202341aa87a90f5a35fc0308225041646a4155801e8053002c1aa801305a6078c0a392170f2e4922012c343017e0044046810d0071005e00282608017100c005801723ce009400891c704c2105c207825b1b3d009600581b1004900060008196804b005c0128001032e0094000821f1062209c4198025000a00040058017048600f493d87e501c202d48d940258016005c01294b32992173416240258016005c8f3806e802f005c0128875009a100c00291c703ee103c58640258016100c00b8875009a471c0cf8acb009a100c24b9583002e21d400281f7082a002c0cf91c701722ad457f93ef03e64b7c7f88adf05120e2c598828b0495005e0268403238e0022005c0170016013200bc00b104e206c2018005238e09842078415002e125cac180dd10ea2204012822312ae364a012c88110ea001413080c113f6009460d8bfb18be4b7c4b18289066a313a012c87527de00941758cd118d2258c34381750092340a012c87508d2016405c8b3912c62bfa00bc00504c2005c6e1802f1b72289c43686851b82088c4b1819b009236ca00bc8751619002e0058017000a098403f840f082a009444094cd1ab90096a66802e802f002c00b8025081a105c4478ba6804b002c00b8633004a258c0358161104e206c130840f1b3631fc6cc902f0d0e012460e805300dd00961308417081e36844408d9e802f002c4198827103620c420192fd0002058400b8221004a151443140258002009405f821d0619005e00b800124fa009693d87b50e32202200bc0110002058401e822d002e218c183804f000d005e000822d002e00444fd80b71fca2edc38680550eba09bc3da927f041e057c02e89ab0296499c0b5805080170584419882710623b7c014800b25fa00940008011016e27ec01f8545029605ac07e87e5002e49ec933830724fe01463d08525005e03241848092807f004400094c5017e03ec1bf8f19245a08740554025a5fa002c02d802909465314418805101f609740cb8025013e0dfc78c820b2326140c0554025817e0584048400b8052531425183c71066209c41882390712002c0d680010022009401f92fd00ba0bc41ca8403083224b4991827f135641e41c2405d86fe3c649169079246500fe251823901750096091800b80b600a42518239007e0e240b08edf298a1fe441988271036100c130841700c6017400587f90ffa01a425182391bea37a40828c2d042234d4333806d08820092005c7f90efa074c14e80f1050e0444005402582d605842488d4d0bc623742bf88d12bd600940aa406d8ffa1dec12840698712080c23c815d0b4a512c0d3827708aa52ba031c03f066222040858de9020a160432f86870b7a01244b48c2d129211e4aee812f1cc9016e014818d00b601ac130841700ba026c004405d91020cc202dc18d005235fc02d841508262a3202dc0291afe00bc4478af080b31d9c219405184c2105c20a8387110235b2014c00504c201fc20a8957005e220400ec02900390136106829e8093039c219404384a60502020c0c701ca1e948d4403f8226067201cc061023900de061813106f6580409c80de806b00244fd807115761e548b9403388da37d2015c207008602f407b402986aa2bf200ec01d02d607640cc401d806600bc00281651736033460c802b15fa1f9487d801d005100ae002802b173500ce017823f01d100ae1248c7d096a2bf200ec355002600145cd8d830bf200ac0b2801d019a016a015c0132afa06543b1897f199e00ac1ae922e8053347c43a92fd1b25007606584b5270d003e09e8293003a003c21e84450982004c069952d1e9900768e384c301a60db47a6400f827a0a4c080816b058a001404c801d08de12e423881c119620354007899502de090409e816b0fca0a4c0028057006e00a487d805b045100a609e816b0526001402b816f0482022c06687310e9600ca00ec01d027a0a4c0b78241013200a406980d5007e1d8c01a4037819606141ad403580260b1421380491ee100a609e82932a5a3d3407780ff0026130424b813d052618f431b816f058a072c0a78005084e09d409685cf0349007609e82930c7a053c02e8a83003a11c418184c0803b034c07a871d1e0a4c3a00cc019002602a200cc0af003e006405484c305a600740068cb50ec500660548037015e007c0028057005201841c18619003a00f400c80b1006a06dc0624037815e007c00280a90752018400e817126fa519c3b1846f022d00d695587ad0f52414a018c01f000a015c2138e8502ca1cc40c44017802e00a61aa80a8803f02bc44781fd1bb1007643a88811c59005e00082c4802b00543ca87a724710056911878f244d00461c1800182f2058c008800103ce00541488082802b005405f813d002e00040b1800504ae00440d6801f003a081403a401f8072018a00bc16305210056000816302f2001419f91e9003d00060b1829102c600440148017007200140bc835513f6049c0be80350062005400080370966223c036403782c605e400b8011005200e401a8005006e0d0a01cce5f051e3cd201bc017024e05e40be8163006e4bcc42a86f70a7a) (ReplayFast.packedGroup 4 0x22003c807000a06948b3800301a21c9c0018009000a069400b8807006a1eb43d09159000e0dc49e5400386aa05bc013800d0026046400185551dbd000e0098355001a04640148027041600840018e531fce15544048b048007006400a835502de0644008802100ae00a4013820b004a0b142f08013001a046408d800f00360694001801100ae006400a83550026038c27e80430081006e10889a9003d000e010802906aa009c10580250032004c00681190236003c1628015000600440d292fd00ae05bc0c8807b0f4208642af827f0036268c0158881068100ae006835500261eb40534029802a0d5411a402780420d5400c8013001a046408d800f041900960108015002601ec0b783550526065412f81490ec6000a010c16f0449007e01d803680330054046802c802b003400983550232017c08d814f0706004400a80fd005605b405e40158376004c1aa811901e6155408d8383002205ac30c800f0b9a3ecc106400d80c20054006801104c202341c1800b00ce0d5430c818b00a609042f083430126032400c81db1262084200cc46100650056006801104c202341c18355238e01845d182d30c32062c029824102ca036c7428151045209ac897400d80220984046838306aa004c014800d0e7e008400a80611746072c0a786190316))) (q (ReplayFast.packedGroup 3 0x258c97e8ae10726015c1408153036227ec003822704163f1c02340078006003419d8b1312c62bc41c980a90012005455386650646226455e800715a10056001800d06762c4c4b18af11f7a097455e84a3140e2c02009c003019d004600182a6801f000c0c7400d80060a92002c00300e20012003c0bf141100160028003002e2aec00189fa800b000c0b7800d100e00140d28f231e42005c003815f02b60a048b5861906ee01140f989bd037d001e1c98003100e00140d291670012001c3d3916e801b003c1c9800c801f00140d2880702be4564148800322de1ea4004400d800600140d2880722b2459c003916f0f56) (q (ReplayFast.packedGroup 2 0x2ce2003c001000e4fbc0018001000e08fc03f80091102000c1c980d30ec62b54025800b0842423a003c003000208fc03f849d072602a4004800700ca2b543b180d325fa00445598aed1616012c0ff846904ce0b8c75088ff2512522400e4007a8420006001800d163a004c00080030026003419d8b13041e) (ReplayFast.packedGroup 1 0xf0006001c0008011169a11d41cd816f0006001c0008011169a088c1c98005015208ec0d881710046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38912 : (runProg 6 (evenMask 217) (s38912,get4 s38912 0) p38912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h34 h60 h64 h80 h84 h99 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3045,Z6744,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4134,Z7586,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨Z2264,(R Z5770 u120 120),Z2264,Z2264⟩⟩,⟨⟨Z178,(R u64 (R u60 Z3275 60) 64),Z6954,Z178⟩,⟨(R u84 Z921 84),(R Z4733 u8 8),Z7825,(R u84 Z921 84)⟩,⟨(R u93 Z1536 93),Z5248,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6022,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z380,Z3528,Z7207,Z380⟩,⟨Z1119,(R Z4838 u8 8),Z1119,Z1119⟩,⟨(R u99 Z1854 99),Z5492,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2577 49),Z6244,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z536,Z3765,(R Z7409 u80 80),Z536⟩,⟨Z1254,Z4964,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z5634 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6468,Z2831,Z2831⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3062 60),(R Z6781 u80 80),Z35⟩,⟨(R Z719 u80 80),Z4246,Z7660,(R Z719 u80 80)⟩,⟨(R u84 Z1444 84),(R Z5134 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),(R Z5803 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3328,Z7050,(R u65 Z233 65)⟩,⟨(R u84 Z970 84),(R Z4754 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1591 93),(R Z5281 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2444,Z6083,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z434 65),Z3569,Z7266,(R u65 Z434 65)⟩,⟨Z1147,(R Z4861 u8 8),Z1147,Z1147⟩,⟨(R u34 Z1936 34),Z5521,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u60 Z2633 60),Z6286,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z559,Z3825,(R Z7438 u80 80),Z559⟩,⟨Z1322,Z4992,Z1322,Z1322⟩,⟨Z2166,Z5661,Z2166,Z2166⟩,⟨(R u64 Z2854 64),Z6512,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3141 93) 109),Z6823,(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4414,Z7685,(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5161 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R Z5858 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z288,Z3410,Z7091,Z288⟩,⟨(R u84 Z1026 84),(R Z4775 u8 8),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5424,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),Z6148,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z483,Z3615,(R Z7301 u80 80),Z483⟩,⟨Z1186,(R Z4893 u8 8),Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R Z5555 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2738,(R Z6342 u80 80),Z2738,Z2738⟩⟩,⟨⟨Z575,Z3882,(R Z7476 u80 80),Z575⟩,⟨Z1357,Z5019,Z1357,Z1357⟩,⟨(R Z2215 u35 35),(R Z5703 u120 120),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2942,Z6632,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3255,Z6869,(R u65 Z128 65)⟩,⟨(R Z802 u8 8),Z4529,Z7797,(R Z802 u8 8)⟩,⟨(R u29 Z1503 29),Z5213,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z5974,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3465,Z7164,(R (R Z322 u8 8) u39 39)⟩,⟨Z1042,(R Z4815 u8 8),Z1042,Z1042⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5455,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6190,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z506,Z3710,Z7371,Z506⟩,⟨Z1216,Z4919,Z1216,Z1216⟩,⟨Z2047,Z5598,Z2047,Z2047⟩,⟨(R Z2783 u120 120),Z6422,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z595,(R Z4046 u8 8),Z7514,Z595⟩,⟨Z1389,(R Z5047 u120 120),Z1389,Z1389⟩,⟨Z2242,(R Z5734 u120 120),Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z6681,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z3049 u124 124),Z6753,(R (R u1 Z18 1) u33 33)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4162,Z7609,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),Z5101,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2273,Z5777,Z2273,Z2273⟩⟩,⟨⟨(R u84 Z184 84),(R u64 Z3279 64),Z6975,(R u84 Z184 84)⟩,⟨(R u84 Z925 84),(R Z4738 u8 8),Z7835,(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6038,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z386,Z3536,Z7224,Z386⟩,⟨Z1131,(R (R Z4845 u8 8) u120 120),Z1131,Z1131⟩,⟨Z1864,(R Z5499 u120 120),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6252,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,Z3793,(R Z7419 u80 80),Z542⟩,⟨(R u93 Z1281 93),Z4974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5643 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z6476,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u60 Z3066 60),(R Z6787 u80 80),(R u34 (R u1 Z39 1) 34)⟩,⟨Z724,Z4322,Z7664,Z724⟩,⟨Z1451,Z5142,Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R Z5812 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z267,Z3341,Z7065,Z267⟩,⟨Z980,(R Z4758 u8 8),Z980,Z980⟩,⟨(R u93 Z1595 93),Z5296,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2457,Z6102,Z2457,Z2457⟩⟩,⟨⟨(R u65 Z447 65),Z3575,Z7270,(R u65 Z447 65)⟩,⟨Z1154,(R Z4867 u8 8),Z1154,Z1154⟩,⟨Z1948,(R Z5528 u120 120),Z1948,Z1948⟩,⟨(R u84 Z2670 84),(R Z6300 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z563,Z3860,(R Z7462 u80 80),Z563⟩,⟨Z1329,Z5002,Z1329,Z1329⟩,⟨Z2178,Z5667,Z2178,Z2178⟩,⟨(R u64 Z2858 64),Z6520,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3158,Z6831,(R u1 Z90 1)⟩,⟨Z778,Z4434,Z7708,Z778⟩,⟨(R u93 Z1491 93),Z5173,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z5865 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z292,Z3432,Z7110,Z292⟩,⟨(R u84 Z1030 84),(R Z4782 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1729 34),Z5434,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2508 113),Z6158,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z491,Z3633,Z7312,Z491⟩,⟨Z1192,(R (R Z4899 u8 8) u120 120),Z1192,Z1192⟩,⟨(R u103 Z2013 103),Z5576,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2750,Z6356,Z2750,Z2750⟩⟩,⟨⟨Z579,(R Z3978 u8 8),(R Z7484 u80 80),Z579⟩,⟨Z1368,(R Z5025 u120 120),Z1368,Z1368⟩,⟨(R u99 Z2220 99),Z5711,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z2958 60),Z6648,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z150,(R Z3261 u128 128),Z6878,Z150⟩,⟨(R u113 (R u65 Z866 65) 113),Z4554,Z7803,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5221,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z5988,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z328,Z3489,Z7185,Z328⟩,⟨(R u93 Z1077 93),(R Z4821 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1831 34),Z5464,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2529 49),Z6208,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z510,Z3718,Z7378,Z510⟩,⟨(R (R Z1227 u8 8) u20 20),Z4926,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),Z5603,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨Z605,Z4066,Z7543,Z605⟩,⟨Z1396,(R Z5053 u120 120),Z1396,Z1396⟩,⟨Z2247,(R Z5739 u120 120),Z2247,Z2247⟩,⟨(R Z2998 u124 124),Z6690,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3054 60),Z6759,(R u65 Z22 65)⟩,⟨Z692,Z4186,Z7623,Z692⟩,⟨Z1425,Z5118,Z1425,Z1425⟩,⟨Z2281,Z5782,Z2281,Z2281⟩⟩,⟨⟨Z189,(R u64 (R u60 Z3283 60) 64),Z7009,Z189⟩,⟨Z936,(R Z4742 u8 8),Z7846,Z936⟩,⟨(R u29 Z1567 29),Z5263,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6054,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z398,Z3545,Z7232,Z398⟩,⟨Z1137,(R Z4850 u8 8),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5505 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z3800,(R Z7427 u80 80),Z546⟩,⟨(R u93 Z1293 93),Z4979,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z5649 u120 120),Z2136,Z2136⟩,⟨Z2846,Z6485,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3070 60) 64),Z6794,(R u1 Z43 1)⟩,⟨Z741,Z4362,Z7669,Z741⟩,⟨(R u29 Z1468 29),Z5147,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2308 45),(R Z5839 u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z276,Z3355,(R Z7075 u80 80),Z276⟩,⟨(R u84 Z1018 84),(R (R Z4764 u8 8) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1624 64),Z5302,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2483 u80 80),Z6114,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z465,Z3589,Z7281,Z465⟩,⟨Z1165,(R Z4875 u8 8),Z1165,Z1165⟩,⟨(R Z1971 u98 98),Z5536,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2708 113),(R Z6318 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z3873,(R Z7466 u80 80),Z567⟩,⟨Z1347,(R Z5008 u120 120),Z1347,Z1347⟩,⟨(R Z2186 u98 98),(R Z5676 u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u49 Z2895 49),Z6606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3205 u128 128),Z6856,(R u1 Z102 1)⟩,⟨Z784,(R Z4454 u120 120),Z7713,Z784⟩,⟨(R u93 Z1495 93),(R Z5179 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z5907,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z296,Z3452,Z7148,Z296⟩,⟨(R u84 Z1034 84),(R Z4802 u8 8),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5442,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2514 113),Z6170,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z498,Z3665,Z7335,Z498⟩,⟨Z1197,Z4906,Z1197,Z1197⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5582 u120 120),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2769,Z6382,Z2769,Z2769⟩⟩,⟨⟨Z583,(R Z3998 u8 8),Z7501,Z583⟩,⟨Z1375,Z5037,Z1375,Z1375⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u64 Z3267 64),Z6914,(R Z165 u20 20)⟩,⟨Z883,Z4670,Z7809,Z883⟩,⟨(R u93 Z1528 93),(R Z5231 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6004,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z334,Z3496,(R Z7191 u80 80),Z334⟩,⟨Z1095,(R Z4827 u8 8),Z1095,Z1095⟩,⟨Z1835,Z5471,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6216,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z517,Z3733,Z7390,Z517⟩,⟨(R u84 Z1232 84),(R Z4933 u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2061 103),Z5611,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2805,Z6440,Z2805,Z2805⟩⟩,⟨⟨(R Z612 u80 80),Z4094,Z7553,(R Z612 u80 80)⟩,⟨Z1403,Z5064,Z1403,Z1403⟩,⟨(R u60 Z2252 60),Z5745,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3006 60),Z6704,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u60 Z3058 60) 64),Z6773,(R u65 Z28 65)⟩,⟨Z696,Z4206,Z7637,Z696⟩,⟨(R Z1434 u20 20),Z5125,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2292 u124 124),Z5796,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3319,Z7017,(R u65 Z221 65)⟩,⟨(R Z959 u20 20),(R Z4749 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1581 93),Z5272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6074,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z404 u80 80),Z3563,Z7240,(R Z404 u80 80)⟩,⟨Z1143,(R (R Z4855 u8 8) u120 120),Z1143,Z1143⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6278,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z551,Z3816,(R Z7431 u80 80),Z551⟩,⟨Z1315,(R Z4987 u120 120),Z1315,Z1315⟩,⟨(R u34 Z2151 34),Z5656,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2850,Z6504,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3115 29) 45),Z6815,(R u65 Z63 65)⟩,⟨Z747,Z4382,Z7674,Z747⟩,⟨(R u29 Z1483 29),(R Z5153 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R Z5848 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z284,Z3375,Z7082,Z284⟩,⟨(R u84 Z1022 84),(R Z4770 u8 8),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1643,(R Z5308 u120 120),Z1643,Z1643⟩,⟨(R (R Z2487 u80 80) u128 128),Z6128,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z472,Z3595,(R Z7295 u80 80),Z472⟩,⟨Z1172,(R Z4888 u8 8),Z1172,Z1172⟩,⟨(R Z1975 u98 98),Z5544,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2720 113),(R Z6330 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z571,Z3878,(R Z7471 u80 80),Z571⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨Z2199,(R Z5694 u120 120),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6614,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3209,Z6860,(R u99 (R u65 Z118 65) 99)⟩,⟨Z793,Z4494,Z7721,Z793⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z5962,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z300,Z3458,Z7155,Z300⟩,⟨(R u84 Z1038 84),(R Z4808 u8 8),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5450 u120 120),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6182,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z502,Z3694,Z7341,Z502⟩,⟨Z1201,Z4912,Z1201,Z1201⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨Z2779,Z6402,Z2779,Z2779⟩⟩,⟨⟨Z590,(R Z4030 u8 8),Z7507,Z590⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨(R u99 Z2232 99),Z5723,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u64 (R u60 Z3271 60) 64),(R Z6938 u80 80),(R u84 Z173 84)⟩,⟨(R Z906 u20 20),Z4706,Z7819,(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6012,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3503,(R Z7197 u80 80),(R u103 Z344 103)⟩,⟨Z1108,(R Z4833 u8 8),Z1108,Z1108⟩,⟨(R u99 Z1850 99),Z5480,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2555 113),(R Z6234 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z524,Z3756,(R Z7403 u80 80),Z524⟩,⟨(R u84 Z1239 84),Z4957,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2071,Z5618,Z2071,Z2071⟩,⟨(R Z2813 u39 39),Z6452,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z616 u80 80),Z4114,Z7571,(R Z616 u80 80)⟩,⟨Z1408,Z5071,Z1408,Z1408⟩,⟨(R u60 Z2258 60),Z5752,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3038,Z6734,Z3038,Z3038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3046 u124 124),(R Z6749 u80 80),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4138,Z7605,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨Z2269,Z5772,Z2269,Z2269⟩⟩,⟨⟨(R u84 Z179 84),(R u64 (R u60 Z3276 60) 64),Z6956,(R u84 Z179 84)⟩,⟨(R u84 Z922 84),(R Z4734 u8 8),Z7830,(R u84 Z922 84)⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6024,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z382,Z3530,Z7210,Z382⟩,⟨Z1124,(R Z4839 u8 8),Z1124,Z1124⟩,⟨Z1861,Z5493,Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6246,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z537,Z3767,(R Z7411 u80 80),Z537⟩,⟨(R u29 Z1255 29),Z4965,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2089 45),Z5636,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2832 103),Z6470,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3063 60) 64),(R Z6782 u80 80),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4250,Z7661,(R Z720 u80 80)⟩,⟨Z1445,Z5138,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z5807 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z244,Z3333,Z7055,Z244⟩,⟨(R u84 Z971 84),(R Z4755 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u64 Z2452 64),Z6086,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3570,Z7267,(R u65 Z440 65)⟩,⟨Z1148,(R Z4863 u8 8),Z1148,Z1148⟩,⟨(R u34 Z1937 34),Z5522,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u60 Z2645 60),Z6288,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z560,Z3830,(R Z7439 u80 80),Z560⟩,⟨Z1323,Z4996,Z1323,Z1323⟩,⟨Z2172,Z5662,Z2172,Z2172⟩,⟨(R u64 Z2855 64),Z6514,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u109 (R u93 Z3147 93) 109),Z6824,(R Z87 u98 98)⟩,⟨(R Z773 u80 80),Z4418,Z7705,(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),Z5163,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z5859 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z289,Z3413,Z7099,Z289⟩,⟨(R u84 Z1027 84),(R Z4777 u8 8),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5426,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6150,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z486,Z3616,(R Z7302 u80 80),Z486⟩,⟨Z1187,(R (R Z4894 u8 8) u120 120),Z1187,Z1187⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5557,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2745,(R Z6344 u80 80),Z2745,Z2745⟩⟩,⟨⟨Z576,Z3883,(R Z7477 u80 80),Z576⟩,⟨Z1358,Z5020,Z1358,Z1358⟩,⟨(R u99 Z2217 99),(R Z5704 u120 120),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z3258 u128 128),Z6874,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z803 u8 8),Z4534,Z7798,(R Z803 u8 8)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z5978,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3470,Z7165,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1044 29),(R Z4816 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6192,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z507,Z3713,Z7372,Z507⟩,⟨(R (R Z1222 u8 8) u20 20),Z4920,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5599,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2784 u120 120),Z6424,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z599,Z4050,Z7539,Z599⟩,⟨Z1392,Z5049,Z1392,Z1392⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z6682,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3050 u124 124),Z6756,(R u65 Z19 65)⟩,⟨Z671,Z4170,Z7612,Z671⟩,⟨Z1419,(R Z5111 u120 120),Z1419,Z1419⟩,⟨Z2275,Z5778,Z2275,Z2275⟩⟩,⟨⟨Z185,(R u64 Z3280 64),Z6979,Z185⟩,⟨Z927,(R Z4739 u8 8),Z7840,Z927⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6042 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z391,Z3539,Z7227,Z391⟩,⟨Z1133,(R Z4847 u8 8),Z1133,Z1133⟩,⟨(R Z1870 u98 98),Z5501,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2602 113),Z6262,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,Z3794,(R Z7421 u80 80),Z543⟩,⟨(R u93 Z1286 93),(R Z4975 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6478,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z3067 60),(R Z6788 u80 80),(R u1 Z40 1)⟩,⟨Z729,Z4334,Z7665,Z729⟩,⟨(R u84 Z1453 84),Z5143,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2305 45),(R Z5813 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3351,(R Z7068 u80 80),(R Z268 u8 8)⟩,⟨Z988,(R Z4759 u8 8),Z988,Z988⟩,⟨Z1604,Z5297,Z1604,Z1604⟩,⟨Z2466,Z6106,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z452 65),Z3578,Z7275,(R u65 Z452 65)⟩,⟨Z1155,(R Z4871 u8 8),Z1155,Z1155⟩,⟨Z1954,Z5531,Z1954,Z1954⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6302 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z564,Z3861,(R Z7463 u80 80),Z564⟩,⟨Z1330,Z5003,Z1330,Z1330⟩,⟨(R Z2183 u98 98),(R Z5668 u120 120),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2859,Z6524,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3169 64),Z6832,(R u1 Z91 1)⟩,⟨Z780,Z4442,Z7709,Z780⟩,⟨(R u93 Z1492 93),(R Z5174 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z5868,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z293,Z3433,Z7111,Z293⟩,⟨(R u84 Z1031 84),(R Z4783 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 Z1730 34),Z5436,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2510 113),Z6160,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z492,Z3635,Z7317,Z492⟩,⟨Z1193,(R (R Z4900 u8 8) u120 120),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5577 u120 120),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2754,Z6358,Z2754,Z2754⟩⟩,⟨⟨Z580,(R Z3982 u8 8),(R Z7486 u80 80),Z580⟩,⟨Z1369,Z5027,Z1369,Z1369⟩,⟨Z2222,Z5712,Z2222,Z2222⟩,⟨(R u60 Z2959 60),Z6654,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3263,Z6901,(R (R Z162 u8 8) u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4618,Z7804,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z5998,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3491,(R Z7188 u80 80),(R u103 Z330 103)⟩,⟨(R u93 Z1082 93),(R (R Z4822 u8 8) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1832 34),Z5466,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6210,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z511,Z3719,Z7381,Z511⟩,⟨(R u84 Z1228 84),Z4927,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2057 103),(R Z5604 u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2791,Z6432,Z2791,Z2791⟩⟩,⟨⟨Z606,Z4070,Z7544,Z606⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨(R u60 Z2248 60),Z5741,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,Z6692,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3055 60),Z6760,(R u65 Z24 65)⟩,⟨Z693,Z4194,Z7624,Z693⟩,⟨(R u60 Z1426 60),Z5120,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2283,(R Z5784 u120 120),Z2283,Z2283⟩⟩,⟨⟨Z194,(R u64 Z3284 64),Z7011,Z194⟩,⟨Z953,(R Z4744 u8 8),Z953,Z953⟩,⟨(R u29 Z1568 29),(R Z5264 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6058,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3546,Z7233,(R Z400 u80 80)⟩,⟨Z1139,(R Z4852 u8 8),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5508,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,Z3801,(R Z7428 u80 80),Z547⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨(R u34 Z2138 34),Z5652,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2847,Z6486,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u64 (R u60 Z3071 60) 64),Z6798,(R u34 (R u1 Z44 1) 34)⟩,⟨Z742,Z4366,Z7670,Z742⟩,⟨(R u29 Z1469 29),Z5148,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R Z5843 u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z277,Z3357,(R Z7077 u80 80),Z277⟩,⟨(R u84 Z1019 84),(R Z4766 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u64 Z1625 64),(R Z5303 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6118,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z466,Z3591,Z7284,Z466⟩,⟨Z1167,(R Z4884 u8 8),Z1167,Z1167⟩,⟨(R Z1972 u98 98),Z5537,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2713 113),(R Z6322 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z3875,(R Z7468 u80 80),Z568⟩,⟨Z1348,Z5010,Z1348,Z1348⟩,⟨(R Z2187 u98 98),(R Z5689 u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2916,Z6608,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3206 u128 128),Z6857,(R u65 Z115 65)⟩,⟨Z787,Z4462,Z7715,Z787⟩,⟨(R u93 Z1496 93),Z5181,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z5935,Z2329,Z2329⟩⟩,⟨⟨Z297,Z3454,Z7152,Z297⟩,⟨(R u84 Z1035 84),(R Z4803 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5443,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2515 113),(R Z6174 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z499,Z3672,Z7336,Z499⟩,⟨Z1198,Z4907,Z1198,Z1198⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5583 u120 120),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2770,Z6386,Z2770,Z2770⟩⟩,⟨⟨Z584,(R Z4002 u8 8),Z7504,Z584⟩,⟨Z1377,(R Z5038 u120 120),Z1377,Z1377⟩,⟨(R u99 Z2229 99),Z5719,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2978,Z6662,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R u64 Z3268 64),Z6929,(R (R Z166 u8 8) u20 20)⟩,⟨Z900,Z4686,Z7810,Z900⟩,⟨(R u93 Z1529 93),Z5236,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),Z6006,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3498,(R Z7194 u80 80),(R u103 Z335 103)⟩,⟨Z1096,(R Z4828 u8 8),Z1096,Z1096⟩,⟨Z1836,Z5474,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6218,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z518,Z3737,Z7393,Z518⟩,⟨(R u84 Z1233 84),Z4935,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2063 103),(R Z5613 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2810 u39 39),Z6442,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z613 u80 80),Z4098,Z7558,(R Z613 u80 80)⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨(R u60 Z2254 60),Z5746,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3009 60),Z6714,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R u60 Z3059 60) 64),Z6774,(R u65 Z29 65)⟩,⟨Z714,Z4214,Z7638,Z714⟩,⟨Z1440,Z5126,Z1440,Z1440⟩,⟨(R Z2293 u124 124),(R Z5798 u120 120),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3320,Z7028,(R u65 Z226 65)⟩,⟨(R Z960 u20 20),(R Z4750 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5273 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6078,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z405 u80 80),Z3564,Z7241,(R Z405 u80 80)⟩,⟨Z1144,(R Z4857 u8 8),Z1144,Z1144⟩,⟨(R u34 Z1925 34),Z5516,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,Z3818,(R Z7432 u80 80),Z555⟩,⟨Z1316,Z4989,Z1316,Z1316⟩,⟨(R u34 Z2156 34),Z5657,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u64 Z2851 64),Z6506,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3121 29) 45),Z6818,(R u65 Z64 65)⟩,⟨Z748,Z4386,Z7678,Z748⟩,⟨(R u93 Z1484 93),Z5155,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z5849 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z285,Z3382,Z7083,Z285⟩,⟨(R u84 Z1023 84),(R Z4772 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R Z5309 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),Z6138,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3596,(R Z7296 u80 80),Z475⟩,⟨Z1177,(R Z4889 u8 8),Z1177,Z1177⟩,⟨(R Z1976 u98 98),(R Z5547 u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2726 113),(R Z6334 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z572,Z3879,(R Z7472 u80 80),Z572⟩,⟨Z1354,Z5015,Z1354,Z1354⟩,⟨(R Z2210 u35 35),(R Z5698 u120 120),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3211,Z6863,(R u65 Z125 65)⟩,⟨Z796,Z4506,Z7724,Z796⟩,⟨Z1500,(R Z5188 u120 120),Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z5966,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z314,Z3460,Z7158,Z314⟩,⟨(R u84 Z1039 84),(R (R Z4809 u8 8) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u99 Z1799 99),Z5452,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2522,Z6184,Z2522,Z2522⟩⟩,⟨⟨Z503,Z3696,Z7345,Z503⟩,⟨Z1203,Z4915,Z1203,Z1203⟩,⟨Z2041,(R Z5594 u120 120),Z2041,Z2041⟩,⟨Z2780,Z6408,Z2780,Z2780⟩⟩,⟨⟨Z591,(R (R Z4033 u8 8) u120 120),Z7508,Z591⟩,⟨Z1383,(R Z5043 u120 120),Z1383,Z1383⟩,⟨(R u99 Z2233 99),Z5724,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2990,Z6674,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z174,(R u64 Z3272 64),(R Z6941 u80 80),Z174⟩,⟨(R Z907 u20 20),(R Z4714 u120 120),Z7820,(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),(R Z5243 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6014,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3505,(R Z7199 u80 80),(R u103 Z345 103)⟩,⟨Z1111,(R (R Z4834 u8 8) u120 120),Z1111,Z1111⟩,⟨(R u99 Z1851 99),Z5488,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2557 113),(R Z6235 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z531,Z3758,(R Z7404 u80 80),Z531⟩,⟨Z1241,Z4960,Z1241,Z1241⟩,⟨Z2074,(R Z5621 u120 120),Z2074,Z2074⟩,⟨(R u103 Z2827 103),Z6462,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4118,Z7575,(R Z617 u80 80)⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨(R u60 Z2259 60),(R Z5757 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3042,Z6735,Z3042,Z3042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3047 u124 124),Z6750,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4142,Z7606,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R Z5098 u120 120),Z1414,Z1414⟩,⟨Z2270,Z5773,Z2270,Z2270⟩⟩,⟨⟨(R u84 Z181 84),(R u64 (R u60 Z3277 60) 64),Z6965,(R u84 Z181 84)⟩,⟨(R u84 Z923 84),(R Z4736 u8 8),Z7833,(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6030,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z383,Z3531,Z7212,Z383⟩,⟨Z1125,(R Z4840 u8 8),Z1125,Z1125⟩,⟨Z1862,Z5494,Z1862,Z1862⟩,⟨(R u49 Z2586 49),Z6247,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,Z3773,(R Z7416 u80 80),Z539⟩,⟨(R u29 Z1260 29),Z4967,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2833 103),Z6472,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3064 60) 64),(R Z6785 u80 80),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4314,Z7662,(R Z721 u80 80)⟩,⟨(R u84 Z1447 84),Z5139,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2302 45),Z5809,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3337,Z7063,Z247⟩,⟨(R u84 Z972 84),(R Z4756 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1593 93),Z5293,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2453,Z6090,Z2453,Z2453⟩⟩,⟨⟨(R u65 Z441 65),Z3572,Z7268,(R u65 Z441 65)⟩,⟨Z1149,(R (R Z4864 u8 8) u120 120),Z1149,Z1149⟩,⟨Z1940,Z5523,Z1940,Z1940⟩,⟨(R Z2651 u20 20),(R Z6294 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z561,Z3840,(R Z7441 u80 80),Z561⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨Z2174,Z5665,Z2174,Z2174⟩,⟨Z2856,Z6516,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3150 93) 109),Z6825,Z88⟩,⟨(R Z774 u80 80),Z4422,Z7706,(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),Z5164,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z5862,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z290,Z3422,Z7100,Z290⟩,⟨(R u84 Z1028 84),(R Z4779 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5427 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z488,Z3620,(R Z7305 u80 80),Z488⟩,⟨Z1190,(R Z4896 u8 8),Z1190,Z1190⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5567,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2748,Z6350,Z2748,Z2748⟩⟩,⟨⟨Z577,Z3886,(R Z7480 u80 80),Z577⟩,⟨Z1359,Z5023,Z1359,Z1359⟩,⟨Z2218,Z5708,Z2218,Z2218⟩,⟨(R u60 Z2949 60),Z6638,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z3259 u128 128),Z6875,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4538 u120 120),Z7799,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5218 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z5982,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3471,Z7180,(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1070 93),(R Z4817 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1829 34),Z5459,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2527 49),Z6202,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z508,Z3715,Z7374,Z508⟩,⟨(R (R Z1224 u8 8) u20 20),Z4923,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5601,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2785,Z6426,Z2785,Z2785⟩⟩,⟨⟨Z600,Z4054,Z7540,Z600⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z5737,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2995 u124 124),Z6683,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3051,Z6757,(R u65 Z20 65)⟩,⟨Z682,(R Z4174 u120 120),Z7614,Z682⟩,⟨(R u60 Z1420 60),Z5116,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2277,(R Z5779 u120 120),Z2277,Z2277⟩⟩,⟨⟨(R u84 Z186 84),(R u64 (R u60 Z3281 60) 64),Z6984,(R u84 Z186 84)⟩,⟨Z928,(R Z4740 u8 8),Z7843,Z928⟩,⟨(R u29 Z1565 29),Z5261,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6046,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z392,Z3540,Z7230,Z392⟩,⟨Z1134,(R Z4848 u8 8),Z1134,Z1134⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6264,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,Z3795,(R Z7423 u80 80),Z544⟩,⟨(R u93 Z1287 93),Z4977,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5646,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,Z6482,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3068 60),(R Z6790 u80 80),(R u1 Z41 1)⟩,⟨Z732,Z4350,Z7667,Z732⟩,⟨(R u84 Z1456 84),(R Z5144 u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2306 45),Z5816,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3352,(R Z7069 u80 80),(R Z270 u8 8)⟩,⟨(R u84 Z1016 84),(R Z4761 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨Z2472,Z6108,Z2472,Z2472⟩⟩,⟨⟨Z455,Z3582,Z7278,Z455⟩,⟨Z1158,(R (R Z4872 u8 8) u120 120),Z1158,Z1158⟩,⟨Z1966,Z5532,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6307 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,Z3866,(R Z7464 u80 80),Z565⟩,⟨Z1333,Z5005,Z1333,Z1333⟩,⟨(R Z2184 u98 98),Z5670,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2860 64),Z6528,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3183,Z6834,(R u1 Z99 1)⟩,⟨Z781,Z4446,Z7710,Z781⟩,⟨(R u93 Z1493 93),Z5176,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z5871 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z294,Z3434,Z7145,Z294⟩,⟨(R u84 Z1032 84),(R Z4799 u8 8),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5439 u120 120),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2511 113),Z6162,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z496,Z3639,Z7324,Z496⟩,⟨Z1195,(R Z4903 u8 8),Z1195,Z1195⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5579,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2757,Z6374,Z2757,Z2757⟩⟩,⟨⟨Z581,(R Z3990 u8 8),Z7489,Z581⟩,⟨Z1370,Z5028,Z1370,Z1370⟩,⟨(R u99 Z2223 99),(R Z5713 u120 120),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z2961 60),Z6656,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u64 (R u60 Z3265 60) 64),(R Z6902 u80 80),(R Z163 u8 8)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4654,Z7806,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z5229,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6000,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z331,Z3493,(R Z7189 u80 80),Z331⟩,⟨(R u93 Z1083 93),(R Z4824 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1833 34),Z5467,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z512,Z3722,Z7383,Z512⟩,⟨Z1229,Z4928,Z1229,Z1229⟩,⟨(R u103 Z2058 103),Z5606,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2796,Z6434,Z2796,Z2796⟩⟩,⟨⟨Z607,Z4074,Z7546,Z607⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨Z2249,Z5742,Z2249,Z2249⟩,⟨(R u60 Z3003 60),Z6694,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3056 60),Z6761,(R u65 Z25 65)⟩,⟨Z694,Z4198,Z7625,Z694⟩,⟨(R u60 Z1429 60),Z5122,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,(R Z5785 u120 120),Z2286,Z2286⟩⟩,⟨⟨(R u1 Z195 1),Z3317,Z7012,(R u1 Z195 1)⟩,⟨(R Z957 u20 20),(R Z4746 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1569 29),Z5266,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z6060,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3547,Z7234,(R Z401 u80 80)⟩,⟨Z1140,(R Z4853 u8 8),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5510,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6274,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z548,Z3811,(R Z7429 u80 80),Z548⟩,⟨Z1307,Z4981,Z1307,Z1307⟩,⟨(R u34 Z2145 34),Z5653,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u64 Z2848 64),Z6488,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u60 Z3072 60),Z6803,(R u34 (R u1 Z45 1) 34)⟩,⟨Z745,Z4370,Z7671,Z745⟩,⟨(R u29 Z1473 29),Z5150,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5845,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3359,(R Z7078 u80 80),Z281⟩,⟨(R u84 Z1020 84),(R Z4767 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u64 Z1626 64),Z5305,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6122,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z469,Z3593,Z7285,Z469⟩,⟨Z1169,(R (R Z4885 u8 8) u120 120),Z1169,Z1169⟩,⟨(R Z1973 u98 98),(R Z5538 u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2714 113),(R Z6326 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z3876,(R Z7469 u80 80),Z569⟩,⟨Z1349,Z5011,Z1349,Z1349⟩,⟨(R Z2188 u98 98),Z5692,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2921 113),Z6610,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3207 u128 128),Z6858,(R u65 Z116 65)⟩,⟨Z789,Z4466,Z7716,Z789⟩,⟨(R u93 Z1497 93),(R Z5183 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z5954,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3455,Z7153,Z298⟩,⟨(R u84 Z1036 84),(R Z4804 u8 8),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5445,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2517 113),(R Z6175 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z500,Z3675,Z7338,Z500⟩,⟨Z1199,Z4910,Z1199,Z1199⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5587,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2777,Z6390,Z2777,Z2777⟩⟩,⟨⟨Z585,(R Z4006 u8 8),Z7505,Z585⟩,⟨Z1380,Z5040,Z1380,Z1380⟩,⟨(R u99 Z2230 99),Z5720,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2979,Z6664,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u64 (R u60 Z3269 60) 64),(R Z6934 u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z901,(R Z4694 u120 120),Z7815,Z901⟩,⟨(R u93 Z1530 93),Z5237,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z6008,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3500,(R Z7195 u80 80),(R u103 Z336 103)⟩,⟨Z1101,(R Z4829 u8 8),Z1101,Z1101⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6223,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z519,Z3739,Z7395,Z519⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨(R u103 Z2065 103),Z5615,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2811 u39 39),Z6444,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z614 u80 80),Z4102,Z7559,(R Z614 u80 80)⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2255,(R Z5748 u120 120),Z2255,Z2255⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z3060 60),Z6776,(R u65 Z31 65)⟩,⟨Z715,Z4218,Z7639,Z715⟩,⟨(R u84 Z1441 84),Z5127,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2294 u124 124),Z5800,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3321,Z7029,(R u65 Z227 65)⟩,⟨(R u84 Z967 84),(R Z4751 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1583 93),Z5275,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6080,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3566,Z7243,(R u1 Z408 1)⟩,⟨Z1145,(R Z4858 u8 8),Z1145,Z1145⟩,⟨(R u34 Z1931 34),(R Z5517 u120 120),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6283,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z556,Z3821,(R Z7436 u80 80),Z556⟩,⟨Z1318,Z4990,Z1318,Z1318⟩,⟨Z2159,Z5658,Z2159,Z2159⟩,⟨Z2852,Z6508,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3124 29) 45),Z6821,(R u65 Z66 65)⟩,⟨Z750,Z4402,Z7679,Z750⟩,⟨(R u93 Z1485 93),Z5156,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z5853 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z286,Z3385,Z7087,Z286⟩,⟨(R u84 Z1024 84),(R Z4773 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1654 u128 128),Z5312,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2491 49),Z6142,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z477,Z3613,(R Z7299 u80 80),Z477⟩,⟨Z1180,(R (R Z4890 u8 8) u120 120),Z1180,Z1180⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5549,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2731,(R Z6338 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z573,Z3880,(R Z7474 u80 80),Z573⟩,⟨Z1355,Z5016,Z1355,Z1355⟩,⟨Z2212,Z5700,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6622,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3216 64),Z6864,(R u65 Z126 65)⟩,⟨(R Z798 u8 8),Z4510,Z7725,(R Z798 u8 8)⟩,⟨(R u29 Z1501 29),(R Z5189 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5968,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z317,Z3462,Z7160,Z317⟩,⟨(R u84 Z1040 84),(R Z4811 u8 8),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5453,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2523 49),Z6186,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z504,Z3707,Z7350,Z504⟩,⟨Z1205,Z4916,Z1205,Z1205⟩,⟨Z2042,Z5596,Z2042,Z2042⟩,⟨(R Z2781 u120 120),Z6418,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z593,(R (R Z4034 u8 8) u120 120),Z7509,Z593⟩,⟨Z1384,Z5045,Z1384,Z1384⟩,⟨(R u99 Z2235 99),Z5732,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2991,Z6678,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R u64 Z3273 64),(R Z6944 u80 80),(R u84 Z175 84)⟩,⟨Z908,(R Z4718 u120 120),Z7821,Z908⟩,⟨(R u93 Z1534 93),Z5245,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6018,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z346 103),Z3506,(R Z7200 u80 80),(R u103 Z346 103)⟩,⟨Z1114,(R Z4836 u8 8),Z1114,Z1114⟩,⟨(R u99 Z1852 99),Z5489,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2575,Z6238,Z2575,Z2575⟩⟩,⟨⟨Z533,Z3759,(R Z7406 u80 80),Z533⟩,⟨(R u84 Z1244 84),Z4961,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2082 u120 120),Z5623,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2828,Z6464,Z2828,Z2828⟩⟩,⟨⟨Z618,Z4122,Z7580,Z618⟩,⟨Z1410,Z5088,Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z5759,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3043,Z6736,Z3043,Z3043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3048 u124 124),Z6752,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4150,Z7608,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,Z5100,Z1416,Z1416⟩,⟨Z2272,(R Z5775 u120 120),Z2272,Z2272⟩⟩,⟨⟨(R u84 Z183 84),(R u64 Z3278 64),Z6974,(R u84 Z183 84)⟩,⟨(R u84 Z924 84),(R Z4737 u8 8),Z7834,(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),(R Z5254 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6034,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z385,Z3533,Z7219,Z385⟩,⟨Z1128,(R Z4844 u8 8),Z1128,Z1128⟩,⟨Z1863,(R Z5495 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6248,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z541,Z3774,(R Z7418 u80 80),Z541⟩,⟨(R u29 Z1267 29),Z4968,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),(R Z5639 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2835 u120 120),Z6474,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3065 60) 64),(R Z6786 u80 80),(R u1 Z38 1)⟩,⟨Z722,Z4318,Z7663,Z722⟩,⟨(R u84 Z1450 84),Z5141,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z5810,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z257,Z3339,Z7064,Z257⟩,⟨Z979,(R Z4757 u8 8),Z979,Z979⟩,⟨(R u93 Z1594 93),(R Z5294 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2455 64),Z6094,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3574,Z7269,(R u65 Z446 65)⟩,⟨Z1151,(R Z4866 u8 8),Z1151,Z1151⟩,⟨(R u34 Z1943 34),Z5526,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u84 Z2664 84),(R Z6298 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z562,Z3854,(R Z7442 u80 80),Z562⟩,⟨Z1328,(R Z4998 u120 120),Z1328,Z1328⟩,⟨Z2175,Z5666,Z2175,Z2175⟩,⟨(R u64 Z2857 64),Z6518,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 (R u93 Z3151 93) 109),Z6826,(R u1 Z89 1)⟩,⟨Z776,Z4430,Z7707,Z776⟩,⟨(R u93 Z1490 93),Z5172,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z5864 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z291,Z3427,Z7102,Z291⟩,⟨(R u84 Z1029 84),(R (R Z4780 u8 8) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1723 34),Z5432,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3632,Z7308,Z489⟩,⟨Z1191,(R Z4897 u8 8),Z1191,Z1191⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5568 u120 120),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2749,Z6354,Z2749,Z2749⟩⟩,⟨⟨Z578,(R Z3974 u8 8),(R Z7481 u80 80),Z578⟩,⟨Z1360,Z5024,Z1360,Z1360⟩,⟨Z2219,Z5710,Z2219,Z2219⟩,⟨(R u60 Z2950 60),Z6644,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z141,(R Z3260 u128 128),Z6876,Z141⟩,⟨(R u49 (R u1 Z846 1) 49),Z4546,Z7800,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5220,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z5986,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3488,Z7183,(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1076 93),(R Z4819 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1830 34),(R Z5460 u120 120),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6206,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z509,Z3716,Z7375,Z509⟩,⟨(R (R Z1226 u8 8) u20 20),Z4925,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5602,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2786 u120 120),Z6428,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z601,Z4062,Z7542,Z601⟩,⟨Z1395,(R Z5052 u120 120),Z1395,Z1395⟩,⟨Z2246,Z5738,Z2246,Z2246⟩,⟨(R Z2996 u124 124),Z6684,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3053 60) 64),Z6758,(R u65 Z21 65)⟩,⟨Z684,Z4182,Z7616,Z684⟩,⟨(R u60 Z1423 60),Z5117,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2279,Z5781,Z2279,Z2279⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (R u60 Z3282 60) 64),Z6987,(R u84 Z187 84)⟩,⟨Z934,(R Z4741 u8 8),Z7844,Z934⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6050,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z395,Z3542,Z7231,Z395⟩,⟨Z1135,(R Z4849 u8 8),Z1135,Z1135⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z5504 u120 120),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6268,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z545,Z3799,(R Z7426 u80 80),Z545⟩,⟨(R u93 Z1292 93),Z4978,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),(R Z5648 u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u64 Z2845 64),Z6484,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u64 (R u60 Z3069 60) 64),(R Z6791 u80 80),(R u34 (R u1 Z42 1) 34)⟩,⟨Z733,(R Z4354 u120 120),Z7668,Z733⟩,⟨(R Z1462 u124 124),Z5146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2307 45),Z5838,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z275,Z3353,(R Z7070 u80 80),Z275⟩,⟨(R u84 Z1017 84),(R Z4763 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1623,(R Z5299 u120 120),Z1623,Z1623⟩,⟨(R Z2482 u128 128),(R Z6110 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z459,Z3585,Z7280,Z459⟩,⟨Z1160,(R Z4874 u8 8),Z1160,Z1160⟩,⟨Z1970,Z5533,Z1970,Z1970⟩,⟨Z2705,(R Z6308 u80 80),Z2705,Z2705⟩⟩,⟨⟨Z566,Z3868,(R Z7465 u80 80),Z566⟩,⟨Z1343,Z5007,Z1343,Z1343⟩,⟨Z2185,Z5671,Z2185,Z2185⟩,⟨Z2893,Z6602,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3201,Z6836,(R u1 Z100 1)⟩,⟨Z783,Z4450,Z7712,Z783⟩,⟨(R u93 Z1494 93),Z5177,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z5879,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z295,Z3451,Z7146,Z295⟩,⟨(R u84 Z1033 84),(R Z4800 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5441,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2512 113),Z6164,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z497,Z3641,Z7329,Z497⟩,⟨Z1196,Z4904,Z1196,Z1196⟩,⟨(R u103 Z2019 103),Z5580,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨Z582,(R Z3994 u8 8),Z7493,Z582⟩,⟨Z1374,Z5036,Z1374,Z1374⟩,⟨(R u99 Z2224 99),Z5715,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z2962 60),Z6658,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u64 Z3266 64),Z6912,(R (R Z164 u8 8) u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4666,Z7808,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5230,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6002,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3495,(R Z7190 u80 80),(R u103 Z333 103)⟩,⟨Z1091,(R Z4825 u8 8),Z1091,Z1091⟩,⟨(R u34 Z1834 34),(R Z5469 u120 120),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6214,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z513,Z3729,Z7386,Z513⟩,⟨Z1230,Z4932,Z1230,Z1230⟩,⟨(R u103 Z2060 103),Z5610,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2802,Z6438,Z2802,Z2802⟩⟩,⟨⟨Z611,Z4082,Z7547,Z611⟩,⟨Z1402,Z5063,Z1402,Z1402⟩,⟨(R u60 Z2250 60),(R Z5743 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3005 60),Z6696,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3057 60) 64),Z6771,(R u65 Z26 65)⟩,⟨Z695,Z4202,Z7635,Z695⟩,⟨(R u60 Z1432 60),(R Z5123 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2291 u124 124),Z5788,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3318,Z7013,(R u1 Z206 1)⟩,⟨(R Z958 u20 20),(R (R Z4747 u8 8) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1580 93),Z5267,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6070,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z402,Z3550,Z7235,Z402⟩,⟨Z1142,(R Z4854 u8 8),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5512,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,Z3813,(R Z7430 u80 80),Z550⟩,⟨Z1309,Z4986,Z1309,Z1309⟩,⟨(R u34 Z2150 34),Z5654,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u64 Z2849 64),Z6502,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3076 60),Z6806,(R u65 Z62 65)⟩,⟨Z746,Z4374,Z7673,Z746⟩,⟨(R u29 Z1477 29),Z5152,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z5846,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z282,Z3373,(R Z7080 u80 80),Z282⟩,⟨(R u84 Z1021 84),(R Z4769 u8 8),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1627,Z5306,Z1627,Z1627⟩,⟨(R (R Z2486 u80 80) u128 128),Z6126,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z471,Z3594,Z7290,Z471⟩,⟨Z1170,(R Z4887 u8 8),Z1170,Z1170⟩,⟨Z1974,Z5541,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z6328 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z570,Z3877,(R Z7470 u80 80),Z570⟩,⟨Z1352,Z5012,Z1352,Z1352⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6612,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3208 u128 128),Z6859,(R u65 Z117 65)⟩,⟨Z790,Z4474,Z7720,Z790⟩,⟨(R u93 Z1498 93),Z5185,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z5958,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z299,Z3456,Z7154,Z299⟩,⟨(R u84 Z1037 84),(R Z4806 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5449,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2519 113),Z6178,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,Z3691,Z7340,Z501⟩,⟨Z1200,Z4911,Z1200,Z1200⟩,⟨(R u103 Z2027 103),Z5588,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2778,Z6394,Z2778,Z2778⟩⟩,⟨⟨Z588,(R Z4013 u8 8),Z7506,Z588⟩,⟨Z1381,Z5041,Z1381,Z1381⟩,⟨Z2231,(R Z5721 u120 120),Z2231,Z2231⟩,⟨Z2982,Z6666,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z172,(R u64 (R u60 Z3270 60) 64),(R Z6935 u80 80),Z172⟩,⟨(R Z904 u20 20),Z4702,Z7818,(R Z904 u20 20)⟩,⟨(R u93 Z1531 93),Z5240,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6010,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3501,(R Z7196 u80 80),(R u103 Z341 103)⟩,⟨Z1107,(R Z4831 u8 8),Z1107,Z1107⟩,⟨(R u99 Z1849 99),Z5479,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2553 113),Z6224,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z522,Z3741,(R Z7399 u80 80),Z522⟩,⟨(R u84 Z1238 84),Z4956,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2067,Z5616,Z2067,Z2067⟩,⟨(R Z2812 u39 39),Z6450,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z615,(R Z4106 u120 120),Z7570,Z615⟩,⟨Z1407,(R Z5069 u120 120),Z1407,Z1407⟩,⟨(R u60 Z2256 60),(R Z5749 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3037,Z6723,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u60 Z3061 60),Z6777,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z718 u80 80),Z4234,Z7640,(R Z718 u80 80)⟩,⟨Z1442,Z5128,Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z5801,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,(R Z7038 u80 80),(R u65 Z232 65)⟩,⟨(R u84 Z968 84),(R Z4753 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1590 93),Z5276,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6082,Z2435,Z2435⟩⟩,⟨⟨Z429,Z3568,Z7245,Z429⟩,⟨Z1146,(R Z4859 u8 8),Z1146,Z1146⟩,⟨(R u34 Z1935 34),Z5519,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2628,Z6284,Z2628,Z2628⟩⟩,⟨⟨Z557,Z3823,(R Z7437 u80 80),Z557⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨Z2165,(R Z5659 u120 120),Z2165,Z2165⟩,⟨Z2853,Z6510,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3125 29) 45),Z6822,(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R Z4406 u120 120),Z7680,(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5856,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z287,Z3405,Z7088,Z287⟩,⟨(R u84 Z1025 84),(R Z4774 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5422,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),Z6146,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z478,Z3614,(R Z7300 u80 80),Z478⟩,⟨Z1184,(R Z4892 u8 8),Z1184,Z1184⟩,⟨(R u103 Z2006 103),Z5554,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2734,(R Z6340 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z574,Z3881,(R Z7475 u80 80),Z574⟩,⟨Z1356,(R Z5017 u120 120),Z1356,Z1356⟩,⟨(R Z2214 u35 35),Z5701,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u113 Z2939 113),Z6630,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3237,Z6866,(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z799 u8 8),Z4514,Z7730,(R Z799 u8 8)⟩,⟨(R u29 Z1502 29),Z5192,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R Z5970 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3463,Z7163,(R Z321 u8 8)⟩,⟨(R u84 Z1041 84),(R Z4812 u8 8),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5454,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2524 49),Z6188,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z505,Z3708,Z7351,Z505⟩,⟨Z1210,(R Z4917 u120 120),Z1210,Z1210⟩,⟨Z2044,Z5597,Z2044,Z2044⟩,⟨(R Z2782 u120 120),Z6420,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z594,(R Z4042 u8 8),Z7510,Z594⟩,⟨Z1385,Z5046,Z1385,Z1385⟩,⟨Z2238,Z5733,Z2238,Z2238⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u64 Z3274 64),Z6952,(R u84 Z177 84)⟩,⟨(R u84 Z920 84),Z4730,Z7824,(R u84 Z920 84)⟩,⟨(R u93 Z1535 93),Z5247,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6020,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z347,Z3527,Z7203,Z347⟩,⟨Z1117,(R Z4837 u8 8),Z1117,Z1117⟩,⟨(R u99 Z1853 99),(R Z5490 u120 120),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z534,Z3763,(R Z7408 u80 80),Z534⟩,⟨(R Z1251 u120 120),(R Z4962 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6466,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4130,Z7581,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5091,Z1411,Z1411⟩,⟨(R u60 Z2262 60),Z5760,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3044,Z6743,Z3044,Z3044⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38912 ok38912)
