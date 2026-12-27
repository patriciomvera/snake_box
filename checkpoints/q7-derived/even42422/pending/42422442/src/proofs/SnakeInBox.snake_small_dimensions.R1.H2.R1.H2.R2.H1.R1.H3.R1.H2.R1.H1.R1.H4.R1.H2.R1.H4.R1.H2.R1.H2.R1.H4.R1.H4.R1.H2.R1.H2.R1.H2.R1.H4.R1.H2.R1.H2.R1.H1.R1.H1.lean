import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720445434319454270) (lf 8781623046772594769956) (lf 57349)) (node (lf 972878684850651272) (lf 918823944785068062) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499739) (lf 8264961087021922041886) (lf 499739) (lf 499739)) (node (lf 48933972287513) (lf 82472499068936) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222821) (lf 7895891089861657165840) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 7896107282434980642868) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 7231862344203410636812) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603766799) (lf 3539291) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 105563317338136) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 882790748645785614) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 918823943845543952) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 11678318638) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1098968479434702884) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 11812208688) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1204359) (lf 3178761) (lf 891809491833110576) (lf 1204359)) (node (lf 303139) (lf 112163273637964) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 900815594260594734) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 7305703361494888349704) (lf 778267) (lf 778267))) (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020251147) (lf 7379409277394614468624) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 8560081960708442816524) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 3260777) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227842879504) (lf 774711505085366296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15772262603) (lf 891794094777655316) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 882786899415564308) (lf 1908937) (lf 1908937))) (node (node (lf 47832447049751) (lf 1008913529116033048) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712273) (lf 1044931880975925296) (lf 1712273) (lf 1712273)) (node (lf 16443662547) (lf 130855172161606) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 7969930296323065118788) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 878301994975412276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516151) (lf 1008916278968844360) (lf 516151) (lf 516151)) (node (lf 6510321749) (lf 8707754990291166740488) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 6641611572038928285712) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 1098963530357309448) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 90169483231246) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398537) (lf 3228021) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 7895990173451506008088) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947084) (lf 972862741730230294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 6789140491931134230550) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7895918115861830975622) (lf 12215148598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1107993270875504708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896983) (lf 135255903092846) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1062958372301406278) (lf 1006706695)) (node (lf 127005875364007) (lf 112163272949836) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601584) (lf 7379508373079091216430) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 14967038111) (lf 666609719254876172) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797105876965343236) (lf 3178833) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 7379562399781945344016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 936825693675937804) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 7969732108252646506510) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248256140) (lf 3539327) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 14496784472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 1597524) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 13690896460) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 118755846455323) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443449529) (lf 9076590807967389319204) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 155655) (lf 8657838145) (lf 9076843009546522525732) (lf 155655)) (node (lf 1269907) (lf 963877533244899358) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 900806792530427934) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438467608) (lf 101164197019656) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 95667175669776) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 8265105214304626065460) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062288) (lf 8560027917512914272268) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 117657945423896) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311039013001) (lf 1044920335231418382) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 98966248267922) (lf 963877532305375248) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702322458773) (lf 13423149128) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 882796796832153638) (lf 53331750363153) (lf 53331750363153)) (node (lf 15638077617) (lf 135252279214136) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8707836077074692112432) (lf 1335435)) (node (lf 1400995) (lf 123158389915744) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 819754099502661684) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 7231952413996934955016) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3506491) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 783718703803252752) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 698136016694919176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 864783497632940056) (lf 97318524526737) (lf 97318524526737)) (node (lf 1679437) (lf 972862741596012564) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1098959681529741332) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 1376419) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 105564793733166) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 882806692436803640) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 127557308317776) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 8707836088069808390212) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 107214598209590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 1008923975550238806) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 936823497874341896) (lf 1810637) (lf 1810637))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 783705505637187600) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745223) (lf 666609712476880908) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 108861181181966) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3252619) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 7527082313574408159256) (lf 12953460881) (lf 12953460881)) (node (lf 130305886871693) (lf 11006148635) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 8560027923010472411158) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 12214501430) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 1044943975603830854) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 16509829238) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 972891877311971408) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 123158389325908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118384) (lf 819750795330633774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 70925010329689) (lf 96766418878476) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 112709673787525) (lf 3375445) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 7527172381168909221904) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 1044920335097200652) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 738668412804562958) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 684626312694005776) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 11275583518) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027382927) (lf 16509747227) (lf 14027382927) (lf 14027382927)) (node (lf 1958123) (lf 130852890460196) (lf 1958123) (lf 1958123))) (node (node (lf 101715094462601) (lf 15033172035) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703145) (lf 15033172052) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076770979996205891734) (lf 78074452492296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306548920) (lf 7969822192339821985828) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 891803994274971686) (lf 286739)) (node (lf 10551960982613777399822) (lf 98967322124340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 783720904437121068) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 135249057988616) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289417) (lf 109960827043856) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 963870381587464246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 9076536751577721241612) (lf 942181) (lf 942181))) (node (node (lf 96216999387275) (lf 3539297) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 6420178589958019465240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7969930299079227113608) (lf 698140415546802196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353597059760200) (lf 6493992585651732906004) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 15033761888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791027728) (lf 1044926383417786406) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 130857723101360) (lf 118760409858116) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 900814494413422636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548461) (lf 900819992307105846) (lf 1548461) (lf 1548461)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370117) (lf 3408193) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 963862688898400272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 747682759421771784) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 891789700623810572) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3211631) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702697) (lf 1008898685709058072) (lf 11879702697) (lf 11879702697)) (node (lf 51132727140421) (lf 10066550806) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 118757322850326) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 11543273516) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 117659421818926) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1071957876786708536) (lf 16309215443) (lf 16309215443)) (node (lf 2007283) (lf 127557845188696) (lf 2007283) (lf 2007283)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 1071964472044535876) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 107215269298240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 7379508371979579588652) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 972852294893371400) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 7379508356586416799760) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 10403020812) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 3557187603) (lf 7527091320773662916632) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629957) (lf 11812429872) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 7674728322658879438870) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759301641) (lf 13422362691) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405154423445291032) (lf 112163071557696) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 103366625961301253300994070) (lf 972891879123910736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 7969741127546529169444) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764917767) (lf 3227943) (lf 1098997064925085784) (lf 4764917767)) (node (lf 92919941079177) (lf 756688309945827344) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624272048) (lf 900815588623450158) (lf 106115624272048) (lf 106115624272048)) (node (lf 106390194929471084095537232) (lf 114358605185036) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61027123585063) (lf 918813494458548240) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 666610811988508686) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 882783600880680974) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 107213659176976) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 100066161770526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 747687708499165220) (lf 14966907023) (lf 14966907023)) (node (lf 1958063) (lf 108862791794726) (lf 1958063) (lf 1958063))) (node (node (lf 119307280490633) (lf 878297595452440606) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 810740302507048990) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 6789068426640514777096) (lf 53332287348821) (lf 53332287348821)) (node (lf 15906611389) (lf 7969876235535350530084) (lf 15906611389) (lf 15906611389))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7969876242132420296752) (lf 1204357)) (node (lf 999886538786652302) (lf 109962438402120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 963864889532268588) (lf 1466523) (lf 1466523)) (node (lf 14564270233) (lf 7969732104954111623176) (lf 14564270233) (lf 14564270233))) (node (node (lf 9740205143287027277830) (lf 3522871) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8560081976655523119240) (lf 123154966773776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 918844288368394372) (lf 8265042170506912530496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843811) (lf 7231916387398939181068) (lf 843811) (lf 843811))) (node (node (lf 96217938927759) (lf 3342691) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 7379409281792660979736) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443753096) (lf 792714901499109396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908967) (lf 8560027921910960783380) (lf 1908967) (lf 1908967))) (node (node (lf 47830836387863) (lf 900809545872900120) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 105564659515436) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712329) (lf 882802294390292528) (lf 1712329) (lf 1712329)) (node (lf 7852679219) (lf 114362497499206) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 900815593925050414) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 1008911880922333248) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 882780302345797640) (lf 1728667) (lf 1728667))) (node (node (lf 110512261177481) (lf 3522881) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 6715389541134645952528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 936833943771676680) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 81373390077966) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398543) (lf 3342703) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766697) (lf 6715398552731947221016) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 792718756635082774) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 135249997512726) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488007) (lf 13087653934) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 972885282054144068) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 135255500439656) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 936857582734803014) (lf 13221666949)) (node (lf 96218610196615) (lf 109962102210632) (lf 96218610196615) (lf 96218610196615)) (node (lf 70922862534705) (lf 8265006130714777223212) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321431) (lf 78074720927756) (lf 15101321431) (lf 15101321431))) (node (node (lf 42332338626565) (lf 3375437) (lf 42332338626565) (lf 42332338626565)) (node (lf 6936768500368374268044) (lf 7379517363785671557136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 828747552983023628) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 6125057700878335901710) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 3383707) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308936883) (lf 7527136356769936703512) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 13288128539) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 96768029491236) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945329673) (lf 13691805772) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974313) (lf 112163608428616) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 1107999867945271376) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798361) (lf 7305703376888051138596) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 6715299469142098378768) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 7379517383576880857140) (lf 581699) (lf 581699)) (node (lf 12987084341976450662480) (lf 135249326424076) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 918828891648401540) (lf 3277145) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 94568200896536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 738675560569667598) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7674521155976508391444) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 878297594512916496) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 10603888670) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071971074081079438) (lf 891802896575283236) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040960209) (lf 107763951239216) (lf 16040960209) (lf 16040960209))) (node (node (lf 972861642219094152) (lf 900806791724818462) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416524441) (lf 7379481342685233922078) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348761) (lf 7969660047360073564168) (lf 53332287348761) (lf 53332287348761)) (node (lf 15839494332) (lf 8560181053094384680996) (lf 15839494332) (lf 15839494332)))))) (node (node (node (node (node (lf 90117) (lf 1720445434319323198) (lf 9076770951952484466724) (lf 90117)) (node (lf 1269787) (lf 918841536971112478) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 7527136360068471586846) (lf 516123) (lf 516123)) (node (lf 53332287234073) (lf 675614719486377992) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 11208417415) (lf 3506479) (lf 11208417415) (lf 11208417415)) (node (lf 97318121808009) (lf 86871082516496) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 7305649320498383061004) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603750411) (lf 3318163) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221927) (lf 109961363914776) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 891797947900542990) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 108861583835156) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 918841536031588368) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 12080971828) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1107975678689460260) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 107764488110136) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1335431) (lf 3211529) (lf 7969930285327948841008) (lf 1335431)) (node (lf 319523) (lf 13087604820) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 918829992770109486) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 7969786148149640167432) (lf 680011) (lf 680011))) (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 7181017131) (lf 7526983229984559317008) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504451858498) (lf 918844280784126024) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 8707655913298387664908) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 1369129474381430800) (lf 783718704340123672) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1925323) (lf 891797948303196180) (lf 1925323) (lf 1925323)) (node (lf 1908905) (lf 936830094944108564) (lf 1908905) (lf 1908905))) (node (node (lf 84022336846697872777953286) (lf 10940039198) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 123156845821996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 1071953478740197424) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 135253218738246) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 98966985932852) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 1008918477992099916) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 891787501600555016) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90671650296583557193433100) (lf 6715398548333900709904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852103) (lf 1107970729612066824) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 91268994875406) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 8264925054926368129048) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827939109294114897932) (lf 1044920335768289302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639370194860736556) (lf 7231862349700968775702) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 7896026205551489900690) (lf 12214362166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 107762542444612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 15972958318) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1071965571556163654) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 963882483530252364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806492703664705568816) (lf 8264952088618760306734) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1826975) (lf 82472767504396) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 7527136352371890192400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485877828) (lf 936833944040112140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 8560027918612425900046) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256136) (lf 107212047671312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579237) (lf 918817892505059352) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027415751) (lf 15570526312) (lf 14027415751) (lf 14027415751)) (node (lf 7449960495) (lf 118758262374436) (lf 7449960495) (lf 7449960495))) (node (node (lf 84122774184073) (lf 14362001475) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 117661435084876) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061571270) (lf 1071984265065775208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 15638143161) (lf 792723702961012772) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 1044925282094219300) (lf 286727)) (node (lf 1269899) (lf 94569275613228) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 12691792317210304249880) (lf 114358336749576) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13745036271623) (lf 3375413) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943860034904130) (lf 7527136373262611120182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709823844560) (lf 8707601870102859120652) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 123155503644696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 1071941932995690510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 135249863294996) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 1008913528579162128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 13691584588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791060552) (lf 891803996086911014) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130857723298000) (lf 12349079608) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1597579) (lf 3326217) (lf 972874285125926960) (lf 1597579)) (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 900818892795478068) (lf 1581245) (lf 1581245)) (node (lf 1810643) (lf 7305739390291907379208) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454789) (lf 3522875) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 810740301567524880) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 698139315229851656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 7674728317161321299980) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 3309933) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 900812294651969560) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921925) (lf 1044916484389953556) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 90170020102166) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 1376323) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 109962840309806) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399313) (lf 891813891691561016) (lf 14027399313) (lf 14027399313)) (node (lf 1675403390463279156) (lf 130855843250256) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 8781623064364780814404) (lf 10000343173)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 7895990184446622285868) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 8560262102494514708488) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 7895990169053459496976) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 698139315498287116) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 114358739402766) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3277175) (lf 114908697059469) (lf 114908697059469)) (node (lf 7084346957107568115856) (lf 810731501447970840) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323589) (lf 11007123492) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 8781388851895389683734) (lf 15906726061) (lf 15906726061))) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 1071965573368102982) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 6789149506826970382372) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 1098992666878574672) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 7896071250339426730030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 70925010329681) (lf 101164465455116) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060943) (lf 900799095949033488) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1071941932861472780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 7674593210272011567118) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570224147) (lf 10939924496) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 16510050422) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 15033983072) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 123159664394326) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 639585922467348488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1108019664322756792) (lf 8560118002699601379364) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 936839990548758566) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 100066833752118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 810742502201393196) (lf 1564843) (lf 1564843)) (node (lf 14564384921) (lf 9127854088) (lf 14564384921) (lf 14564384921))) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 112159850332176) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 738667313292935180) (lf 827459) (lf 827459))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 6641539518842936737816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560226109437932765320) (lf 10403086356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760200) (lf 6789140490831622602772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17044108140563) (lf 92369916723224) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 95669054717996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 1071947981182058534) (lf 14027432137) (lf 14027432137)) (node (lf 130857454665904) (lf 127556503011396) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 1089541) (lf 3293453) (lf 8560172056890246201400) (lf 1089541)) (node (lf 10773132750418740527108) (lf 900827139401121836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 963870387090407478) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 7969876220142187741192) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111941) (lf 3440961) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 1008898685172187152) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 828747552714588168) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 7969930265536739541004) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 3244399) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 6420241640352802766872) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162629) (lf 10403102742) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 127553416003606) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 123156980039726) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 1098986069808808004) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 963877535526600768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 1062924287440945160) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 7527082309176361648144) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 738675560435449868) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 130851414065166) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316510998665) (lf 3219847) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 819738700702728216) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 12349300792) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 936831194455736342) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346057) (lf 13423370312) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405158271937331224) (lf 12885590080) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 103367511432038939215151126) (lf 1044949473161969744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 8560036937906308562980) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 1099008060041363564) (lf 4765048839)) (node (lf 128104447402149) (lf 6346364587667236257808) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115490054320) (lf 7896107279136445759534) (lf 106115490054320) (lf 106115490054320)) (node (lf 12986944728738600517712) (lf 118756651761676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 1008885487811330064) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 698139315632504846) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 972855593428254734) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 774708755769425936) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 105563719991326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 792723704772952100) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 114360350015526) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007061) (lf 878300893987373086) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 900812295054622750) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106603593) (lf 7231790284410349322248) (lf 48934106603593) (lf 48934106603593)) (node (lf 16376496348) (lf 8560172045895129923620) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8560172052492199690288) (lf 1335429)) (node (lf 999903581552459926) (lf 109962437656643) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 1008900885806055468) (lf 1400987) (lf 1400987)) (node (lf 1008925627905540248) (lf 738665114269679624) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205143287027277828) (lf 3178809) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8560118009301034123400) (lf 756691608480759824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 918839882737614912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 7305703363693911605260) (lf 942187) (lf 942187))) (node (node (lf 10671497359) (lf 3178857) (lf 10671497359) (lf 10671497359)) (node (lf 26941189365777) (lf 7526983234382605828120) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663051) (lf 792718756500865044) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9002749779680795328532) (lf 15638257833) (lf 15638257833))) (node (node (lf 47832447000599) (lf 900803493190197272) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 109962706092076) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 891809493645049904) (lf 14027399313) (lf 14027399313)) (node (lf 7986896979) (lf 118760544075846) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 7969885260326791331908) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 900827139535339566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 918844286421270600) (lf 532543) (lf 532543)) (node (lf 1663131) (lf 7674737322161552801800) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 7379472327789397770256) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 972862740790706184) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 6051198666989325418510) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686313) (lf 7084333434206809341976) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114947140) (lf 882790749182656534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162339885) (lf 10067378198) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 112162266251316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 1044942876092203076) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 15570305128) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 8560262136579375169606) (lf 13221798021)) (node (lf 127005338443943) (lf 109964249694280) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 7527172396562072010796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 81373255860236) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 7527091316375616405520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 882782497342185484) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813))) (node (node (lf 792713258540826760) (lf 3408255) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 864774696976515096) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 13288824902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 101166076067876) (lf 15906676941) (lf 15906676941))) (node (node (lf 48932092846101) (lf 688163) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974297) (lf 13422461000) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 114359612211280) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798329) (lf 7969786163542802956324) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 7084234350616960499728) (lf 101716168335497) (lf 101716168335497)) (node (lf 614467) (lf 819754093865517108) (lf 614467) (lf 614467)) (node (lf 12987084341976316444752) (lf 9396289548) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 95667712540696) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 747682759824424974) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 878307490117713936) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 117658348077086) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159822) (lf 972867689868099620) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040960177) (lf 108863462883376) (lf 16040960177) (lf 16040960177))) (node (node (lf 972878684850667668) (lf 900809546275553310) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7084382990303170461848) (lf 783713202218582046) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106505241) (lf 8559955857719852957704) (lf 48934106505241) (lf 48934106505241)) (node (lf 134156258083004) (lf 891802894763343908) (lf 134156258083004) (lf 134156258083004)))))) (node (node (node (node (node (lf 155653) (lf 1720445433782452286) (lf 972867688056160292) (lf 155653)) (node (lf 253979) (lf 89620801552414) (lf 253979) (lf 253979)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 90169080578056) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289445) (lf 11275468816) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 123709958095064) (lf 7674584201973245181964) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25840603750407) (lf 3375457) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221903) (lf 112160387203096) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 936833944174329870) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927))) (node (node (lf 810731505810817156) (lf 89619862028304) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 12215189558) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 90170356400164) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906709681) (lf 108863999754296) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1597575) (lf 3227913) (lf 936845488106897456) (lf 1597575)) (node (lf 1351843) (lf 117659019796566) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 963865989043896366) (lf 4094074925) (lf 4094074925)) (node (lf 614427) (lf 8560081958509419560968) (lf 614427) (lf 614427))) (node (node (lf 110511187370119) (lf 3440955) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 8264852992934283558928) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 963880277192114248) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 9076590794773249785868) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911367) (lf 3342697) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381414416) (lf 810740302104395800) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1663115) (lf 936830091722448916) (lf 1663115) (lf 1663115)) (node (lf 15638012073) (lf 972858891963138068) (lf 15638012073) (lf 15638012073))) (node (node (lf 84023517546404981246148614) (lf 10603749406) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 98967723868206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 1098975076504469552) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 13288603718) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 936856483223175236) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 900819991971561526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516143) (lf 117659019165780) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 7969930263337716285448) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90673421238059478307651620) (lf 7379481334988652527632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 85221279006728) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 96766553096206) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605734408) (lf 3162487) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460905) (lf 6715425574329711493144) (lf 12953460905) (lf 12953460905)) (node (lf 130305886871749) (lf 1071941933532561430) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639370194458083372) (lf 7305649325995941199894) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7896026202252887867526) (lf 13087719478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 936857584546742342) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 135256305746036) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1098987169320435782) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 117658683621460) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664571351088) (lf 7084369475098456277038) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 864770298930003984) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 972854491231772684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 9002749776382260445198) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248239752) (lf 117660831105059) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412501) (lf 7896125281440327368728) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027415695) (lf 15838961772) (lf 14027415695) (lf 14027415695)) (node (lf 7449927727) (lf 127554355527716) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639145) (lf 123158993305676) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 76974940848136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 7231952429390097743908) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 792724802472640550) (lf 548871)) (node (lf 1302559) (lf 107213927809068) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 8265042151815214858270) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 118756383326216) (lf 15101272279) (lf 15101272279))) (node (node (lf 40133315338247) (lf 3391797) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716705222793) (lf 100065222246416) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926090784102505085681668) (lf 8265006136212335362102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 8781388846397831544844) (lf 843877) (lf 843877))) (node (node (lf 9961448981879765196806) (lf 3490145) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715651750) (lf 756691609017630744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906121) (lf 1098963530759962638) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 9933160468) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 98966046916740) (lf 10939990040) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1376340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 936839992360697894) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723297968) (lf 108864805060676) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1071953476928258096) (lf 1335443)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 98967321477172) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3350935) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 864783497096069136) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 10402988040) (lf 14430052551) (lf 14430052551)) (node (lf 1892547) (lf 7969876222341210996748) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 92369177968664) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928551710789) (lf 1044920335634071572) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 108861718052886) (lf 7449960523) (lf 7449960523))) (node (node (lf 100615985504407) (lf 1597608) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206673) (lf 936849887965347896) (lf 15101206673) (lf 15101206673)) (node (lf 1675403390463148084) (lf 135253889826896) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 972885280242204740) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 918841539252813888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 8707836055084459556872) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885804043) (lf 3227975) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511141) (lf 8264925050528321617936) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 698140415009931276) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 118756785979406) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3342711) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 11141341222) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 9076536757075279380502) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 123157516910646) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 1098987171132375110) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7231871364596804927524) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 8707908156658962727000) (lf 4764852231)) (node (lf 97318121824421) (lf 83572547584016) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115624304824) (lf 8265006131814288850990) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332555800657) (lf 107761535320076) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (node (lf 25841409253391) (lf 7896107262643771342864) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 1098963530625744908) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 747675612059320334) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 1048603) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 135250937036836) (lf 1958119) (lf 1958119))) (node (node (lf 119309428007063) (lf 92369916772382) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526453) (lf 774711505488019486) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255501242552) (lf 9076626836764408348708) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 972868787567788070) (lf 1106053)) (node (lf 105014031999119) (lf 105564391891008) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 864785697729937452) (lf 1564827) (lf 1564827)) (node (lf 15101272265) (lf 7231862342004387381256) (lf 15101272265) (lf 15101272265))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6789194545579406164104) (lf 9664364560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125907840344261) (lf 900825484228100160) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 6494001588452941152268) (lf 827427) (lf 827427))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 6715326495137909162008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 738675560972320788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 197919140266056) (lf 7305649324896429572116) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 47830433718291) (lf 864774695634100248) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 1712333) (lf 1098969578946330662) (lf 1712333) (lf 1712333)) (node (lf 129757943038128) (lf 135253084520516) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8560181064089500958776) (lf 872488965)) (node (lf 10773348927599370608674) (lf 918841537910636588) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 1008906383364194358) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 8560172030501967134728) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3473729) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 6420241635954756255760) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430036103) (lf 882790748243132424) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 936825696897597452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460911) (lf 6641602569237720039448) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 738675561106538518) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 130851950936086) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1089988771729391762) (lf 936856480001851419) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 14496563288) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 7969930297422576746566) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144030826654) (lf 7527091331768779194412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376054815) (lf 1071931486695702536) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 8264952072126085890064) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 747682759690207244) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 135249460641806) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697043081) (lf 3416479) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 8264961083723387158552) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 13153894427) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 972859991474765846) (lf 1941709) (lf 1941709))) (node (node (lf 48932092846103) (lf 13691543628) (lf 48932092846103) (lf 48932092846103)) (node (lf 1405158271937314840) (lf 117660629778496) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 103367511432038939215052822) (lf 1071971070926241872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896665) (lf 747687706687225892) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222823) (lf 6420151563962208682000) (lf 101716705222823) (lf 101716705222823)) (node (lf 1597507) (lf 8265042160611307880494) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695256) (lf 127552744914956) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 918828891648401546) (lf 3539287) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91276186993368266130636814) (lf 86871619387416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 698140415144149006) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 82473304375316) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 774698305241579536) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 109961766567966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159878) (lf 828752501791981604) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 135251071254566) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007049) (lf 878301993499017246) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526441) (lf 7527046288075924013086) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603545) (lf 7305577260705321746440) (lf 48934106603545) (lf 48934106603545)) (node (lf 16376496316) (lf 882795695508586532) (lf 16376496316) (lf 16376496316))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 882802292578353200) (lf 1597573)) (node (lf 999903581552459918) (lf 109964250382408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 819750800967778350) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 747672313524437000) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3211577) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 6346391609265000529936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026930679425286276) (lf 963875879145603136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876611) (lf 7674638245168773726220) (lf 876611) (lf 876611))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 711652309645639704) (lf 35737416622097) (lf 35737416622097)) (node (lf 12175328511995280900106) (lf 828747553519894548) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908965) (lf 9076536755975767752724) (lf 1908965) (lf 1908965))) (node (node (lf 30238650327059) (lf 900827138058944536) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258023) (lf 112161729380396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843409) (lf 936845489918836784) (lf 1843409) (lf 1843409)) (node (lf 13651122103080490516530) (lf 127556637229126) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 8560181070686570725444) (lf 1409392645)) (node (lf 95119098552453) (lf 918829992434565166) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 109962437754952) (lf 4228309039) (lf 4228309039)) (node (lf 999920077649821850) (lf 7969885227341442498568) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 7527046280379342618640) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3539315) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 7379481339386699038744) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344237589254090412032012) (lf 891797948437413910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639370194860933196) (lf 6125057705276382412822) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 12080283700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 8707836089169320017990) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 963880277192015939) (lf 127005875314855) (lf 127005875314855)) (node (lf 96718788228421268288241712) (lf 8265042159511796252716) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217674757) (lf 3457357) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707655931444491223180) (lf 819734302656217104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 882790748511567884) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 7231862345302922264590) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3441023) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 7896071238244798824472) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 13959913552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 107763145932836) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846089) (lf 1335380) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639157) (lf 117661166649416) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1044953871208480856) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 8560081973902582349860) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160359) (lf 7379382255796850196496) (lf 128105521160359) (lf 128105521160359)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 6125057699778824273932) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 17043571204107) (lf 3391835) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524510351) (lf 98966247473176) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 792718756098211854) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 96766955749396) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836929063844724740) (lf 900827137522073616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065127054) (lf 1044925283906158628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040927441) (lf 114361021104176) (lf 16040927441) (lf 16040927441))) (node (node (lf 7969822186296669536392) (lf 900806791725080606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516157) (lf 810734799982854174) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 9002677715489687502856) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658018415) (lf 8560262117887677497380) (lf 8658018415) (lf 8658018415)))))) (node (node (node (node (node (lf 90119) (lf 1720439936224313406) (lf 8781695104366632828964) (lf 90119)) (node (lf 1302683) (lf 107212987596830) (lf 1302683) (lf 1302683)) (node (lf 11584834534455200006170) (lf 7527172388865490616350) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691760790363645214744) (lf 96766150443016) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 94567664025616) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 7969732107153134878732) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81604190059559036492267526) (lf 3408225) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 10201235480) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 972862741193359374) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 127553281785876) (lf 15503777959) (lf 15503777959))) (node (node (lf 83572884127876) (lf 107212048072720) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996881045) (lf 12886278208) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 792724804284579878) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906513073) (lf 114361557975096) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8560262124484747264048) (lf 1204363)) (node (lf 1368227) (lf 123156577935456) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 1008901985317683246) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287955020955674) (lf 792708309798223880) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261111943) (lf 3473723) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 774711504548495376) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 698134917183275016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 792710508821479436) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 3195245) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783085) (lf 819747501359153176) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 936833944576983060) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 1062930884510711828) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615582834835) (lf 13087522846) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 1107982275759226928) (lf 15101206733) (lf 15101206733)) (node (lf 1108019665060905138) (lf 118761215164496) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 8560262135479863541828) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 900827140072210486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516127) (lf 123156577386580) (lf 516127) (lf 516127)) (node (lf 1843421) (lf 8560226073697495678984) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90673421238059478307651596) (lf 7527055287578597376016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 698136016963354636) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 107761669537806) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3211639) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653521) (lf 7379508360984463310872) (lf 11879653521) (lf 11879653521)) (node (lf 112713566560397) (lf 1098963531296833558) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941739) (lf 7969732112650693017622) (lf 1941739) (lf 1941739))) (node (node (lf 7896026205551489900678) (lf 12885426211) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 972886381565771846) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 16375611508) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 8560262142076933308496) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 117660831105108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691389105) (lf 7379517380278345973806) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 90169349013516) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95117487743109) (lf 3293521) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 8265006115321614434320) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 972862741059141644) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 9076536752677232869390) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 684626310546522128) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 963853888913047576) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040730823) (lf 15973179502) (lf 16040730823) (lf 16040730823)) (node (lf 1648378493627318318) (lf 129753378816036) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 119307280507029) (lf 15033720928) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 14362001492) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 9076428662987640897544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306679992) (lf 7305739405685070168100) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 882796795020214310) (lf 155659)) (node (lf 10551960982613777399830) (lf 95668787241006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 918821191039942686) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 134149546344456) (lf 14564384969) (lf 14564384969))) (node (node (lf 40133852274697) (lf 3424565) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521225897) (lf 105562780467216) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 7896107283534492270646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 9002749775282748817420) (lf 876645) (lf 876645))) (node (node (lf 87420906365067) (lf 3514795) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 6346391613663047041048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769540) (lf 1107970730014720014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 197919140266084) (lf 6125057704176870785044) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 98966248267908) (lf 10201096216) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 14362673238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513254010118275088) (lf 972868789379727398) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1071986469257216176) (lf 114362363281476) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1098975074692530224) (lf 1597587)) (node (lf 29140078338053) (lf 878307491996762156) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548469) (lf 1008905283852566580) (lf 1548469) (lf 1548469)) (node (lf 1810587) (lf 7305793433487435923464) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3375425) (lf 92919001325701) (lf 92919001325701)) (node (lf 15771984011) (lf 900812294115098640) (lf 15771984011) (lf 15771984011)) (node (lf 15503794375) (lf 738675560167014408) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 7969885229540465754124) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3162479) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524493969) (lf 963862689435271192) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928551710733) (lf 1071941933398343700) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 114359276273686) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171548823) (lf 11544059948) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 11677630510) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 972878684984377400) (lf 5839167571) (lf 5839167571)) (node (lf 1675403389523623988) (lf 13959692368) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 1062957272789778500) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 105564055699520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 6715425585324827770924) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 8781623031379431981064) (lf 794719) (lf 794719))) (node (node (lf 5033287691) (lf 3260743) (lf 5033287691) (lf 5033287691)) (node (lf 97318390243469) (lf 7084360451406527102992) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 9395462156) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 11811553307) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 792716006379618326) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346069) (lf 13423108168) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 108860241657883) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 7305658340891777351716) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 1062968267906056280) (lf 2617434119)) (node (lf 101716168335525) (lf 5829855753602429288464) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115624304816) (lf 7527172397661583638574) (lf 106115624304816) (lf 106115624304816)) (node (lf 70925010280529) (lf 108861046964236) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 774698310208405636) (lf 3408215) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 8265042144118633463824) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013063) (lf 1107970729880502284) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 792711608333107214) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845511) (lf 1269888) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 11006902308) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094446217) (lf 107213659291678) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 783718704742776862) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 6051198663690790535176) (lf 1777753) (lf 1777753)) (node (lf 134155989614776) (lf 7305793448880598712356) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 7305793455477668479024) (lf 1138821)) (node (lf 855771350710796430) (lf 107215269986368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 900814494748966956) (lf 1466539) (lf 1466539)) (node (lf 15101272217) (lf 7305649318299359805448) (lf 15101272217) (lf 15101272217))) (node (node (lf 9740205143286557491204) (lf 3506487) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8560118009301034123428) (lf 117657408552976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026932878649893058) (lf 7896107289032050409536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843843) (lf 6789194529629104635916) (lf 843843) (lf 843843))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 7084261376612771282968) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769480) (lf 747682760227078164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 197919140249672) (lf 7969732111551181389844) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 30238650343447) (lf 878307490654584856) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 1107976778201088038) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 13154385988) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 936849886153408568) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 878307492130979886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 900825489865244736) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 8707745983091911983112) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3506497) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 6641602564839673528336) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486466154191170060422) (lf 891797947497889800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 972854493916626956) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3309935) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702673) (lf 7527046284777389129752) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162573) (lf 747682760361295894) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 134150485868566) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610181) (lf 936856485035114564) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007269) (lf 130857453863016) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 100617059377319) (lf 918844288233209928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1098953084459974664) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7084369458605781860368) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 792718755963994124) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 9530507278) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559501) (lf 3359103) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170899) (lf 7379562404179991855128) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629901) (lf 13154607172) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941677) (lf 91270471270436) (lf 1941677) (lf 1941677))) (node (node (lf 31337759285257) (lf 13690830915) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 123158187999296) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 1098992668690514000) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896633) (lf 7231916400593078714404) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 6641512492847125954576) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 130851279847436) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 918828891447050372) (lf 3211609) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 11275534360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 10403037198) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 6051207677487115059220) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 783715955024183312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 112160789856286) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480043151502) (lf 882795697320525860) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960233) (lf 11141120038) (lf 16040960233) (lf 16040960233))) (node (node (lf 828746454143238280) (lf 878307491057238046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 8264916051025648255006) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 7674512142180183867400) (lf 53332287348809) (lf 53332287348809)) (node (lf 16376365244) (lf 7969885242734605287460) (lf 16376365244) (lf 16376365244))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8560181059691454447664) (lf 1138823)) (node (lf 8191210140077751713934) (lf 112161461657676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 864786797241565230) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 7231916385199915925512) (lf 761931) (lf 761931))) (node (node (lf 92918464454791) (lf 3277113) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 6420178585559972954128) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878448541828) (lf 1008911876090396736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942147) (lf 7969786150348663422988) (lf 942147) (lf 942147))) (node (node (lf 96217938911371) (lf 3228009) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 7895918115857467949080) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679563) (lf 882790749048438804) (lf 1679563) (lf 1679563)) (node (lf 15638241481) (lf 738671711339446292) (lf 15638241481) (lf 15638241481))) (node (node (lf 47830836371475) (lf 89620398899224) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258007) (lf 11543412780) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206673) (lf 972874286937866288) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 891820486949388356) (lf 2483134469)) (node (lf 99517145063557) (lf 107214061338670) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 963880282695057480) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 8560181037701221892104) (lf 1810525) (lf 1810525))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 8264916043329066860560) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 1071941932593037320) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 6051207674188580175886) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398541) (lf 3195253) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 783709903683698712) (lf 12953460909) (lf 12953460909)) (node (lf 100344827885064449117683724) (lf 936833944711200790) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1639370194860933164) (lf 6493992586751244533782) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1098986071620747332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 15838740588) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3522847) (lf 972886379753832518) (lf 1105927)) (node (lf 100617059360903) (lf 963880284506996808) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705601592) (lf 8265060173910305767468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 7674512144379207122956) (lf 1827031) (lf 1827031))) (node (node (lf 9887652990688889487364) (lf 3490125) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 8264961079325340647440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 891797947766325260) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 7527172385566955733016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 14496235547) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 108862657576996) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330428896601853558792) (lf 688195) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 1071975468972752984) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 9002803831672416895012) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 684626313834856464) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 6789140486433576091660) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25839664226315) (lf 3440987) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015240155303) (lf 100065759117336) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 828747553117241358) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 101165002326036) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840614172431630340) (lf 918813493921341456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 11544100908) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978770662473870) (lf 1071946881670430756) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040927409) (lf 135251742343216) (lf 16040927409) (lf 16040927409))) (node (node (lf 972878684850667656) (lf 900827138461597726) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 53332287332377) (lf 666607520231620616) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720445434319454302) (lf 8707836070477622345764) (lf 1720445434319454302) (lf 1720445434319454302)))))))
set_option maxRecDepth 524288 in
private def p34917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c8838714a2cf21c48b2c9491071458e2ee84b6a2c3006400a81bea2bf1b9c0378252a2bb088c0b481cd072e094c425c1a510e624d442543938526143406243918726102c1c8515b840a193c223880310ba083a854c087215145660d786610bcd455e2ce8e0f8cb61a1a0e3c049017a007c07941c3838e00840e14e059bda383c1b78e04a2ab10e43288f72a2a7147c2bb515182da06128a7c6e50e25453614f82f8a2971b74124514981a203ba10ec40f0812197410e4121824200c2135c45108a609aa8a3c44f077545160b681c0a287036c5f25141915a249289fc713227b203448d4237844200fc1608236a2770fbc1c6513981a204aa89bc0d101e5424e10390930c7944d611391338e0a09aa898c6290c5a15d219cc3390d170fd4063421b8cc6086a344c68b0c521a22455c407117622aa44ac94f112944be23f86d9093d42ce22990b2a25b0fd4234512b841603c2894c91d127f254c49f42a784520a9c018510380ce440a893c39904a544962258468a2472084406c80d1192129a890c6f3094f11e4253511f8c6a15da88ec47900e612a24a1c9351285446e207841b05b1446611387010d69445e1299115a0fe2082889c27b0e0201e41334de7827e05046f35111812a218e431910f92a6208a886c91f11132524444510b8e2244261289107a0fe246a473c90311cd22164a88884a20b43cc470510388f2129c880c09521ff23244a88820a1fb11fc28190fb809e127287cc01310c2254440550f7886e1172247c477091d128e23c84a2a1eb2184879c951119143c6317863b0ab543be00380e2a1db088411b4a8180ee02fa53cca8114f2068453750eb88ee1af4268848ea1c320c443250d98a3e156a341c65b0d051e863d0863ca1930da435f8043047142de35e84d50e25226e1e8886d12a2226a85ad0b5027e04c476550b59cb204e473840f982da061a07ac0f5002e03e2850c58702853eae22890849ee73dcc33a4fa1840a10fc0cb820e9f3f1c842d287949f0f19dc7b9c4611ee3243448788b68a87081c10d453f8a7e187c2a14f2f8c8217f43384ed38ba6206c42c4ed18c921fe20c7c7f70ff21e7c36986b48313062400c818e9d9f003c00284738a6a0382238c225009a1b6c1c18287048d031e239840908e1031606380150189204602c8498901f004c408880e9d9b19dc764c8051d8f11944824853929e214a761c6cf092d3af611383af04fa09a2006c6e10e29002e031806500ce0184046813d027600347cc8ec91e5a3dec7b8830100161c143808fa31f421ff47d2486b8d7e08da005c05f21ce3e74113800b0002099c135826d07723d7c7d186bf0dc63e7a006c13d00c601840068f2f0ad23af2045c4812191003609e806700c200340458ecb216e3eaa045c00d00c215a42b38ed2801b04ec09e808d00ca018402f800b000200347be8ecb1ee60c04113870721ce42c41338fa9075e0ee413686e11f0e3d8435f886b0e263e3c48e881110c608e41b083691e0a05b402c818b03ce1fb2006c08b011a0194030805f216a00347618ec721ce15a47674ec7844e1c1c1808ecf09e209e476390e0801b42d4046806500c23b34761870b0902017c38390b1075e0ee42b4800d096e17743f64ecda16a023403280611d86017c11387071d9a09d41d782689d9b0c04383870b0902017c00684b70bba17843f64ec7a1b209a2006c22709de139c7668ec710d642840068ec10a723ae41368ed100ae0b4436b8244a1d3176c25b50e7844e1bec13c8266a1cb034c183812aa1c70d7420e50e1890213c437c84b6a1bf0d541de489da196227286ec9511235436e0b681c4a1b306cc595489f926a227a7cfc713123a2044431823705821e1c7cf4ec38ad23b0a85ac13b027a019c03090b4a1af11fc112805b0061154636a8551092d435636a8551093d434e8678712925f254449750d19a1618f2867d0cb1239433636e805b0935231648188c4a197254c43150c98bba13bc25b50c780ae0e240c5486b8dc21af4005800121421c4c06d8925046e206640c886a81ab082c06a400d8b720032862c2ff05f61072006c00d00021af43708713213a124247cc93511f142e62b485670621207e42f8677103e244242ad0b910a9430e3b08310a1831c1413450bf844e09aa85ec16d037d42ee0948310a173256448250b78ad615cc7cc50b59efa3b142b48f7aa167198c1038129043942c6113870704d542be4608831929220c2856c42b08dd428637090a0908b24d44224929929224a2855c953117d42a63838268a14f2414476c95911d921ee4aa887a91e7243c479481b903623c2852c8c5120621a2851c7270a3123de45f895311ed428600680010d7a123c84fc713213b22fc4a9891ca1370f1420b8314a13308a4115841ca12f0a9416f509588621d7c3fd5087886a421a40ec81d1082050a849c175043542461ba88b1111b2554446508f8906121431e508d869e0dd2845c5af0ba542261aa82a5085a1072843c34f074d421610381ad0435420e36c849ca103218483fc95110d941f64b0845d1173207c45c4913901a244c35048819276220243fc95910fd41ee0b68030a0f3081c10e5077915e255e4ac885490bb257c33dc90f10b911964ac895688c7255c4ac88ae87fb11941fe84628cf308143288439041d187633d861d0cf141d61e6843508c5) (ReplayFast.packedGroup 6 0x22b4415481592062052468c90311a120ce481883291bb24ec46e48d592762352420c93b1081223e4a7888e914f2554453481392aa204a46dc95511b522a64ac88a89123256444848fb926a252a472c94911c914764a9851c905f254c417480b92a2202a3cec93d0f391a8648c86a091af245c35046279202189a454c8fb0c4d229e47e86268a3b235c28e44079152101a452c8a5080d228e45384069027228c20340139026004a405c80b0025205640a8012902f205c00942cb80da0b2a1c9c1f50725469603991a4878712041e1426b844e09aa8a5c2252295444e1139112846f1b1411b512180e64482408c47f1021154623f8550a1ab11fc86a4ec388fe3b0a045c0850115439603f90e482ef08240bb42b184520ac2133c22704cd09961138264849308941244247844a091a121c22504850916112824484c7089c131449988fe126224fc47f093d12de24084b686bf08ac1af4241844a090210cc2070431087e103821e842f081c10b449b88fe126a24bc47f092d430604190c0a2bb1c0c8ae4ebd81063af2069c22901a5439e03f90e6a163021c85850cd88fe433284ac6492129492e37391b6a493153424d5247882e104c1de524584ee05340605243851a49060a980bca36f13548db523f8d1e1d9a91ec27b215148ee3cf87d084a71b9c111921b04a50b8e03c822704ee0c0413342dd85ba103417152398c5a15ea91bc6d90bd548d63b8878e91ef43ec47b860aa4670a340a680bca2fb13548be52318ece1a3c387522f829a4642916c04522f948ae371921b22ed48a627b84810bb60f0a913c62921bb18b42bb486d8dca21b486e914ea3771b548dd5089889e4222912c3610315232603c827b235921de456887690db088c23c886d1192094c25483950b8a07121d4c3a9083920e64a4883902114426111800d05d24422911c51f0abd442e11182e922154886027850322dd487e1b68b24a36f011485b909d22f921363e291b71099487604d921ba20e1c4a860c2270772430290cc6370bd91c1611383b10e0a099290bc6630a3e15d2134c22704d2099c1d490c4a35b089c8d652158b7e484e48388eb92aa23aa8bec4770d7a45f2908c27521514606032871323fe482a2dac479230105d63d0863d02ea16d2248c4770921472e11182528e63088c37391ca81a71cc4069519d84460b2c179919ca2471b94891520f825e0252899c083044e0ee4899520d8dca129a854c2272151482e01b81d9012d46062e484a891ff088c8c048f18c4e23c44a788fea1530ebc85452098dce467a903c6bd0dc21c42902c13b0129480e35d914ea35b1c148d65201a13a453a8a0c82b22821c428ffd141105547f68878096a3e707bc8f951fba22a02428b1c08522c515c62b8863ca2bb120404285e1096d3b36037915c801f003c085494d8ece1a6c3e249478c9e3b3248ac45907a50046374872b0f8a251c4a68953115a245442686a100220692493c953124d15f68c985798af218cc2be51f98d9e43f241ac951106924ce4a48932a38b0af43618539238947de442832090970e842e6884b2349473e11191cea3eb07c48f9c04b018547c643b88ad1271468636791a0a3df032408551ed823a0312450c9591142101a8cfc223233d47ae8e882caa3d34794049518d8b9246328f3c68d094d479641588ad11a6129623c84a4a31b11e48c651e38b7a30b28c6c6f3231a47861cb91a4a3bf07c402580bea33301cc8cc91a4a3bb089c85451db8c2607ea8ecc7cf0781475e0f180c2a3ab1f2435a51c980e647228ccd19910ed127623f849ca31b463425451d3894e47460859165119946be31b86330bc522fe45f895300e646ba8e7c25106462216442886ca39b01142dc81690922069445e884792a2211a34ac6950d1a472e1cb8252a37711fc02a91baa39346548c6809aa337466c04b51c78a3e15ea04dc223013547163958740a3870e140c4421b843644e28e0c1690349458e37c848109ea458a873c30121cd46fe35686af006145d623c83a122ea46948c6d18d11a146f624086cd00aa13ac8ddc555093543a624086f709ea43a217ec6eb0ecd0b2e37584a681a70bf416580d3056146e63469102a36f22b44a651b592a6245435051b3844e09a24a2c951128946c68d486b4a35f232c8905127804e03da04dc6f1224d026604c8001013546b61d88268a1b7079486d51a188fe46828d5c6f3220546a62918734a21f443c45f51a7807643ea8d0c0592341469611186f304a53af637d8ebca347116419151a18a02127288bc22303a20e5c88b8098a33f0b9c128519d91a24634128519b9056466645688d32241465e02880f8a32b11e437785c70951464e18190e6a32307d414680c4924b249443b489b872e0db444d915ea10700540129082a31f42ac465518d920621d28c5c6330ab1203640688bca3130b542aa80f2a30f1ae43895185a1e6246a8c1c2d3229146061748250a1f711dc36385b7092117ae24084ed21f517a62f486310bd545fe3cf86d90d6945f62dc8490a2f71b6487e517988fe420a8bbc3a122bd249645689250e1d3a1601c80351d0945d637785cd095145ce8a78067124645c604b8829920620a28b7c1eb00ee030a1e1c70300f612da1e0c3c108220f0a8b6c049028e44da864c2212191457e111915ea2d707140e18019023602fa8b4c2230732)) (q (ReplayFast.packedGroup 6 0x3fac8db8fe89e97026c7a08f4d00f649b48c1917f07862b44929928302a625667a580691eca3d5c7b489591eb13d2e7a48f3d1e9649a479f528380f601249494f4da5323b827a0cf6125124a949538f6095d309fc03c80c095a3399c7b08ad11e9a49f404d81f525523d047ae853515d14366941926495d33d8493e922721b22ba405a8c3a9e8301ec1e1917f23060f049558ebf1db63d0476c52ab8782254c7ad8f411ead27e608489f924dd4aa695292a79ebe12ec7ae52a580f645fc951cf5d09a23d92937d16500253d367608f611e9a2b4493792a4a52b09dc03c91e0a4f716e4575480d8dca01b4020880d24c93d3693d81ef1ec249f47a68ad124de026c2bc929d1eb602d404e816123c24a547ab527b81362b447a681fb1ec249f4937809b0af249ec95181610606444a7a6cf6115a249bc04d807b0786460c9534f41872e30c405a8ad892a73d247a08f431e9a3cf435e806b12a54a9e95181ef24a7494c7ad52a39e563d8c0348f651df63d747338f57117605a401e84770196088c941526fa33a01ec8bf926f1fe213447fe4ad195a23b0294ccebf00f60f0c8c18ee71db20e842e58c8f07ce0f02568d28925464a4494c81f103ea45ec7b0927d0af21dfc0b08ad0a54b3d8493e9291013615e43bf816125394a8e944809b250e4a640f881f522f615e47958f6124fa072456880b5013a05848f08f651df63d6c7b5889b1ead2b461c88ad11eb63bec1b68f6a8e2f246c38ac7170d1a1c5294cd287253207bc7b0927d2512026c94e80b5013a05842bc92a323c23d5a951cf5f08f24484465929f80d6088c77d8e671e5605a401e80cb101d4a667b0927d250e4a2494c8079253e02d4950d20302c14a7e04d929d95da4a6e7af8f630b923caa94cd2872512026c94bcf571eb64a5694a91991ebd4a561cb8f2aa50f013c03d9286a5270fe4060529180f645fa944c04f25124a3e367849ca51b1dfc2bc52899ec24a2403d9248a5133d849449248a51735e431e5289809e4a1e25b86a30939426e227909aa503105c1e2527f8cc6086292bc535091d479e8f3848e81374a04943807724ae45fc04d804924fe3d82943c07724ae45fc04d804f00323d848ce81eb0382071422890790cba186a942cedf09763b72941c80b11794a0603b809b003245d293fc1eb015249ec93ecec10266399a93dcaed0d062bbc57585f11ec5495e04d801900ee45d403b927b03d207ac92b8f5aa4f701dc04d8019015e45d2883d10724e549e6035810922ca21c48e591a50dce3fe293bc83910e149be26d84cf1fe5463693986bd008a247485584908137026c03b926f231a026c1498f5aa41301ac90452758dce0942473c8e7124549ce35e8710a4db1bfc25b518d80ee46340f5926d244e383c30d52719dc6131476f526d896e1bfc30d865b0af618b4343526b9dc6134476e518d813601dc935926d231a49ba882d1050b2146367b0918d1eb609ec930526d813601dc936926f818607a47ad526d851a3d6a935c09b00ee3d8425b91830dfe3d6c0f480c3051a499c7ac8ec11eca3d5c7b4926980d62562933cf6509b63d8a8b3c06b05ce09448b3810ca4cb14d487552638fde1e7c3f6409b878e01dc7b0809b22de3d8c92b917f0af24934341877f1eb23dbc063866f08b2326292bcf631ec23d9492b868309b6310492cc66f1edd495e7b284db24ad026e03b809b24b20a4413f917f24c33b047af8f571eb2497e036922ca43b487489052598136496492ecec11eca3d7c92dc06d20071b94801525980ee495e8ae918324a73b04800cf651eae40047b651a382da45d204dc07724a609fc04d81eb017e0d1c8d152558c6218dc2bb51a3a2fe04b47608f571eb23d7c03686f305ce0944438888923463dba929cf61013601dc0f580bf068e0f1c14b9251a3064922927c525006149267b284c51ebd026e1e380771ec2026c924917f249b3d8c2618f5ea4930a5c8c1918c813701dc1488277231a457404d84db1ec94916493873ca487197483c52338a6a010435e909f21d548c6085916704a146368c68ff7098a3ff2916d1210de60b9c90ec8d310ee0942901c57923c30c0c8e6c70104cd46768ce8ff709763fc28cec4cf09863fba801c4a721e6246c38a500180d645a204dcee11ffa3f44801806b2002026a8bac1c1038a11443319078a0031b9c035887511a240047fb84c5094d400683f891b10e224cc37384b70dfe45d4800518d89b6130c7fc51838e0e12da8bfc6f9096d4376081880e8d071a0c32d90dca2eb0bcc9185173839e47320bad08f02e909a613a8268a2d701f48b551698dce45a2885c4cd22e5421e373910a92b31b9c88449558dce1c524a9c6e724392546375919c909701cc425494f80e646324a5c47f2491252603f9244927b0124921493b80ea48ca49ac4c9240524660309208922f01948cf469580de1a52487c1492305243623f917e920701cc8ba490180e64782435c22110d508461028210846b088411a423b844208ea119c221046508e61108238891711dc245448d88ee1232249c477092523f61e4908684270814109420f840a083a12ac22304a90936111824c895311e4254425184460942127c223049d12ae23c84aa9177135491648999176226242fc8bb10bd210e45d884291bf243c48648ad921e237a40bc8ad102d20ee456883a9057) (ReplayFast.packedGroup 6 0x3c4207fcf6501fe0a3404d84b902de3b6476d806f0dce1cc41cb887511a2094c25c86bb0d7a3b9476e917b09da3b842da8ede82df03fc04d8f611eae203473e828d1fca1af43738069017602e405984b90e26094c915891d12360e547f690ab21e606548908e7f1fce13dc41c870302dd39f603484b90afa1cc2406c28d097213b440688731fcd20363738397101903fe07f8ec0991f246c4a9d0f3224103fe04d84b91ec203fc7a48f3d12a63d1489090f312362b4625c871492a73d2479e86e700d60a3405d80b9016612e427b84ed1e8e254c7a1870316c246dc85b83951dee247485581951cca05be0c3802702de03bc169818924760e32084c6e50212129a4fed121021343cc48d927281ff03fc084809b014e02ec05c80b3097227f47fc8fd323320e540e281c3004e198c8a9833b01e527f625c895112d3496c7e7480d80d620324a8c4b91ebe21ce8908717a1e61c5a07fc1090136029c05d80b9016612e427b84ed01fd20e67f586e71e9903fe7b08f651eae088c03586e710723fc423b86bd16c20e540e2802702ce05b478b804510e6123c45e88c120fe202c472858f01fe0942439c5290a6603cc16a8ffe90731b9c0358f5d16c246dc1ca81c502da3bea406d1cb0afb41fc38b4109851a026c05380bb09723d842be895112d220e44fe81091f9e20347e641098446042443984771fdd27f67418e7d1d02259e89086bd21e6246c8a74873819601ac92981091fde01045684839897202ec4a880a7017202cc281896710e6076c41c8e831cfa39740b689fd233120e609980cb191e3f3c787806d0dca129c8a288cd041a20e2647c1091ebd25a67f38fcb021239fa4b3cff71fa2042474349519ff23f4c0848e8890e721cc7418e7d00da4724372912112a2466474890f31d1a0e5437e891b038a24d48c3802d1d1e3a2c397890c90e704cc4b489671e2601ac9298c8f02da07141ca91cb10e6227c91283d09e2727e47ea4c8f819601ac0848f15007a323c1ca81c502ce2054767c9230e29323e01e925300d6032c09991cb10de203c0b381c1041a49e2084c06b019604cc8909199119a0e548b281c3041a04222bec28d0136029c05d80b91ec213dc276857c9817323c6058fcb1fd6492c7894c8f88ee3f4478b8e871ffa088c035803d0266032c0ca88bd1182202c4188ece9817076c7878e5d1e322ffe373923296c31af41294b199fe63f34740806b0dce472c09980cb24ed2b460ca88bd20fe202c8e5816713fb0e540e249f98cde239e2c888e70e2915f62be91a30d6f3bec7ad81db1ec515f693e917512ce25a40b3816d1eba15f47878e5d1e3201ac065804121b115f67ae896712d201142be8fd11d0e3ff40358fe88afb3d742dc8a7e8137026c03c86b70afa09fc06280c30092460c950457d8afa026c03c918324b9266e35d8712832b0104932409b9d823d5c0ca86b7013615f44cd8f2b2242234c43b86f300da27e493f83c3072a27f252ec6c7092127e65b089f9034227f612a82e71eb106560ca92911ebd266e0ca929125190f0e1e18c0b032e323a1e1c19b03322ffa0cacec1013615f40ca89fd245a1adc1e1899a93fb3d5c35b81950786031409681531ebe15f47b09121119a239473385790b1e14dc3bd8f66878706542be83c324c127e693f8b18878706542be809b051a4a5a0cac57d0d6e026c7b0807b24da0f0c06280c3025a00cc0278049009606524cdcad124d231ca0cad27f1e5601a44cd8a5d181627f40ca89f90196399a52ec0691eca3d5c0c981991cce3d741118a5d1fd3032c86c499b80d2266c7ab8e671ed24a7c06582f3106e042a639cb2b187e06645f94ad1965630fc0cd8c3092b31af484343c3813615f403d926d07863fa414689589097114410f457d8d6e3d842be884b1db201e48c1928524e2013c13f80c29097026c2be8ebf18e63d848af87e3109615f47b086b718e6026c75f915f25224a148d08ebb22f63b9476d8391039a487a425c09b0afa3afc7b08c7322be4a4494291a11d7605a476f82931db607344258ad0a2bf49c4771926b07861b9c8bd8ee71dca0e8435d892522bd15f635b916700f2460c928807904fe030c02480c50afa0582928d16700f249447b05249a4de042a8b3d24918e61f8c8b3524d809e1b3c24d51679eb64a4c924924d18e61adc04d8f5f1eae3d8479580c5025a4a343798069120221d49538f5911a245ec8d0916709563dac1c88efb0332487a949c7232491499e09c8f58a4a71b9c3798ff8a4933d84924924d80f645fc25b86a318e63d8487e92a29e9704e48b34f4185ce48c2639cf61249a01ec8bf92668d6f1adc7604ad18fb23b9a35bcc7303ea07c47a58f4115a2026c35b8f5f0fba0e447958efb1ed6494c1b68f5aa4a732042e687d91ed91ade0248f5f24a601e435b80b50af24a26380877104cd1ade03c806d1ec2030413b8f651eb21b9409c84a7119a43cc472891b0b1e49cc38885290d6e3d72929c1f5252d31ce6398ec08d6f1adc24d4c7381363d047a58c73016a3cac7af92531ec54a0e46788f90c1148b69168f3ca4a7172461f522d80d63d149168f3e98e715e493f929d24a6040494d877118e549a62288216a4a74a6c6055001872e46627a5cf41013601ec1e1917f23063d2c0fa8fe91d7e3b6c7738ee31db201bc8b44fe9a0023d6a7a6cfe51e26))) (q (q (ReplayFast.packedGroup 6 0x130c2544e838d9643b485284909d031bec3688e7fa366099c12390890489064e0c9880a95432bb453e8199154139f636e82449ccf0b3c1224e6580ee07a405e4e5d809a09026a4c6e718674324605c6bf21a52ffe40b88d309552d8603c827701792c66865823893f301ec27c80c093432114433498b809e14140604969878e0f041cb8c3292a3011c35f8711123a42ac865848f21da14a4159916c92431afc389491f8dce49ca47dc047244a08e2473c6e712d11a0e1d790b10d0647722b0c065241515762ae862d0ac12326379807305d24872246c04509191f16383811d04cd1c7e35e920103291bbe18486b78e0242fa34dc30923991a0e12b81290385068e0b481cd034516d603885b48cdb1ec435a4005800a3b02302c0410a6a1812333c675114e241a302c58f11c6238485590f323cd163603682cb05d647422c5c6310c6e15ea2bed09d0e2902c631a863b0aed026e1758766800b02c4002806d013612e47b1850d0a063d940848f5c85fb43cc086c91b0e1903fe30c80bc816300140368f61094203fc03c809b097217bc058857d0b16121c28786fb04ce46cc17283950cce0bf44648ebd1a923db494d9195021a233c47c86050b6e1632333c005094203fc7b080b10afa01e4901926685fb026c07f800509423d84058857d00f217bc2c584870a1e1bec8d9826700da089c25c8f5b24b20bf47b690c111ce3cac05b81d50d050bf67ad85ef163207240ea86b723463caa086c66f0cce19b403686ef232a171c46688cf22ca24cc47d810d02161f14067869b0f36111c453895b05fa2012341c5790d061dcc4d0871e91cf15e4341877313161c7e38f91d48b1702c404d8f5d0a0a3d922bec27f1ec902c6002806d013612e48014005800a15f47af4005800a27e47af40059ec2001404d8139097249644734005813600140588f5e8afb026c058c4f71ec5001607f8079013612e47b08951016204b4933927d1ebe47842be84f909da1c1c8ee8f6903923d947ae8267072a1b8435e82e50e1a247448d891f215624bc47288bb0ece3bec39581e31ece3cac16a8069000a162c29480f4800b161c35e891d123642ac42390eb091600142f881a481633d6404d80ff12a202c45b080ff00f215f47b0809b09723d7c27689211eb902c607f807912a24784058857913f327e404d4b619ebe27e627c8f648163026c07f807912a24784058806909723d7c2768f691eba3cac37086bd03c63bec84f88ba81633d8404d80ff12a201e48f080b1016e01e425c8f5f09da1c1c7b48f5d04ce1b8435e82e50e1a247448d891f215620d447281950216163c73380c90a5203c24a8c2771eb121ce226846e81ff3b0407f8f568b1b1f7c7b540ff813612e42c6925f01fe3d62305c6c30196010415e80e3215e123a2c6cf5701362d8407f809b09723d644068f6488e714cc875416f90e643aa07fcec11eae05bc07f847317fd12362dc848c88e7026c2868f631ec2026c25c9121119e23e4605860b119620bc27c850d12a216340a98e67019601042394951a4fa01242be802100ee3cac94d92590c1218140ea81cf0b6e3d6c77d818b070a3daa2c6cf61013612e489088cd11ca302c30589f90b1a14a429a85331cce3d9c0e3c2d5038d182e25c850d1ec6448446788f90392182c0f18f2b0b922542305d2590c1618242db85b90b8e3c6c3e98f1c981714147ae4bff813605bc5b0c4f91ebd2c668ca85c7250505be0b78f5694f3191c3f949f9a4b23d824a8d2590c1105be7b2816f12a2026a0b7cf5702de3b0249ec3ab03891cc603787309243399c460c1950a6a21ce460883991ca163a2bec049248105be04d84ed00f613dc25c8f610afa05bc49e88391ffa3fc45ff8e86907301ec49e8f5d1eca1b9c85b891d2156065493e89f91d2505be04d84ed09ee07bc0b78f628afb026c27b8f631ec2026c25c84ed00d613dc07f8873124215f40a98f650dce1c5448e891b215641fc8e58839032a39941cb8e7e90733d0c1cb8fe48afb248403d806b017a012c7b2857d1071248603d892102a6468c7b286e70e2a24748558f5d236e065472e492180d601ec05e80190092012c0e081c5041a0e5458c8b6118163a240998a7090e7026c03584ed097221cc7b28715123641fc7ad87311e5520e637388390e623d0c8db8ef690e7078c0b7cf650dce3d748db8efa81ff026c393809b1ec203fc0b784b91dc63f4c7ee925f1ff213dc7fe82e7027201ac05d80b910e63d24805866f0b22238441a907f021a09341068395032e29e2439cfd31dc63f741738139052e029c05d80b909ee13b47fe8ff310e61bb4378900720120ecc86d8f190b721dc456448739dc63f4c7ee82971e9608341f281c282df03fc14b809b1ec205bc25c892110e601a473e90031f9d248625c84f709da3a0c76c8ee11dba01bc37386bd216e48ac12989211dce23e43eb8ee51dd216dc7404e839eae01a4373880d1fb63f5c35e90b72456094c4908fe111f21f5c7ef85b71fc63a06337860b033618120b7c0ff02de026a4b4d107241105be14b84b902de25a4439ced910e63b7a4b4c9691cfb20344398fd882df029c05d80b3097213dc276816f1d7e3b647708edd0dce46dc75d816d21b60f640c5416f9eae20347ed816f1fad20362be920882df1b9c03586bd216e46dc129891b072a41fc9048f3f21b6) (ReplayFast.packedGroup 6 0x12e426684df09c236cc6db8db92162460c383808b2633176c1df531780ce4c5604a91ff24e54c4e207862f0ff14c4698882eb05ce364a988c63b0c6a18bc31c8cfb05d24342987cd8905ce3402984c20904164c22986c0b90e4a144a985d11501294c2612282250d5200c2983c43908bd4c160a7812aa6071b948815301a1a621aa516d0cb123a1c3a515c209041628b45158030a5ff025c91d8067198e15a466f50c18e0e021c860475184ae0f8c14d47498e921d4435a52fd912a22ca0ddc229044e0c2a0dbc1b7037600c297dc38925d14be615583108f7b1d3c3a386b48f6b1ed43de86b4a5ef114433081bd0a85085e22881ad042d086633081af04314bd633081af0a854bce0a1884390862442978c6370c66179a977c21125db215433a44b5866212d290cc46512ae111c96582110ec203ec2bf515b8cbe48642bf50578f7e06448ad50438b2a471a723d0431c8e130482b44b584ae0c3a08bc117096a15e22e1c5af0bea170a959c0b5068e4aca975c6290c5a4ad2973c42306324b9a974c6db04910c4e311852b0b810c3e1898413061d4b9e14f82c6a5cb1d542ac52e384ae0f02970c25725bf491c18652dd92ba200a8abc64722ad4b6e39b92d2a5b30fcc95c41778b6605da96bc3f708d94b5632392d388561fe2968c6470d094b3e03f8262a59b47742bc52cb888e4b2632b880481ab149406a52c7885611b2962c6d704890ad615a8370a5870ebc04190bca18703ec86152c18f720e3295fc3ed08d90d0e1fa8342a57b1b5c12148838cf6220a95dc59702c14ae61a280c6865b0cb423752b78a3e156295ac5a10ee204742bd52b387f21c8c14e52b18f721fda089c52502251d4e40a88d68e971d4c3a586b4a55f10ec401446987be11a2954c4312551039607380e50061044e08980d4a55b18cc2af52ab8daa1272954c64725214a9e3808264a54b01fc18852a38ee20c32950c5ad0d114a7e25986b4a53b0cfc707c3f7018d167e2cf8e0ea52f191c94b529b80fe00c294cc617252f196c34252938cb6167c3238686a5231d5c3fc5267850e499a942c3ed018d4a0e3f087f6a4f3112493c527d889210ac93cc3e108d949de222844717f10cce2158332a4e3111c401885d0421196632c860d0d090cce199844b08dd49be3e18802a4d70d3c45043438686031a933c04d01854996479895ea4c31b6c121525d83221efc1df525b84ae0c2a850c0db02020c6c10890a11082216a92cc06509961bcc04b90ff0951495e3658ef6a4a71b440268244a4a3492c27c81b30185492e27c9290a4833d341b5889ca477018409a8090a45b075c7748863013141ee03e907aa457050404c52258de6094290fcef70276444290ec8290131483e03f86ee91471afc01c88231042432c83f886b047249d4212829f05f1220601c813b2222400a005c0970016026217cc6e700ca49d48e5834f087a0be444088a2a4071b9c4904c3788b2031c61b51fda3fa43ea900c0372416443c8be4a5d8b7a29728f3c12d2205475636e84fb12951a6e03f869aa39b20a449191c98dce1c4a8ccc6e7216d46560ce880e85db1afc01c86e700c2208c41090cb20fe21ac11c891924ea472c1a7842505da0bbc4508879058d437601b84d71d19068e410884720fe208c1118ee3072e05a434b824d21ba068a8b3c4df0e29457e1b482329fbf1b747ef51538d920dbc048913f90c608e27afc0571ebd23ee36588faa21b09cc123510782c603d21eac45907a94366413889f07a14316028818ca1831b7402d8e7e870f015c1c39150a15f015c36d8389048d422647785ce8933015424c500b89d21272804c1352205401e01b81d72215400e35f8ef69fff1b7402d849e9ff30254767c8291d9d3fde37284cd00723fce35f8fd89fdf00ec04b4fed8d7e1b848698ef69fd700d4030920e9fd305b41c0818a9fcf09bc8544fe58bba13a48c14fe185020e0c1234fdf80b612727eec0350dc204f47ecd14101293f5e2ec85d70c7905fe0bf82389fab077404c4fd389ce252a7e8c6e1227d3f3e3658e8c9f9b1b2c24790ed0a520acc89b4fcb8d9e13f44a54f6b80b63a027b4c05922f1252e02a894a9ecf0ae41904e8184e63a022b8c6cf1e3915b62b6857091ff1bb447f4f658b1e23944124f638572038a7afc2890da23d761c082469eb71bb448b4f4d86d63d327acc5291eaf1b2c2474f3d8dda00d40978f3c9e9b1b2411c4f4b86d230aa7a4c6cb24ad3d1e3758035027a440a290c5210e6926861aa83be913b22741e8417f934205fa7a2c6ed04a13d0e4a9882098630f041cb8c309e7f1bb403281371e7b0bcc04a911504a13cae0418e8086ff0b3413486a3048e09141bb82c9218a10741d68262859b0b341bf82409e3b13ac24d4f1b8e0e099a78cc2c908393c5e03082cb21fe024a78ac07901853c4e2628710950307ac5404c3b8a6a30ea788c529094e463c2474f0fa13e123a77dc06b1dc13bde01f82b921d93ba60228ee786d208e2772c50d009a0a2c8b74ee380de0e5c8e54ee1819604c47a04edf8db6091a76ecb19123903fe07f80c09db70d5422783be9db30c8488687148abb03ac2ae41a9835205da760c2e718413afe03b81e901853aee145804d00f23a02749c6d104893a4602386cb1d1a0da4747c8c7103208e2746c5b909213a2e4a988609d1313547414e878b92)) (q (ReplayFast.packedGroup 6 0x14a424b4193881e106c105820900ba4d9c86b82d90dde12e46a8820709c2137c26693211ba2338c7428f611b8a088415c90030ae649b4430886902be34142ee882912ea2a7406580611a7e064c91d46ef80ba082410586ef262e435c9b3d36709b2137c6db53679972134465a53178dde01746a8820b040e4c5c6538cbf195e32e415c9003027e2194444931f064232a4172936182ca04aa98bc2090416138426c84df099a4c846db8dd119c63a146ea8f611b8a11fc15c900310ca21a4444882906420ba46c682271fca00c469f8059268a349a377c05d09723544989931726c2136426693670dde33729b3d35f1ace15a43778d7726ce3402377c6d50ddd4d9e15c9003110e4c7a9afc63b0c6a18bc31c928b26be372a9b0d3171aa2329c65f8caf26bf1b8435f8a2d20054c5e02e8d510836082420a820b21ae4c5c6538cbf196a12fc65b856919520c44098931b85d6168454453178416082486b8d510836105426c84cd19ba36f46d9813b0dc215a41888d010196018417585a11e822aa46c4826f263544066858d2f1a8a24640b481cb1b2606941ca90be9a0f377c9038db8811701840318d07011633d2660d1010709230627d86ef8a96125a1efd3571a7501766a88cad00ba4c4c1ef9321198200d4460931726061c2c31d86350c5e18e494588811fda019403080631b96362c6818d3d0d361bbc9aec3af05394c966d98ff71aed4c5e01a93210e1618ec104862f0416435c2ad8513262e4c0c6d95317806a4d746e286e5262d230665693131aa201741ef8cc10e1618ec104862f041623046e893251af6435c6dc855b0a324d7629a8bd8a64b22047f680611bbe15cc68348c1a626354402e8cad07be33049ae8d4b07be4c4c6a88cad00ba3304992932126ba1204104820b044a435c0188057118236f468f800d006a247449190ab1052002c9a281c926ae4d7a460c481006a230448e8923215620a49b0819500164d140e493571a7d230690388c11ba94c969908ecf26494d86104820b044a435c01880571a4e065468f535f8412082c69a8d3f21ae065469d5325806a002c7f580950392018c9ab9324a6bb00d480188811fda21a403080631052002c0e493571a8a4c962b98cf499834c84673932526ba334c01c8ecf198202540e4806326bd4d7699284810412082c11286d721ae00c466e803300ae332c9ae8cc1268a07249afd35719994d7641188292156248c52e920724e633b467586e30dce1cbc6778cd50f3e4462992c2090416337c99286e500ce435c66e803b26294c860a0813b19c50f7e6568d5107be4c8409d8cd0a6434c4c3bc8d510c7618d4317863926424c949ae928b1fda372a9aec03526054c966698cdf1fef019c7fb5321a6261de4104820b21ae4c9466e8ceb19be00ec903806726414c96105820921ae4d746de8dcb0dca4c929aec0350416082486b86e1264a440c6d95325806a49cc49188290bb702540338d5a87bf32b402e8d6126261de42d0856909de354420d840f082a10641889325155e2b149888707217e460c04585db077e09bc1ef82d915c20c6455d5325826a04ec66352ff8c7618d42ba51d380e6421a8e1c0cb0262163276cc57302bd32c603691d280bb3544104820b00ba3b646538cb521ae32c46574ed99db2355a8a8c5671b653b666a882090416435c76c8cd30d7e00e438a891d1246432c414823919820d840e481d303b23334665805922a13b66658813b0416082486b8ecf1a8f00d41048207001602540e481dd03a601946ba8d35264a35c2660d2ff076132c680190cb26c50ec604c800b0282338a02ec05d1aa10e1603384a880bb3b3c1d8935d0afa00ec24388bb21f6354c1c2813b001602540e4805d00ca36548e18d1680bb0e1409d809500ce002c0e981c90412082c1138cb104de3304691805d26bd33061038cc0870b332c6768385031207240f2809700c63332658c2070276002c04a81c903a6019c6588cc1a58606241c28d469963348c8548d1087634d746538cb319821b7c37086e30dce32fc6618cb1076246b485f920f04de0b946548caf02620ae476c4cc180821af41048713236e247465590ab219643ec92b8cc1195e0e1402b818ca6bb1af410493610e2646dc48e89232156432c414935d194e32ac020925721f632bc660805726cb0e240c65361a6c24d8e48e8714a6c31b9c3728209041642ac86588bb0e2a248c414935d194e32dc6588cab24ae089c657805726bf1204018535d8076077404c800b02824bfc671535b8e5e446228ac47f090214529acc6d526a14d5e10482070bba07029aac6bd0d7e366402d8d72a6a71b5427d93518a96126a9a7c067269b077404b51bf8412082c8df534b881e18bc3ee87f6a693218c048533ba67608da9a3c13f0a6a2af29a2c063039602429a1c0cb0262038a9a0cd5b097e358a99fc7dd19d94cf603386b9099a1b947ec533b90d220a40055339a672371426e8dc6a673131c2658dd0a66f123c99ad10f01294cce22c8c148c1714e4305533192562314247532f809a352a443d0cb110d4cb6996805b009e32ba996ccb5009a35da995c3af22c14ca62b48dd4a64f082410381c903ae072c6ba8d35264b0ebc0df53238ca24bba990d1ff012947062e2839500c6072c8e053058416081c982531f85d604c4190531d8df6099a98dc4150832) (q (ReplayFast.packedGroup 6 0x23146628195261d331609f86d5009e30ec4b98cc501721d5424d4d479a120b9c6c84a319ae20b9c67c40ad882a106c18589b51aba35444bb813f082a106c18589fd081e375c16c805d262608241058c3b015a351c0188a311bb60ae46bb84d11af9376e55a80ab182128c631d8635146130ee104820b08fe013c01840ad9aba35444bb813f082a106c18589fd00ba08241058d47015a00c2518c7770af502b60568a91015630824bbc9fd1aba01746a893130c76082431a820b19be335466384810af625dc018804f19ba28c43bb88e719d125de6ae841508360c2c6a88cd5198e04e4173816112ed28c666e877709a233a24fec9fd0942103c20d8dd705b2357402e8d51262618ec3178cd125fe4db46ed855b1462131425d8dba946304fc51880ad152202ac61d8d56815b02cc0568a84946304fc104820b146200c26edc13f0412082c02780311bb628c65188d4b0572331405c8972946328c47b2c2b91a95376e25c92aa9b63323c90149fd9aba3544989847f1b62337466a84bb0de62324675877713fa33a26d8cddb083618ec317847f0ab6357402e8415254636c276cc2b91aed36c623f820b040e04ac6ab8535097636c26edc63b0942447a6ebcd5d0416082486b863b0c5e156c112805d009a00c46a38d5119a2082c1048225009a00c486b8d57027e14d425d89831b63295c05c8a209a8f12046ad4d35844a01340184d29883610541058207025615cc1864cc58412082c5058a0d006132f619083231bb60acc15c84591ec236b40268287261132e625092fe91c74d248af4007897601042c7860511c6001c41780e2864b3d9404a405d9aa24dac989805d064a32f465c4cbf8eee35fa65ec63b0c6a1ddc2ba4cbb9afe36c47af8d2e997333a465e8dd31b924c8465d84c70c760824317820b197235f486b855b0a262f6265cc067098e00d465c4cbb80ce131c01a8209041614d46dd90d71afa32e68dc921e864b01741928d62996b134c76c9256864b4c4c3bb832499571b34240872f2232106431c91dd0f92329e3d887a692eb089c9ba432592ea18d431c832504fa42a43f191ad0bce0ec6390917e864b0c941d8936b194e32e465f8cb5198a133c65d90e91955329e9b78b4721d2329c2698cb39bb61ff46ec4ca79b861ff46e04b47968e36e42698dd0968f135c26e8db687631c8431d936b0c5e0c942ad8d51081e10541d88ca7197232d46598535198a11ac22c8c9287634dac31a863b0af625d46a89321076209cc9bc43b19aa24dac4ba9183064a082c1048481044e00c4019841b081e0b645a3916319a20ec469482b9173534a66ba81dd1af50ec61d888232196355c92b8d4a968f4c8431a863b0af634a466882b9168d34a620a8419157604748588cc38f9e0efa5a3d3211ec235d469a8d7703a214d47b283b0864b082c104848112ea089c018936b1aa218ec20d840f0c6a435c275805905b2460c2bd83252642330c99f93731a5245740fe8b4717360ae468a9327160534a68c186350c72179c6eb90b1072a06cc5a38b9b057235ec6a38d151aea209c993889f167a0c641e94d1d9a52077468e4b47881e10641c58cd3199633640eb8369168d4de678d9377823a2aba9b9c6350c7209f485487db0bcd4cfe27587e30e0e4cb485f8dd7823a2a42661cd5126d625d4207841b0416082486b82d9064a4c842408227006201640198cc319c6334c66584dd19ce458c66680630396454c99f4cc38c6a18ec275857b2306082c1048481044e00c402c90d70066103c20c8cc31ec2349c15c93731ba207646eb8ebd071636b41b48ab7166a04740d990b09baf4dcc6e881d90c6a18e469f85e700c6454c3e98dd6a6e7458c69f80630396454c3ee8dd6998713ac8c1820b04121204113803100b2435c207841909ba330c8588f1b04fa0e2c9968d7b1a5236bc15c81d706d22cd40d981fca65b105420c90e922c60efa661c4eb2306082c10490d7023a330c6bf93731bbe0ae43098a729987082c10490d719860ae46bd90e91b061ff46c24cc38e462a9a192c4eb2306082c1048481044e00c402c84870066329c65c8cbf265a04fc15c832523ba1f3c6628cab8ffa330a192ccab04fa32cc8af886511120c9422c8cc4a6eb1b3420c86390e5e1ad43ef87db0f4d4d8604a911511fd25d69b08974a6e7377c8d091631a5e072c6a25361a6d618ec20d8635082a082c103936d061a4d842bd4f679ece35da9b8cd8d09a636228fdc06523f623fa9b7cdd509a636f29b6c77726253b668528f4892eb4dac02e8d5108360824207820b19d232f46e98d9102764db46f189751b76435c16c8d7d05320ae476c8aa692eb4db46f18065027600d429a84d3012a208c41090ab20fe123c346891712e94db6032813b006a082410582e911fe21c443a888910520c8404a82b909a635f486b8dba82b7056c55441f38412015c1c081f303094dae02e8d6326d31e0c989531799aa364c6c591c319f5438601a803b19b93a1631d86350afd32de3759102995f43840714ca99952132c2608db8995336cc26b8dc6953b00e401a8cd292eb15cc68446ef80ae4bea1c2c5c50709017698986ef0ef201720c9c567032613642669150832732dc25f8cb480bb4c4c377805d09723544104820b26ce1b5486b8193194e32bc65c82b9007e400c2628865196e20c42b98ca92686) (ReplayFast.packedGroup 6 0x17c6b293491e7a159c6d15349897213646cc93418a9643320adc05d0102021c055808902b6351c9889341268f0204258856702be2aba9a0d31109be159c990cd8d05ce34120adc41500ba020420d8087061602ac044815aa62f4c5c6c352a580a64c828d6c41b082a1c1495291aca67f015c962400f801e0692997c1e301794c8636b82d704894c562a7912aa627051c0a6805ca61f04ac2bf530980ea02c2962c2d125894c16887920a9fc31b6c7f052ff83b2442a0bfc6c906de05fa951c0351fd6032c944c107104148ce17381d1072e48ec88a824ca463218c86451f780aa153489551b98836103c10580f101ea014c16d517d8982129a88fc15500920302888c2090416089c0438030a1531b2c0238fdda22243b27b3c63b0c5e082c07a80ef00aa15627a0c1d101313c6e3768d3589a248ca405c209041634d20cec2f30dda48c2083c223106a41fc128824d020e1a5c0ce880a9dc3137c3738ff29bb70b9c5634dd78cae08426bed367262a36da6a9cd9d1baa23fc6c64d419b4213346cd4cdd89b213846dc4cd3810e3c6a61dc8b108b5305e26f86bf1fb917ee2fd81991a8125de055840f082a18bc60b8ab31aa235746b7846f0cde2ab46b0928312ed305e31a862f0d0d28be31d86350af528ae8018887910e0c824fed1ff230d25ce2638f4692e30ba48fb88fe82df228448240b38996253a056c1d30b924962055c05d1aa23344098813b19ee01d4656405da626354402e80ab0ab605bc05684b90a1613cc059897104e233446ab8d631ab6353409886bd23a633dc2b58d6692e302cc02e80ab015a142c25c8d5119a225c4098856b19ed02ce989805d0156156c0b780ad017202cc6a8841b0412103c10589fd0062089416c8a2b12e527f6055805d015a4c4c2ad816f017225ba4dcc0470d96337492b40ad81564c4c207841b00ba02b402682d90ef2156c0b78d51082a33446b389b906220c342b4827f197a25c24dcc04d1a960ae49828cf702620bac6ed49719ac633446a58fed1acd22164b88885097e13546e349719b6636ec2648db8910b27f46e440ada62602ac3c18cd1041608244b8803109024c4c02e80ab0ab605bc6a8840f082a02b43bc888504f609c423589b91986447c15c8d7d1aea361425f8459149526e64bb8a2e910b106c20a830d260a4c444dc40ad99a2082c104897100621204989805d0156156c0b78d510c76106c2078635082a0acc16c8271182e22146d98d890dca01cc056855b1b1215ac7708d00982f12046c88dc90de601cc60b856b1dc2342260bc4810c76106c31a841501592216240841b082a1de41869305262228ec25f8d8b1a06372c9048885263d28760358f4092e34c4c02e80ab1aa2106c20a82270ef20c3498293111369156e36a804f09fe4d420b7c9a9081e106c02e8971009a0b6402580330ab605bc0558d51265e33446ab8d130572400c4328869111223148be8d610a12305c9a085670ad2359c98f8cf692e308241058031090205bc0558c3b12e216ac50e8cbda682355a61dc0ab00ba04b42cc80c093fb12f46ee455b9ac605be9b480aa815b0c34982857e8157017498980ad02de02ac2ad8dd304fe27f22adc05d015a089c104820b0ab630ec02689ad006130ee0558ce31aa202b40b7855b0d363414098870104ce0b9402e8f61200621944448cbc8ab701740568227187602ac6db86bd19c6354420d8209081e082c13d827105b2354c7b08ef7219624742ad803109023714655c4bf0dca49ca2adcf611b5a103c20c804b1a4e0e2c1b48b94815718ec317805d015a089c61d855b1aa2106c104840f0416334409f8cab04fe09c416c8cd3090200c405580b31522375c2688cc3150d375e6dd8d7d05724d1a669ccd31b7635f46e4853500820ae436590ed09763376852848e99a718ec31a862f0c72334c66e81952466231c372881920064a2a66ecdb31aee1b94605cc0b2005334e26284d11b6532ae056928902dd27f634d863b0c6a32ac2bb418d806212042bb416f80ba02b41138c3b1aa208244fe816f04f609c48548dd719a633a46758cdd19b2011c35f84d1240e2474865823921920d84665804b0319375e6a8805d015a089c61d89fd02de09c4854840f08360b6431d862f0ab618d42ba813f04e2089c61d863b041218d41058207090200c405580b3152215ec09582e51ece4d1c2688dd6a153338c6db8dd51ba63d8492b86e10d7a28b20b7c9fd00ba02b41138d5108360824207820b02de4bfc2408031009a0b645bf4f679b7635dc7b3888720053d96240857482df0acc7b2816f1aa53d96026930882df089c61d8cc302de134476ccce91baf0ae46be416f844e30ec6618209041632e488f8481006200cc0258dd7027e0ae429a816f1af9375e6748ceb19961b848c685b919ce13dc5c449fd8c760174056841b0c6a105413f86fb04ce46cc18889fd0ae9354e67182b91ec1330e76c8cdc93fb105420c924b09f247b41f381b31985001e29a800692ef35bc22c8d52815b01746a8841b081e105410582071bae0b6405690a912ee0c34095812d13fa28ae7b28cd093fb376c5154977815a27f44bb511f8c7618d4317863919be0ae494550a9815a35444fe8977198b35341748d6692ef15cc6ad40ad881e106c6eb82d91aba01746a8931312ee02b4988877714620ae46a3900310d2))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc410882920fe248c48c92730b1920360738481020e02246b2820b000200cc01d8039006e243488881410612155407b82b305ae35c44b88ced101a16362b98cd0861335dc68f86d7254a0b5c12483810535039e0838d650b1a240c0738033007600e418485db8aaa355a184c20b01ee0b5c6bb86d5093d039e6b2820b01ce0c242ed812d01e24c540778d2305660b5c4638cc31ec1176e18480e72606176a691c5291a861f5a2edcd65041637142a79315029603dc68182b305ae01846bc809510c621aa184c0e702820c2441185da861305046b2863b0c6a18bc31c820b2156432c1848d5721d614a407b82b305ae21ac981928a8613359436a8555093d039e6b2801500aa014c0738d230a5203a418490ab1a8636cc3eb8d771a5b05047fb40e780a6005415980e70612432c4358d4a86130c24465920d1ab50c26105820700ce01940308d8b1a060c240954d2380a6014402a820701ea04b46968823012a0264033806500c607246d98d231af2362c69e86bd245a4cac6d54d2da64a42ac35e93031a4635e49168a5d117636ac6e687e11b8d240e6b2820b1b36019c481890d012a208c41490ab2196248c6748d0d01ee4d548a74d0d8a52153c2aa8d9d21d63662674cd6505660b5c4358d72921b082c486490380ce3594105812d120600cc01d80f10aaa3662481c12d1aca082c48180f1262a03bc29485551b3a0acc16b8d9921d635cc4638cc3903221aa481c12d0dca014c6b98cc300aa36649aa86e51e2116360838d650b1a04b44818d9b1b46019c674863b0c6a4c542ba4ce9a6aa3f42661c0f5056633a2481c12d1aca050448180670dca330c6ea854f262a03d40198053056635fc674c86b21ea129a661c6e51aca330c3eb912b01ea00cc02a8053056635dc35f930099871b94033913d240d240e6b28dcb1b8a153c98a91f701ea00cc0298db3056635e490390cf10d516360838209040e240c1138cc30b1a4c0c6e586e119d2481c4918829012a026402f8063039234f40df83af1b56075c8cb8d2299d33594104820b1b6611fc02a803119d2017c7f94cf9856603da677c2d71ec11f5e2a785551b6d16361138d650412082c0008033000600ec01c803719da33a42c68cd100fe00c423f93251a3e0b5c97d87d71b7d33a631d86350c5e18e4105928b19d236ca676c20b1b7a33a46bf4cd1841634046748cf89987041c6b2820b198624360198cec9207041c6b2820b12061b9c4868d9b19a2440c676c03b007236646b98ce98aaa335e16b80f6921b24344814cd18066440a486cd670dce01948844903820e02246b28d8b1b26019c7fb8d710dae4a9416b8053053609241c18d950faf1aec7e841079aca0174055801500be041c486807f00fa33446778ce90fae33546c58d371b2600d43728f47012a3634410882921e6248c2da8cdd26a6363a3ebc05d121a01fc6688d65020e33bc674807d00be02ac3738d0d006a335c66f8ccd120633ac8e991170d7633643eb8cec9a1b1b9c02e805f01560254410907f24ea343417491031b35343637380ab2206372a674c05d00be02ac6d08ce91b22378c01a936099df017400a8d2d19de34346e44cef899a36ea481cce9199a335467784cd120533466d2803519a13696055805d00be041c486807f1aca1de46e980151b4a34348d58d909ba7372466f8dc5006a137c7fc4dbb89be371425c84d9268236ca6d2c6e5099a02ac8814d438d7a123a6a0c6f3122d34b602e80151a8234b42668d0d9a1a131c6e94d2d9b92337c26f8dc50ef24d7a686c4cd099613046ee93531b752436083890d1d09342e67c82cb1afd330e6a08d9b1b42368c3709102921b041c05887791ac9041e02e8089010e02040838299121a057c4bb490d81120174043810705321054040841b0616017c00a8d650ace34244868d911ae2361c66a8cc31b1134262739358921b017402f890d1b46378c6bf8ceb1b7a330e26c8880921b2a7488d805d00be02ac48688751052025468682f31822256466184d91db125666d084d91b31243637688ff04a2056e1798cfc820f01740408087010a017c05580891aca056c14d890d0ace07cc0838da31b32361c67e8da119ae136479e4107820e34b46858d0919f625646804d2d9b4a2084414907f1246337448c8f5b1bc533766c88d93240e36220f9c4e72681041e6b284b926824384686810709b233746c48d3b03e6246468f887510524d12083cd0d21c233a46a18d911a8e36ec06584d7020d343668484d91a012436044805d010e056c14d8081010a017c00a80ab121a34346968d0909be3412696c4b90112359469692ab26cd34b66748d431b22351c6e9803501961374083c1071bba20840f993451a5934360408085010e017c6868ce91a8634246c88d4725453436040863b0c6a34342bd4da79a0a34fc6718d8d1b4a00d406582e7251134360118d650e5e1b5c01286ff0d6a0204042808700be369c67d8cf5198e1b9c01a8095104220a483f892322ee1c4468786bb0f3e34326d3c0871b4a208483f92091a9936967f58cd0921b01740408087010a008c6b28d8719fa368466b8d391b3a1b9c01a84df1e7e3fac6d18823104220a439786ff215641fc491819522ee36646d3890d133636920adc05d010202ac044815b1b424d246ce8a2f09be4d1a9a4ccd700ba020467e80871b0e) (ReplayFast.packedGroup 6 0x5046e840e7968e01946b28d1f1aee36dc6dc80e70282482c8fd9153104236f46df907f0e5e1ad43cf8dc10de2245c2b98d00811b022c6b287831a9a023404586f9002a0174029805100aa00746b28107052a05040c9827d12ea46b46598dd4852b3594045801500ba0144029808d1a9a041c02a8033052a0a641ef81d90132208c41390ab2196227c2c68da91f9e35d22c6c01500ba01540288053032616346bb85b9081e18d420a862f08d61a046c284590cde327a2c6c36906120f546e143df9b7235ec6d783b98d9648b2184c6cb1dd10bb6545817b14d90a6600a86f9003a359420d841504fa25d466983110f8a2a1214ac01500ba014468941939b6e349c7b08dad1d223742083c0150c76103c31a841921d2458c27a87770fc615ec1c5932d2162047454881411a4e3d846ec8d3f1b5a0da41cd8c78811b022c00a805d00a6014402a8107011a064a101c7e30529064e045801500ba014c0288055006635943c184d3168e349c7b091630fc61b2c69f8dad268a218c774408d89a635943c18d27011a023c26984b922fe17145a38f6121d2458c3658dd91a7e05a43f18dad1dd20e6c0adc861108e0692083c01500ba014402a8d1f1b12039c0838141026a080c6db40e783b2039c6dc4107802a017402980551aee014468f808b097245fc019841b082a041c5a393730ad242e46d48d0121620da491d839521b1041e8b18d3b00c6454c3ee8dbe811702246b2841b082a041c04584b9237625646b184cd09b24d9c6d981931b7a15a41888d01026a4c6a073c1c903960f7a045cd63020e02246b2820b01ce12041dc808b006600ec01c803722221f5c18480f7053233ba045c3b901ce041c045815b0b1a1204250911100aa45446db415b820e039c1dc808b0902056c888805500a2014c6db8d9919a204d4101c5691a01056e08380e70772022c0ad8d650412082c10190d705323d846ea8d9d1b1a1afc48642039b1220340328d991a0204d4101809485331b547e942039b324c4466e415b9aca1f5c06b82030416005402f8087010203dc895829905ae04b46848d77012a36241768d0081170ee407381071aca082c243808b02b6005402f80810532153c2b3931501ee04b415982d7012a42a46b98a3119b90a666ce82991b19056e04583b901ce056c2c6c5671b1a019467e85670ae60a666828135261624620adc08b0d7a121c1dc80e70902041c044841b082a0c342c68d871b3a368c0328ced00a2014c68d82992402367c277856902b63082676cd650a9e08241059315006203dc0968225056642a46b9458d901a4c442c6806119ba33a609a809499bb2084414907f124649d466e458d99f61634486c065210d203604480fb1a521634096814b0dc236340328d7c81170ee40738481020e4444028890d1aa204d40458d270ad233ca045cced025a120488880530e0e021c35e8d65026a163440686e1123a248c8c690ab219620a42dc8ce91a46025c07a808b056615a44358f6099db15cc2b38d9d198704d4682490d820e039c240911100a6014435e83b919da243469392070ace34ba486c0e709024444083805100a61af467683b9011235944868823104242ac865907f108e348c24888bb198615cc2b38f6110d60acc8834cfd8ace3672661c0870902444402986bd19d20144044841b082a330c1888cd321620a741f183af19fa36746cf84ef160533f6383808b010e121c9038d071baa440427785c52305330e07d880c921b1204888805100a61af46768707012a026403081d9011615cc406d2070b19022e030808b1a09163631d86350c5e18e499490d08773039c083880d0b1a01540288053121a330c1dc857319a21af438a8ced802a081c48e89232156432c4148491012a026403181c919d2344499593571a3933a6676932699a3081c6bb8d1f0d7e36f43708711123a248c8658829219202649a28da903924cac69d43b980aa330c0298051090235941dc8d771a3e340435f8061012a208c41490cb124608e4388836f0dc61b846df8dc119a236f21dcc0551986014c0288581090202246b283b921d614a40b180f5056633f441188292196248c435920724e634543718a5d19d133f604a806119ed0ee610388c7215620ac48e8095013249cc030806303921b8c67a8d0f07724582676c17b047133a66bf8d831b023346397879f0da64462661cd65025a050409b8d9919fa15cc6d186e124e6247485590cb1a1a33a407a490d8b1a0054073890d025a050409b8d2919f92436083858d00a2005440680e7121a025404c806500c6072468b8d3726ae07646c7490d820e1634029805100aa006c40680e71052248c4868cc300ca3b82661c8291246208c85584811aca362466e8d170e5e1bfc52e92731b2a1b8c3698d970f3e1ad2486cd77123e35c22c6c80d01ce12040838d650412082c888858d0a521554676890d198602544118821215641fc68690eb1aee36241128919006202046684cc38412082c02f8065006208946b8490d820e20342c68ced01ce12048888cc3121933b66b2820b025a05040778ce9214a3432661cd650aaa14a441188292156248c87592031b111636073848122222034083820b01ee44ac159812d0b1a21ac4348829121b0254481c0651a991636895812d1aca082c07b82d7056612048888d731ae201943738971012a)) (q (ReplayFast.packedGroup 6 0x2866ab8d61097a356a04ec0050de20a646b2863b041218d4105809d00ba0a54050818d1aa233dc20a8227037628e41738d4c81431bc431d82090c6a082c05c818d082a089c0dd8a0f1a9a33dc1738d50813b106c31a84150c72081c03d80a100f201dc04f809d061617946108c73083100166b286f1000a02c402e400587a212e437882991aca18d431c807b00f2029c052807500ee17942c680ab040644ac34c855507be00122c6c41508360c2c1038aa914e22a6c5588199083317ec69c43d18532359420d8635082a18e41e8805d015601ec03c807500ee0c2c2f284190b1a1bd46d08d9b1a72367c2ed85c915d91bd614c83d100ba02ac20a8079083601d4185858d083201ec31a863900ee17946b282071a8e176c2fd8aaf01462a822fdcd3705ce33d22edc8850ab60c9426284db1b8d163603d86350c7201dc2f28207158a2aa45658a9f014617ec53a441987a201746b280e78eee01ec07343df841603bc159912b0a52359434c83df0bb60e8636583a087a31bc40588d64878b1b2c023858c85330a641e8807b09ee1204378911104160824018880b00ba35948dd8295237e12dc2ee9229083210541e286f500ba1bc43858759028e355c6ae82070f8a02d426889fb148a26640cb8d328f8b105420d830b1432283c26883248eb302fc06081f5052d0f460458cad07a21d643e2863b0c6a1dc42ba47c5840e18ec31a820b0aee4c4c0954759a6120f4637883d12696359420d84150ab60a54101805d00f201d418587c50eb235423e2c07519ed1d6603c8cbd1a9a3b04173809f15891bd69a58d628de30054024805c8d33082c16b80ee8bb736cc6c4925f1a010e8602383a087bf35cc6cc804707bd163652e836f1d1d0f460458cad0a120f4402e80a1014e25da1e8cd650c7618d402480b1028e15da192d3211b390a660458cac852b055498a4289808e1b2c87640e78c7618d403a857e8163082c077808d8eb203c2045cd650116023405880e7269632a414c9338840704b498a80aa81cf022c6b2863b0c6a080c02e80810eee039a101c0b1097235948dd8481011a44440458d510112106c104841504160a242b480810ae64dc45a3936f00620c3417482250406283a144cd6501161ddc31d863501cf15ec6b28783011502c66b2808b0f0602c40738d5a816302c46a8808d011635942409111237a0a241928d29025a240c6ab84812222082c1048031044a0a5401d8095104241fc47f85730bb50a5614a8d88864b12040469111064a01940308cfa864b120404691111aa2082c104828900620894058808b1aca46f43bb8324852b082c6b883d1052a42a2144c0b1011635948de8481011a44446a8820b00be0214040858d0eee4c4419292a505ae0a2407b85290d3200ec04a8823104242ac83f892f091e1a34128923f1b251a6669d8d891b7a36a43769116864b16342ed83251b6e354c01d930a8bb7082c6bf8dbd007242a404a82b3104603dc8558f58864b082c19282b301ee14a41e888ff107221c21e8cd711b1200e499a8f56864b25c46b890a91b1102c61928d5101ce0174055805f1aca022c66f8035012a208483f80b100fe362c47f87771b950c960468d5101ce017405583d1064a017c0128d6501161b34044841b082a1be4888808501023c74185815f21c2025441186f50bb633546668cc7246633622edc419082a0eec10385db1b1234dc67d84770a6a032c4bf8aa3232a2b6a2edc6f10bb634ec34c8cf48deb017401180251aca4dd451746f19b5233fc34cc5351bb5176e20a8419078e0e5c91983bb1a0214d456d43d180be00946e29111010a02046d343258a52017401280ab1aa202346b2808b0112106c20a83d1064a4444040830b02be2b143bb9310864b017402f80ab01ce0c921e8d0f10a52017402f80ab01ce022c275832599be00d419240e7811a022c6b280e7006a00dc1e885db0156438454e8ccb19c646847af8ce719b2077404c882511ca3ffc294858e8bb7039c01c8d4b1aca0234073803b04160b5c2ed80f687a300e401d820b053243846bb854f19ad039e033808d0116359410583d101ce1a6414c854f262a052c07b812d05660b5c04a882121e6342c8548d01059636f234cc0e719711a0613992a48b1b050466143d19aca022c1e8805d00461b3437a80250e5e1ad420c8639194e008c37a80250e5e103c317818e87a3019c0558095104e227c41090f320fe208c02e84791aa202346b2808b0d9a18ec20d8635082a18bc31c858d06221a0437d808322061a3434c86eb19d643446a2921f0196342c4078273221a05a4132836119760e540e883d08b1b02ac02e807f0b191a062509317262248922c6d1ab22061bac6c943df9aca082c07880ef0a520acc16b8d730d960e8624790a521d90a6627e9358852b14a467c408d811a35420c9c6eb2011041e18481d722e221a2046cd6501160234073863b0c6a1e0c2ba40e79aca1ddc045408d802a017402a808b1aca106c20a808d04961e0c07390e922c613d43bb830d020e35742698d56820f106420a824b078a33146b58d330742319a073c0650df2014c02880550066006c00a801d1aca1b345a380e7020e349c0a08095104241fc47f87771a5d041e02a8b4700ca00cc6b2810710462084855907f11fe064c86e87771bbd064e0298d650d9632fa083c0952416) (ReplayFast.packedGroup 6 0x18a438185749b8f19246e34c59863a0c6c62c4dc78eaa1fea6e2c7470e9e1f343f3439d888a21fc1ce4dc380fa06fa6e0d2230ab201548a4421f8cc2087a6dfc6190e421fba6ded139002a45226ddc533158936e633190429b6f12cc2ba4db38cc63eaa6d7c7230f29358e2cc8d628e9316542bd876d0d6a1d2436c85589b5b309c18d8c1a9b5716bc310c6550c4136a66bd8b7c86fb105c1be82da9b4f007401781869b4b11342364d478f7e06446a34da38eae1e326d0c771061d367e2ca87908f6716c43e387b31a2936763a591b09b3716bc310485d888e195c42e92ca87333ddc1cc8f8a9b33184c2f44d97897e38ea046c08d05b136562a1807d20f1364e314862d0afd364628f857e9b1f12b46c6c65f0ae9362e02480be802f01d405e8017025536268b080770179361e32a8447122e068442e41ab8cc6048410f857b0356493a6c2c7bf100d360e03c91b29b030a7414b807922691ade03c86b6909f224442748ad86560a9422988ac874b17d484542f790fe224417b87fd074935fe3e781bd077d35f60cb83a69af7195c7d047058e0a4a9c8588263259e020c8ad4d79a4aa17926bbcb31079a30d26a5cb0b079a2f3243ecd5310fa0c7c5d1487d87e204b46a9887d1ae203d42178be517462fa406d87b90de21fdc5c883310e461fbc30c85511a962f7a456c771217521f66a98b91085e355c5d98be517462fa406d87b90e461bc43f787370c324b9c5ef887d0b0a22b26bac42f0f721bc46b9c74f1a2535c62178d569aa71d5c37847458ec2354a3a1cea7025e3bba347c7450d1e1d0a6b3c65f133135963df8761100d358e39085169ac30ab48d44d5d81f60bd26adc90d1745355e3aa8ed09aa703ec8214d5183da150a67eccfd12c1353625685789a97122474c4d4792b2217642e820e9a8b256492e820e9a7f198c3b88129208534f696590c31bad34ee31492ac915b1224456853e9a73197c8214d078cae341a1cec39d05ed34de03a80c0903b207442d4d338f221e2c391834a8243049c0904d2f8886084268dc1251a3534a68098f53072e40da67dc101088633ea693c08304cd348e0d688fa9a3f41dc2304d1da0ee0842393c7271d25346e08f80309a2f150c84981c49a2b0d643d34d13871a0e3c02b82448c770c7c60d455f8c5e18ec7b3855e980310e421a8c00989b0c7418f8c4c9a23014c7494d0f80fe46ca686d0b51cd23df40998ec49a1711fc240850e9a0f04041084d0592522192681c4831ec90dde21683771e31340602a849e99ff01e41314cfd9172117a67dc655042133e645c846099ef014c7334cf5834219541074cf386621dbc3c64cef8d6a1f34676c26107791f363e487cd0d6933ae3b4876d0d69339e32f857a99c70a9416d4cdf8b321e2a3b7c76b0ede1ad20d1c06f0345337622190a099b3010c8a94605897618121bfc26f06fd02c628580b0814313140504cd780ca48ca30fc6e7230d0c4e30f831299ab01949a64cd189964d3a666c03f2675332e26a9200998f011c7444cc580da47aa661c4c51fa11c7e262871e997f1b947894cbd84e63caa473c4d111cd042625f81089977019488b433d889a0cf23e2c64d0f89029e36480a6996b00e465a4cb980ce45f2659c42b25ad32b601b93448c1704c43054ca98cae49c2005c03500151586270856098f3010c8af4c7380e23a1a5a3c03f1e912bb60238e82927b0114746417382e624f256dc05523112b2e035919e8a3b11ec28e489b839a226a4acc65712b1245e22089168de310bc378429980f60a62562c0471ead2ac603992249547135c8d34a5d808a2972550c1e525852a7e02c900a859b0a041664a9d810a3f92487c051121d2a6e2269242948b1bac175872b0ecd23ee33188fa88331b5c20c420b8db2082a51cc481222128c602d8e7c945f0a2c92949fb8a0a49324ccc087230525fe02d914a92eb111c4ab846512e925de22692f492eb195c4ac820f0f7e06442f34959888e200a48cc257228d245e329926e921b108c18f845a9207195c4ab8465041e0e6c40148fb88a604a410f48c19012193c33a4801837a49a2310ced3041d0e762328805100218841ce88a0910b19540cc820e867b0cf423748398cc6203608d9078901719d43ebcec710051f162f8908a8ebf113c92d46f59ee219da378c7b90fe91a66215844d25ad18e6186831101a24a6a31ac75f1da117ee2ca92228bb71c8c3c6458d80f209dc0604487809a0a0c962441980a60b5c12444158da64d6a1efc0390d7e442a1e8c051224e4312192c06524e90a66279911e852b432c47d420b80b2127a101c6cf0bd5067602386cb0921063636780e789d61272058c5a915d102ae03b816d03c60712053c36f0471029636a88c0814301cc7e8409fa436094204ec39704a5022e35e84d5210d00160458cad000a027403a9312813b0a646b2809d014e01ec04f848701ce221204fcd6505320274053807b0c7618d404f8db90ab615da04fcd650532001404e80a700f2027c03b807b025a02942ad80a0814b18d431c82990bca105420d830b0972359405291bb015637141928d3f0b923092055c05f1aca130c26d8d0319be362c6e480cb0eee06746e540a789721bc431d863500ba0a548dd857b1aba355c26884cf0eee3772052c0a51b8e37142678db2814b02946dc84c31b6d029625e84bb1ba1))) (q (q (ReplayFast.packedGroup 6 0x7c00a80f6835317dc2fe8a66830306040d45183820243a28bec4391109430e4cc85789a5f040469745e58cbe1792318c6312185434604284b69c0f007c00a80ee9bd3381c6f28de90276396281acce7096d34062aa8d0094ff29fc86850338c0617f42c18b62855f0abc39a501f9c5212fc715501ba036130480f4d9da066130481a42a98d6a0aa46ce51718c9e3e1a895ce332256392a712ce251c3e12fc71047fb885e1fea608cc1112bd1f5e3eb8676a2c31044204838ca26b089489a515f8c32145a8a9c43b128d4546858829aa297161c2c48bd8a1a3434453e51439306160c4be4db78cbe36da89ec64f0ced44d611482daa25712fc71e51278c86190464d4c778c86190463b4a7f8c0617f453f512580ce04220d4c5b30351446e88d8b99063a2e4a88dc31f06362ea2578c6430c822bc2571d0cd092e204436c8390957b2af45714c9da2362d6c2fc8c9ca23717fc2f88b5c885b190c3208be086fb10b41be51178c8629863208a608f6b10bc3da87fa9017193c40551118c921562886c34702c5307e89985e286af110c60f41a986ae06a2884c0db16fd324e2c38c929d971b5424b4d018daa34026f2c13502623792705cecb221239c40978e0aa21304cc09b8de4a20f01ec02680c0a20321541074ecb9d96396409e8de89a3b1944976820e98d7036c5bb47038872347204ec06f0139177e040870300ba12dc2ef856c957b2b1c18c8abc955b0c6c6354aa995522ab260ac72522fd304646f8676955b307c5568c14955330445544fdba0523a7c1608fdaa1e3194421c90eb8cee215410850e988864c8a766c6ed1d99438609d91fa98df16242c38c6e955b0c6c55650d98ca210e497750c38c6e15fa554d0c31551304618f831d182143462ff8aea96670c7418f8b328b9f19342e750c386322a9a85dc11b043142e62288838a16b09843ba830e99671124659480d8cc6113440650a5869e3df20d8c1b104be0f026bec43f1af9041e01d8106a143025c43190eca1370f9412b92470ebd424e36b82489b87009c6e14ec5986a30bc1e48c3891fb10d447e4e079cd2381c0978ec4a11707a42a14027804e0084095475d8eba1edc3fa507d87f207fa805c20516f9402683e8916837311040dc4d07888a341a7fcc44f1a793fce93092bd0fe93f962158f1388923c4a7e9c2f320193f46210837492330d6c48c4fcf884211822c2c7c70b62178a0a2c5850289170e0bd85c29afb216444a8d7c9efb0a7c21288129afb0d3c1e58d7c9ecf1a8c36b8d1292330f9448c4ee181f63b826a3c44f04ae111c32b89191a8e0ef231ac4310c693d96218841c91fb0f2447e4f5b87f21c8c14d4f598052008c0954f5787960e9a7a9c43d24d53d263ab87ad0fe93d1e3918da29bbf111c6ef4373869e0dca79ec6292471201e21d88068fff1d843ff41b98ca606e2795c7950ad61e3211ec17b17d102be11e80af05393c761128227052d3c6630987cf0fd93c4e1f0846a9e230d6c1df4dd59baa22ba774c7550fe51d6e324875a9b3f1d546cf4ea7852e3a9c14d4ee183221efc3b0909a865b112c196475b8eb61edc3f9466d8c923b443fb874d0eb619b2234c44908d1370632487550a3e370268ccd1910253b7e20490789db30d148564ec79d8e1d7a769c3450d153b1e20b89189d831dc425a490d886a2432753c04d25d11016202836305853a4e2f781e09b0308b46c087e69d1f0d6c20e42fb85f6491a6eac9571bad34f64ab84651a8a105c69e4dd18f9e06cc8ec8cd31b3137363df87ec91fb373447e4d9f8ee2367a6e6d2fd08b535de21a845e9a7b111c69e4cf5887e33d26bac3352249223e44788589ab7006401080bc8f5b0b7c16d80531dbd0d66014801b01e108fe3d683591ab6354c1aa842f0f720f746ba838f071a246411f80f89ab70d6485987b91ba23a3c3d6842f06b2354c6e38dcd1baa39a41988d77187230046ad88af12ae2df45858d7b179937566e88d530f7210bc6e38dcd1cf63a3c6ea83ef1cd611645eb4e8f86b23a2622587ae90fb112c19a90ac8f5f10bc95f47ad9d1221f45eb46918f5e1a443d64e8d885e4ac2744c359089632ca743c42305893a161c7805707193a0e00f801501e539f632b8447041d240e22389029ccf01242c64dd7888e375a6f1c6190a31377e22f8ddda0ee35ea6bbcd771871376e3b890429bb312b46bcc65f1af136860948da09bab18ec61c4dd38ec203ec1874cfda59a0c3a403ccfd1009035615580d487d308a4113830c83731f0c40341b5837206d4018439f8882195c4ac839f041d0d661ac83ef07d136b632487550bf50fa66d6842f1aa60d641f4812d06961ee46e88e691b8e37326e8cd53025a1ee421786f10fee155c07a4dcda2862e8a6d6c3ed06b10fa66d683e91899372e93285ce9b93108c2304d918cbe36426e2c85910a60782291c57b0af2148c94f4d7f88a235fa6a2c657088e255c2328d449b371efc2f64c6d88a20ef262cc8db11d614f431185be8e93147c2ca857b0ed21d22203c4071a0d31366268c5918d9352e32a85f51b35101e33d84069a270a5c14e8079217d0d666a987b9085e0d645eb887d025a2f5c5d98ba3063627ac4f387f50fee192407a8be501b639a473587851b8a352a1acc7b9085e1fd43a78d530fee27ac4f380c7068a1dec3c387851a260d643de87e70c5a) (ReplayFast.packedGroup 6 0x18c72b4f2d80ce00e47ee4e578072074404b4cc5819604bc6624e258cba1a126d1cda31c4926e629a89b88b931b0c72b45c78b8e3cb42e58fa28b8f17242e38f38a0d705a487c4a318d8a3872075d0cd01d628c245fc4bb117e36ea834c6bf197d32ee37984c7028232ea248c047092128e602d8a392181419689486909e871b9c0a08f42a0c707d4061506180ee4cba82fc065013d414e1748324a0a343ec84e90b6a09f13cc0ac91068c0b01b40998604a09b01b49064e578082395a81bc7211a1502ae1ca85c5015540be48d90f320431b9465c501d80ce00dc0eb80969ab7356c0c54f5d80ae3d72808c50903e2403e0ac80c490ef2494904425590ee0952806d1dd26322662802c06303a239527fdcecf01313fd601d84729fdf05042c74fe9a3ca025a7f1c38908313d5602b8fe89e9f23449064f438e2247fc91c4f299e86482a790c053059e3bc60a491369d631ae48854eaf80b64d92754c035027a025272bc539091d395626c8fee9ca71ae43874e518f96178a721c4f70bba07ac8b54e398d8216dc299848a9c4f1bcc56590810511387615d90ec9c37386c25f84c91d59386e75484d51d5d380e03582e7013d37ae03c804d04e20302694c809255d090e368828505a2090a3a0c72b05821d0204fc6e7013d31ee40488c11ee235da616c429067e11ba614c0b522192c9e21c86511f0d2c86217864725612aa632e844d0a851d0e0cb8fa10796371211dc0430d9208ea0bec1cd02d201140be45df857642822ddc0770096475a2b1d0611c3a390a22ac8631e990176391805c83fb2b2c9a1883110e1026e877809080bb12e438e86f70fb2017400e80150036026c02781fd2426099c8d985bb0f9a1e0c3be82ad0a423b0a0fec7d92466017404d8059009e158c3e987db00b60e4402a8033002a1bdc25c85df0f121e0c3be82dd03fa11543a18e571ca6389c1b582bb18251d0e3a184cb00ce41c48158f251d6e04ec66c4743a042404475890e120c507f63be87830fb248cc2b187db094245742b48deb03fa0c3c2d08b21164629c418d87428bbf158c1c884b90b7612848ae84b703fa1f3c5928b27206e41cc26e8e5706d6386a2ddc5bb0bbe417c26390688bbf132c26e90588b77394472484c31c85158e2b18e5103b637fa2b1c1dd03ae3c9222ace1b200a132c7fd409b80ba12e491987db0fa61f6404d8e390096013422a924b24261f3c25c845522ba0e442ef8563155216ec7fa4aa98972133c8388f25200a41cc1b585bd18f5158e81b8d29185111562ef9059207e133c82f409b80ba12e491987db0fa61f643c187890136012c024804d07220b742b1921308a9158e02e809b009212e43c48783009a0b743e987db00960e443ec803300360074919856308ab11545548c2d06d20dac7944c2d985a304c15d906e8b7741348298f2106d616ec6164aa9a056408425e901c8ac71c7437b877d0f121e0c91987db0fa6492c8ae85690f8e0c3c2d085630d6a031439a81c9082610342358aa9205e40347f18f4f072e490204dc4b90efa1e243c192330fb2418404d405d8fb201749238e390f061c7425c87d900ba491c71c877d0f1248cc832809b9bd638742b48e0324264574030809b09ae00ec80a902b19ae3d5204dd04f20a2403c80e872b0135387681f84d720bd380e77984d71de137ae3be87891c86394c7138e5522ba15a43958e031bd601a404d92131c39026e17586ed04a247c404d4e39a0d638e472884cf1c9141ae83584dd09ae4112835d04d09a641a2832c4b9093a41868308e5109824132830c4bd099638e202ec7d9248e01747da87f1897a3e5a2efc5df209a12ec83445df8942130c9144455a406401202ed2470fb201747d282990fe1017692387d30fb2017481f905f20ca3ac436384cf0b6e010491487890f061df4810906120c6471429c906b125501764fc86f7097201ec2d080c3249642ec3e787c709021f6c3e9924d00ba493c08e8573018e11543c885df0f791fc67da8f97099e3eba2efc5df0fe24262927d24d0b420582926c5a10f0a1dfc0a68f3d0fe5491e38e924389721272508ca13142a0f245085205806a4812688c2851a2148fe01c8094a473019404a4d11859e344288ec6f3223948ce3ed8f8aa45b14e40209331238948a682284bd20b141ce82f915d23ba3d541cb90149c5730449574e298812102c8ae89990775385e71484bd1c55385670a84bd1c2d41be8379072a44b109c8b0846aa0d7231424947d78c9e1f5a81bcf6120d60dac81b521982b2031a909c9990f9e477247bc5b711ed2a9e553808f164141be83785b7209d480e7fd84bd1fe9480621587f4a3ef484c33951eb87ee36fa3fdc7b90ff546fe2158d56a06b190454a501b8e9a148280bc07f26393f3681a85789ccf11144054da3a036136426690169ac30cfc6d14cd1807233423aec4310eb90cf60a98e66814f010c053412388520cf206ac12301a91dce3b98d608837106c0028737081e0b7a436c07310d918e60238fcc87d30fa431c51bd8cae48624b4c19112d145ce23b9172a3632f8c2f88be0a35b46b464a85ff16ad46b630185fd16b531962208c64a34f1f3c2f1519f888a27c2764c64f1d9219d28cbc5dd21a130f68cb86030bfe30f28cbcb2d0bfa2caa8cac1a914be17c452d4a4794be291c6c389fea313186430984b6a30f)) (q (ReplayFast.packedGroup 6 0x27644f88a57140606a422385ef14c23b224f8c9d90ee225ec32785150ec21204321858313fe49dc9658ec912be17bc33d8211041e03ec0c88d79232927664bd85151d3e1d843b889d9140627c43218e4493b325ec28a8e9f0ec2111c72091171d9125e64bd85151d3e1d8452689d91306190c3b88e4512f129a62408025003a11fc3bf83450a26143c0f580bc93b3161c74f89d892f7145474f880914d225ec07f8a4da286161c2c48a5681ff1204012801d08fe40dc39085131da603fa4bdc97b0b0e2932534ce9f13b2160c4e98a6913593b161f687b924493ace4048349068e285a3edc3eb0fb5392682290590982392251bcfaf0a2b145474f91171d6616043b09153146e251a759c5151bd13ab64048a4a9bd320244e6497b901225ea28ac7810ef23a7c00e802b0b3216842b580f1018e4804012801d07ea03043f08de90a293a7e2ca8d9c87430aec1d0439982320e62722c4451d9239062f79036946f11143b88a369c7710dc23049e593ca271271bd17d20ee4c1a718c3e525c538be877848108fe3e3c7cc84bf1f5114b62968666802311fc0088f969c5b19044f04e23899a38c246ec8dd121538867b8845e9c3f036c73d455d8c7e157488b4e1da5e619ca70dc17b0e8514560d4851512f9215642a86729c3310c43ab87f49c2f10c49484d9d8c92157228ac7210a2929ae5358d9d1c59383605c8e0c9c2b12247c74ce38eae338a213c44d0f5d0f5e21383d69c1b16ac2894d298f7210bc1c74a6ba03e133426c903094d316ac85b43d786aa0f5c1c74a558b423eba1ddc35507ae11241dd4a358e421e52008c4811f4a004425f8fba945311147644a219f6a3e5c2dc8f0c941b19d433b8d6f232924e62c386769077193c69446ad835240dc52545638b323aca2aec48308fe4b92242c28b048d0b763238483090a081c35641a9835215742b184b9004a007416e83f724324ae406042dd804a007405f8343018506a694b81a905ba29542fe8a508fe30d2470747db8692031a39fc9391076042a0d4c2dd0ac612e42408025003a11fc2ae8a0d0182056439f81a90fe21f6c25e8f8508b23dea3edcf8308b23de20d4c4b90ac6009400e8ebf01820b7424087db0b5a17a40d44a0d85ba158c2408a0d0526288425e8a289443120423f8f9309923e32506ca0d0fe30b74240847f0fe23e92506c55d05ba12045068f8508fe12f47c14a0d88b2283439fca2109021cfc514c4d51f39288623f84bd09923e4a506c47f0f12283425e8f78941b12047bd455d85ba157424084bd099e3e622aec48108fe0b747c784c31f190b7616e87230ab924b615d82888d5b197431e46a98dc2394a16ec6a9003a0b741238d530489157623f8f910aba12fc7d8455d89023e6a16ec4811f36007401284b90ac6030423f855d05ba29a40ac9027097e406216ec55d003a009425c856301821ab4241847f141a24b425c801d004a158c060847f223e05643c185a905ba3a7c80c8a352051283625c855d003a00942b180c1141a447c0ac87831fb528362b184b90d5a0094241847f125b24b40a6877f1f9924b681184bb2031157600e80250ac612e406086ad090611fc2ae892d0f061ddc3ab8a0d14420ae451481471f9928a675984bb1d592886240847f233a3d82496c47f1f6212fc7c8455d862e00942b184b908fe1574534911f05ba2834240847f125a12fc70d82bd209124b67fe82bb20d91576496877d0aba12ec7d3455d803a009425c8563018211fc7f8904920820aec506855d1442160c9508a28946b14e451a4a6994d2410425f906694d3131425d9046925b0c5c3c8801d004a158c25c85a10181158e70685630996400239fc48108fe3e322b1ca6b0d52007423f85631c6629a43c187890efa1c8c3788e4d1c46393c12386c30e56386402382bb0e7e24b440c8e1c8ac7120423f856314d64a5c354801d090a06a471787830f121c8c71d86f1048e1f7c3e98e151c2e178c31487f925a610c471084bd1c6e391470f4e219c823884722c2bb266538be240847f1c5e12f42648e349c774a5c0d48a6b090211fc24287830e461bc43f992010c52178c7e387db1c2e3b142fe8a2294d738ec7224a69890211fc89541a9835229ac2f98a689c5f38bc26a8e3ea00311fc24084d71f193836240847f1f223e6c2608e0c9c8b120423f90011c6638f425d8e44a003120423f9001098e134c81d5001890211fc82084c120a92796242864f088219dc4828465122e200c4f287bf0c2645627e3c481090a469a681d0011f110e66229907880bb196c681401189023e9484e84b908ea009400e84c1097a3ebc7da8e1300ba1f743f18fc91f8e3e2c363879707321df43c180c1018645bc7e18fbf029e072479d8ed700d20e6c2e6801087333e2c145827f1ede3ddc1cc8047234a42047a650ef890211fc8778f8d098a3e4a877c4bb09a23e72839c48108fe3e5c25d8fa49c7741cc240847f1c75365e26c8d969c7738ec71784c31c6138ee26784bd1c7541ce26b90728cfb19f47d74d0b8e42166468550e18b36428285bc48108fe4c32850c4810906198c08d8576a13f109c2374d6f8b0240da33ecd6f0cfa19fc847509d88fe3e5a839c48108fe13742659038892716f424945df8d8a177a1d6c19509a2427a1d4c3ad075141c60bd8b8ca0df01e48f94fdd80c204dc26f80949caf) (q (ReplayFast.packedGroup 6 0x53c69b4991826e440a4c4c0571d01261e0418215076e42f24c1c26d218125f60a08ffa92df0a0c8274485809a12124b2d30521b9258e03c827723e924c601c8063012d210e0b681e300960a523e0c13902151e5e37090cf1ca51d4e1608c128e5b014431c46d7879235da360c3cd1bbd19f603c827f23e9196e5a3910f1d5115d613b8f148abb019491f409f85e601ac04f451d82a6464228ac27b20c5120e37289208903131c796447f826a0aec8544475851a403a1edc1551b150de6098819e83530f3c71b419f857228aa095d071170503fe07f812b188e17e4622412b8bfe17d462440ff965a2cc42f88b2e81b3004436b935a800732c40019102819f1e0c3fa401387b63b6a008c65b13d638b400880130c32033c482865b13d625bc404864f132d004e06789050026196c4f5896f1012193c52d86410cee292450640cf8022033c30c8d0a819f1204008896f0cb627ac232883b0f7e255c06c86790322366421d812b0c9e084407d88090026291c1f38a5b0c82283448888b913b225f468380cf147628cc1958ff881b304ac4d340138256269c009896f0cb627ac06c89050876255c327848281fb0f9c7fc40d9802206a430985ef0cb627ac4b788090c9e157450640cf92de10ec32d89eb1012007618f8dc8802712e432d89eb002616046ce8a4c802700440d486130bde196c4f5896f101204ac30e8905120e1194475883b0f7e004c5038a090c8216bc48b89f507ce033c25c865b13d625bc4048595003a0de2067ca03091216fc3d4812b13de00ae39187e68027196c4f5896f101206a42f7861d120a11944ab80110c2610ec3278205042219e407d80cf1a0e03f40158641002500ae4b7865b13d600440d48613101200ac28a8a3f096a288a009c06901f6196c4f5896f101204ac00881a90c2610ec2f7861d120a119407f883b0dd2241c47588db0c9e00ac2408475033e25942bc859514c6122423f88a90a7614f40b5872b01b21d9c499801288ff1ba4311872d0b8216fc3b381690f2e24c48da880f0d8200f429f419f8cb627ac4b78809025600440d48613087617bc30e890508ca03fc41d86e90c9e120423f85af0b9a199c396876712621474244903e819f06a42f7865b13d625bc404861d120a10ec4ab812b0c9e084433c806901f6081423280ff10761ba448588d5120e23ac015848108ea258c4c389890c8216bc3e0819f0b9a15e433385950e5a033c4c1848909c613942e085bf0d7600dc3a9448393e20842095c12b0056120c24086630aea16040088fab12de202471689e50023210c008865b1bd227aa32dc65b0c8e423c343840f0ff21cdc3c38004802300444f592970cfa00444f5802b14ad004600889910bfe2782008c01112df210c4e64011933a00444b7499d8876193c4ce89b3063e108c6e48f73116e237c2aec61d0b0215724cec99d062e00ac7a389ac933b10ec3278d531c5a3dcc21089be932f35bc33b46f5854a0ca418842dd88420b7233fc45f0c861bd216ec3cf08bd017645c844f260e0f1c69e402f8f9e38c2012d0d922aa0bac7644011805e27ac00888431bd100460088024805f00940d4859f005619fc02e4025908600ac0178025132e27ac94b86150c1a17bc525899d14be296c2d782dd13fe070421c81990c423cd43fe8f3a932f210c4e98a4b21c2210c4fb8447132e00ac240802f004a120c2cd8d8f0af207045298e2d01f617e40cc888526463cd442c87fd10361f1452849d393a629044ff88431d5a26740158481005e009424185a10aea197c0e08a5f03323cea520c8090902166c23f87211482144a506c6750bde28324e9d0e113a5295e2c0805c802341cc0084a498056120424185811b1929062d5802b090215e40a68e410f2614347da4a379aa2369250bceef1fa640b24f9cf751f820bcc76a49f181f62766015848112f127162268c2c875716ac1d549398c9e24e24bcc5a10af111a61a2846890873b4c4d646b3908619ca358c447110905ce0b9841c8d5b1c843f6451594ce245c5244407840a111c203446b823a0c3a1d5c7210f250076012801d01821c8c7174379890211fc724435f8fc6031a158c6c3245907b63f1846a805700ac095d15713d503fe96588050ca62822015c7611d3e25e4015911712f62732015c7710d5a25e428a8e9f08fe00ac4c1898701fe38544be402b9d3e1ab4015801d01e21454240802503da04ac9138d0d0ef64b4a0f6c44d0cc6150c1af82b103da4b1a1afc1a913a611342a182b10d5a1454240847f14d2144484580c685631ab44bc864f0a2a3a7c240802500560ac488b887d0256489c969877b13890ac622682070d6200bc359802b185a10ac43e90ad08da0ac43bd8663083a48042a1837907560d7a356c51521423a7c28a864f12f21ab44ec8809139a0d2488b89c588563c4c6d389f1138a0fb4694841108d527c62f781a9206e296c2ff899c938b19cc4828957132227c44e289e093e327cc7d08a40938b05ec4d38743138927664bc8a368d5b3a7c3568809222e27c2356c51512f23a7c3b086ad01f61fc461489d88d5b3a7c88b8a1712ae24144f8851512f2193c75986731c1e17bc3564a179d3e445c4f8851521423acc6eb8e0f13ed27c628a90a10ee225e4327876118224b2c8cf880493b3445c50b897b9012454a4bcc51512f242844bd8e9f0ec2) (ReplayFast.packedGroup 6 0x3c2a685c07b062e08b4125820309da3ee406080bf0d7e421c14b81e900de3ce2683c1411a0b157488a86f699e7052c07a46838dc2089c0a084df196e3f643888fa300c6248c79c88291476026478581c903b21a0c677c5dd1f6528ae141827105ae3dfc7ba916d14563b52675c6e109a249cc48e90ab0d7a1aac562800100763db4708828304e23dfc8438f7499d301e4026837e99c70534660ccc119bb1b9465591b712363c2c8798a65198f16d479c4cc18d7a0a3414182771f123db47ba809d1d22466479c8caf9e16210c48e4c6d8cb6041c73c8b2594763c2a194c07d0102171a185c1d903a63c2c51d8f3882cf1f241ae83be801300ec0b38009052a208c04b425f8076135c8fe420986da075c59241bb809a3c52072c5370d8a08dc682874081b3113c19481bb089e0a94185825f0862036407282091d1d0366218844f054a106c87180d893eb17c44fa459f8c5a167a0d4c4210351124e0228492988f13446cb4c45899e38e261dc065240930463288cdc86b310bc1ac46f780ca23fa115c22b0ded2a6e1f38c3a94cb012c830467d8a1a19f252cc27b20dd07960f28f548da31314826423b86de08ea242c6d109090bde22082f693b3365468b48a380ca228a4b4c44f13b1148e32f852291fb092c4b442a993d60aa2366c42111f910163668f6687ff0ffc2024a51807e487a527c3452259290e1f38f18947b197c6ed4a178c822e324eac439003926d67fc8b80935f388433a435788720d5a046c43101192276204883887170e2c983481d9bae0bac9654151844e3ddc1128f6f05d20bcc7c08ed706820d1c0a6814902a2384c73d8faf00ca305c5058fbb05821e147df43ef807e32bc876435984560894960422980de23fc7e091771f6d03c62f88daa81df0f241a78fd0811b1d5c89a401b811a04b400d8225005203c411480ef06b2311c1f78e69066226a21f7c9af063e27221acc0f1044a08a4096801b005203bc6d6422988622272078c12d06b203c4046818b1b5a26bc4ea89b50636279c4e485870c8607062118a0481e308a411284310eae0b82046c18b025a006c01481c1237e21f47ac808d01e226146238317068a39641f78a27141e27b42c3881c940b10ec4049170940339cc73684d51ce9062e590818a903b26ec080881c93030f9c6e846158be234721f7ca3d140204044c043d987b22a6a1c5c8af12ae11944e0418582363cf2016c02d07f23112016c01b005a0e2c0c286151e190e2e1f7842f0715277615c8cc6939f0c6422d49c19bae374c965499f8c9e20124c6c5ff13fd18564c6861513b926164c2899f081208ac11283ed258126ee3288d2e93471d8450b82eb05d23bb24cfc985089611242268433135e26ec4d189c1136a0d3c1028f7d10ae383c6bd898c930b08a4115842b083a18bc96d80048d57134478741c1840e1134608408d8852006c114822500520cfc04691348047089c011802d0456070463681c48cab1f0c577418ba526062a30ac17b137512de32a819914a1062e94b8615139e4a5c30b802d0c2a006c01180bf130a1abc30684b70d5612740c5898d044a26ec0bd899f1e061304780499f9bea37cc6f784bf1bf61f8c3ee8df106d637f24c2d297005a183400d8617031618543238023044a267c5218a5914ca28140698a4f079e167c05f8985011e38143f08e0894cb29944cf8023005a191c10681990382167c52c899f0036008c05f8985011e3802623c9af01b627521acc01b005203bc31a8358988b1c8c78e4c3b83664762609c81318750e2e00d802d045608940c3838a913b0cac67145a38b461a220edc3692192076c44e47038e060ff2608c42b21312bbe1a78f56955318b439a4a9b84ae437a236c07d010a489a0b9c23f15dd034e226865d1b2a2aa454d820708564b54856846d01a605ca596c2711b05188e29e86230b812c6621c831d1a3e34ba534c2ad2035299e2cb922294c7162430e4a618c86161c5934a5f833217e468e4a5b823649fa42ecd790af206443b0885c94af0c6487b4a538bf219d2526c64d13fd1bd640482dc85b3202452640d9854a1bd4194830b212e036416c473f8e7e1d9a528c4391b8a083a526c43b1015292e0cc8d4a9493134c32d47a5807205042638cc08def1bdc3d286b4948f1f3c0d98d9894831af403291cd1ca928fe01d84d300ca4cda15ec2bd01c528ee0688051002128ce26b8fd48dfb01d40a391de831f1bf43fc872f031d28ae03588fe9447010c388918d123a05ec58c44918d9616e42484a0d80c233a2504c1cb1261281e3658931221e124237fc72f0dfe1ad2501cfad1daa04dc70849ff8c8219d24fbc7230f2527d62d7864d0ba127c632891010ce50ea63808303075209924f7c4c724550046008907a8553004415447b580221ed20dac011036919b6008866c8e9300443a441ab802206aa291c0110a4527ae0088cea8243004409049e58022346a1f4c01107d12786008935a882b004420a474b80221d2a4ecc01119dd1dbe008876e93a7004467947cd80221f320dbc011036d1ef600887bc81cb004407242a780220a9a4e6c0112231063e008818e8d6b004435a4031802200c24dfc4d31b7526ce37380650d7e00e44d991cb137e025c1e58edd239126fe35f914093671b9c4d6c6bf24350b5616a8ef0934f0194451855c933b1314882904c932f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e01f8f7f021a39e402a81490142384403a808b0972136c0608fb3051a45ec54086fd0a923e22045c075007e3dfc0a480550dce1afc388891d1236432c83f89531f4613b406080bf051a3e248648ee3011502860868e79007e3dfc0a480d115b63ef402a86e70d7e03ec6b48d6b00ca00e426f89b30c3e417c7c4891d1236248c17290cb20fe20a443582392396025c15982bf056e0d3c21e9137114a204c17c85470aa6225445880a115de116c7d1819103a6066c040821b1f66119c2748fd7192d043607d803f1ad20434708806509be04f460b89a6821b1b9c35f803f1efe01d40a6804f021a3e8c26285570a063ecc0f4893b1f12253c6198f391e1605b443641e99f663e8c262858101760c947c481e90bd2171c7e486890cde31222abc04f007e3dfc06080bf051a3e241928fb322f62a048ef85499f8a3ce444d8f0a864b1b9c4a78c330115067e0f18f0a821b013c01f8f7f029a01d437386bf0ae613b47e080c1017e03941468fbd1f121b5487e8fb309b630cc04e808b9e16078c79c403f807e3e8c0868e1101163e541018fb90a923b542b98fc105d20c940968147033e39e2192c08b1f2a0434708803f1f46152476a85731f820c947d682031f72013c276807b062e08b412587591a16136c7d94549821a384401f8fa301163e541018fb9064a3eb427682e724120de409c88711cf222248dd832105763ef2192c10d1c2200fc7d1808b1f2a080c7dc86e70d7e0c9443b8ed48117022c4438fac8117022c76a803f1f4623fc0458ed5021a384401f8fa30dda15244dc8e790092051c4a88fb909f22b622a4c54901163b5401f8fa3021a38446b584b909a2133c7dc8fb30df2492c8cb85d71e7215b4037897105660aec15c8fbd1cf2155c8b6454981163b543658047021a384401f8fa31ad604b44438fad027e39e402488c914620a247de82b3226e14a42ab8549147e3f043768d1b0d56133c7dc8fb31fae492a51fc08b1daa00fc50ec5731f4523260458ed5007e3e8c430907f119223fe2b98fc09193221c7d6808b1daa0434708803f1f461bb41748d1b11fe093c267806f072a3ecc7218f38910f022c76a8325807e0a4e2b48fa28117011c01f8fa3021a384403d8317045a092c03583251cf20124149812d02723eb427985671f8223fc43790cb14623ef43c18fb90eb2022c7d9429385ce011c4648fad11ce3ee41498a1d110e0a2250ec2bb1a050a4e0868e1100d60b9c07d831704963f0418786ed239e455c7e4845910123e241498c269193043470883251cf20124035803f1f46159c0aa8fc10dda23fc43790cb14620a247de82b30a9e03cc0648a1c864b01ac365803f1f460ae492b8131019621841f7907f0a6a23fc0fe410d807e3e8c01c810d1f2a23242698fad0ad20c9476a48c991923ee40868f950d9600e401f8fa3064a3b542b48fad0282341c51f8fc10a66340a192c135064923260868f950d9600e4032803f1f4613648438f4303fb23247e0410d80ca00fc7d181fd1f721b9c08688ff24123f0454fc5731da9043601c886f20fe432c0869003146212e473c91bb1f7907f601c8065007e3e8c27581fd153e3b541738a0d10462084865907f146209447de868d23763bdc73c4a9f807e3e8c2b485731f5a341c7e041fd807e3e8c27586cf0df201940fe8ed50ad215cc7d68fc10282137447f8fb310ea2a7c8cb88291e1632b479c41fd95963ecc26e81fd1f592b2e01f8fa309d61be401c91971e72335c4d6c7e31f110c96173803f1f462b2c5188fbd064a3ee43bb87831f823eb42698d04864b1b9c26c89ad0649352e26b8d298fc63eca565c06510c221a483f882911fe28347e084d31193159c7d641fd807e3e8c2b48ed51f9639e40fe83938ace3f020fec6ed1df500fe464803f03fa384401c84c70982132c7d68f951f663f2c8d08e791e1604ec3f18e111f12075c3be91fb1f8107f601f88c90de601cc6948f95008e12ec25e8fad1f6607f41c98f89159621bc69ed0cb1a6f3d34697c7dd1f892b2e47f8acb1f8215ac76a4d29807e12e4464804f251d34363be8fc0807f343401f8e109a1b00e46948fad1a1a39e409d91aa9a5300e468fc1412355343601c88c91f963e5436589531042218445e8a0d21da2b1476a82b30a5233ca464cfb91b623ee43798317045a092c25c84cd098a12fc2648e111f5a3e547d981fd1192013c3ac900300ea218476a907f159523267dc8e791b6212e425f8f950933153424c410d8d7e043231cd2091da900fe01f8db11f7108d66478cbe807f497c76a8075007e39e40248953028e218445e86391f2a14148dd898b1f7a0a4c3628a3105763e2402182351e160dac7b48fc4807f23247e08e8b007e28c4681c7771f7907f63798155029e39e476a82b9007e2b2c0fe8e2710de14a47ca90cb13f621ac7dc40ab8de601cc421886f1196472c055911c95b32b6468180771502030405f8fb30526078c6868f889a073e8c681829307263ecc68bc5e90b8e30fa681cd031e712b66125807b13f202fc1498f891a2e3ce41e0839715b2347c7e085670ae63eb409c8ed49a3f0c5c125876105d2346c6338fad0ad20c3a68dc8c91f46341c708807b0dda04b409c813f1daa39e40248d0b1f2a25447dc84f913f202fc1498f891a2e3ce4771886f2156432c31c4d17a2c6078c7d98d0d9d22) (ReplayFast.packedGroup 6 0x10c07582eb1f821c0417286bf062e1b548dd8e790262032c80182b907de21a42948829093600540278267217e384414e8cad075e3ce20e2c5671f4503ae1bc8e79237603ac7de8fa314620aec43290cb1112247419081391f5a159c086c6a91f8103ae37286bf23763ef45168a30800701d47dc8f0b0dba000c000803d006e39e470880eb1eea482443a88d101be3e8c3688fad09fe252a075c6dd00b603ec18b8d6b04e201e451c92a51cfe3e8c7de87011f822914075893709723d3a001c6dd00b603ec18b80751f7235ac0018e11021a09c403c8a391cfe3e8c380806d1f8203ac25c920d2386233473c8933254a29147de40eb84e243346f580eb257504360018e110dba01d47dc8f75241221bc43a882f11a2037c7d186d11f5a13fc2ad90cd12963ef42948e790262032c15e40df8dba17aa001c6dd00b601d47dc8f0b026a02040eb81cb1f123ce40018f75241221d441492432471000e1d7826f1fce020c13191b31f460b9436f84cd000502067ef84b901023e8c273897d1f5902067ef84b9247620848798061241901d678580751daa02047bf810d1f46037c7ba803f031b15247b640df8406384409a803700c206342a480551eda39e415c80cb01be042c1728cd304fa3e240e28c7910c648ea06fc0cb006e20dc41780de821b02047bf80751daa1b3c78581f71f5a3f2c27e8e79007a0a3c7ba820913f6126c8668e11002a3db408682331f6508267e58e79019604c4294854b04123ef2147cfcb1cf2032c09884fd007e3db49a090cd1f7a14a4104c2bd105a24bc3be8a451f8107de03a8ed500da02047bf86cf1e1604e414781f7009e12720fbcf0b01023dfc03a8ed500da04e414785811c22058c01b84c723563dd417c87e31f12071480e80e514fa208c34681f7219635ac10442f980ea02042c081631c223dfc78585471f650a3e2508d6b097214142808e111f6600dc8d581d91eea024c4118821219643cc25384a50d1a171c104c0831d7a3dac7c48ee71ed9020603a87890102026c70840919e2e3f02040c0811e1601d476a87891f5a0244044828f1f461f8c8b187850fba3e240fb8fc50de20822147c4a12519024609b803700c20a3c14282791f123db47ba81c506d2024441181a321963ce411c91630d1a3e8c072c4c71321020603a8ed51e163ecc0408e110406013c282829113f61dfc7d18fc108f201b4375809b1f9602c40ac8e791eea030401e80cb044601dc79c85c702d22ffa04dc203251902067d980751e1600dc0ec87891daa01840448fad14061374049882511ca16443378fc880eb3c2c04d807d00ea020403f8f391c223e8c7ba81cb006e0be47b680e51efe154c7d983290996119c87f911c81cb00dc02f80ad1f6614048418fc5135a00dc1b68cbb07aa3eb204dc09b1eda03947d985538a023f7a1eac1c51f9639e409d8091104e227c1ea8fc881cb026c7b6854901ca3e8a233cd111cf20194049813d08cd15262758fde81cb026c7b680e51c2235ac7b58f751e16076401b80650996466a072c5051fbd026e78580e51eea439c7bf809b1f5a3f2c2b484fd1cf23e8c0868fb30466384413f804f132d08ce15c8043027607640338cd901223f1441190cb18f205263ef8f88821b0ae402191f91c2204ec033814904fa3e240e288e281373c2c0728f7521ce3dfc02186cf021a3ecc28091f91c2205040a4827d1f1207141b48497093a14a402a8e79057208cc4328869106220a404d4149a3f2384437d91b30fba1f8c1ca8fc51f120714920410d9e1603947ba810d21ce3dfc0a485471c2209fc02780c08a8f17bc044814109ba07645578a7d04fa08020a4cf0b21ce3dfc02184b90a0a13ac7088fa3028207640338cb70bbe340c7e0410d8b02439c7bf8043021a3ecc0a484b90a0a13ac70881651f46076403385df090334047de4149a1ce04347d98f7f0292384413f811d202d052609685810086022426e81d902ca02648dd88231f7a432c518410d825a16047bf850123f238440b28055237606347de8fa30d8a0aec24040e5807e3dfc2a38fa30ae615a47e08fad021a052473c80e5057d151e01f8f7f00860c94233c7891f5910f66948f88864b1bcc01f8f7f0142384408684c723cd0be601f8f7f0142384401c86cf002a01f40408f391f4602b47d985010939043601f8f7f01163ee40508e11021a0a3c7c482f90972131c26e8fa31f6645fc2b991a10bba17147e08f0b1d9a3ce217cc08b1f7200fc7bf80a11c2204341478f89038a00e40328097104620848658f4d1f8a0be47858f6909d607a217cc08b1f7200fc7bf810d051e3e240508e11007201940e280971046432c1b482390d8a0afe3c28fbc83d3254c7d141c583ba075c7d991a11e15043601f8f7f01163ee40508e11007204340f484eb0a023e8c7d980ad1e720afc785805902da07142e292590392061a0e2c03f1efe022c7dc80a11c2200e40f484eb1f4614047d980ad1e72043415f8f0b02da01946b582f910423aa404b8e7903920c2c4879145038a114484c42f9807e3dfc0458fb9014238440f484eb1f4604344a942bf807e3dfc0458fb9014238447d980651e5107a60458fb9007e3dfc0508e11021a1b3c557813d1cf2015424e410d8972131c26e8fa31f6615cc8bf916323421f8c7e085c51e723c2c7668f88814301d40a682911315)) (q (ReplayFast.packedGroup 6 0x39e410a8fc50db2127427484fb1f463eb44b980e511463aa210ac0651e16037c053886110d220a47548fad09f608540f441db844600f47b680751f72029402f8e110d7e3c2c0ed8fc521a6029a0edc0751f723c2c02180df0db2127c24e854d09d23eb47d1808b01ca3b5202fcf0b0086037c0018f7f009e140c8bd828d245e07d491080c30a3a286c7e28ed51e72017c73c80a7019641aa052c03d1eda037c0018f7f00ea3ee40528e11009e0a3407540a5897201d47dc824b00ca133426f8fa31f5a085402a85671cf20294430907f03b60942052c0df046e02947de42159a123ef410a82c1093239e210ac0751f723c2c021824b10d6218483f82510ace076e2b489f2807b08cc01e40eb897207d4061900f00f63eb42628fa2807b000c7bf805b0dba0a041228d6b048e0ddc67b8e791fc23f1406f80751f723c2c01e8e110a060d048c8403d8d76019401e871304a6246c491839520fe20a41288097012a3fac17281c9039604b476a8f39042a370a06fc0031efe01d47dc8f0b1ad63ecc06f8e1109c203ac7d181db1f12080c17c8f6d00b63f844c18fc51eea1aec8c042f980ea3ee40018f7f01d63e8c0ed8f8904063ecc06f8e1109c23c2c35f82f923023dd217cc0751f72037c70886bf00063dfc0758fa303b63e241018f0b1f6607642708037242209d479c81f91656334c03184e70602280c7ec42038dce1b847ba8fc1010e07ce13a91e083b703ac7d180751f723ecc06f8e1109c2000c7bf8f0b03e63db44d98c3303b63dd437083951f820c0c85841f380ea3ee47d980df1c2203ac7d184e100063dfc7858d6b130607cc7ba40eb9e163ecc06f8e1100ea3ee4270806701d63e24086d123203903ae03a8fb91e163ecc06f8e1103b200dc0018f7f01d63db402d8fe11f8a1aec88540eb83b20f7a06fcfb301be3db40868fa300ea3ee437280eb0d7e000c7bf8f0b040630cc7c482fd00ea3ee4372804f00063dfc2da8f391d7e399427f814d1f5a0a3e3688ed484070a3407f410d9f66037c7b680eb00063dfc03a8fb91e16043413b828d1eea35247c4410d9f66037c7b68f0b00ea3ee40018f7f009e03ac276810d1f120da461587eb0f7617aa086c07b0182054c73c814d1daa032c06186bf0086088475f8f3902d201a450d83e7101e477448e91c91ee903fe6198f8881d7013c0018f7f00ea3ee478584b90992136c7d18fad00f6156c0ac85671f7a03047e0828d1f121e5c86440df9f66000c7bf80751f72037c26484db1f4625bc7d640df81d6037c7d140eb80063dfc2438fbd0dba0a0c67b8e7901d6013c12282b300ea3ee437286b90e1a2474493868e81d714a429b90cd09fe3eb2001c0751f7204347d186e501fe17140018fb309921c5c2514003800603ac7b686dd21f903fe0758f6d0dba000c87e810d1f46000c0758f6d0dba016c03a8fb91f66132410184ff1f5a3ffc07f8715051e246a07fcfb91f463ecc26486e51e1603fc79c85c718e6073c468892313363f1423881fb165d03fe12380ff1cca1ee43f540ff9f6602dc2d180fe857b44847ba428f84e2254c7ba420381d607de7ef8f6c821b000c07580df1ed9000e0758f6d00063b5403a8f0b1c2200dc08681f71f46080c119c4b91fbd080e2b48e111eea01947dc8fad02820254410907f20a623fa0fbce11021a3dd403a8fb91e1600dc26681f71a3e3eb20fbc0751f7213340868f7500ca3c2c01b80eb1eda07dc1198fbd0c3e4cf4491813b040508ce785803700b601d47dc935325fe3eca0fbc0751f723c2c0868f750d723ef40528fb303e71584414892312a9043603a8fb91e1600dc0758f6d03e63ef435c81f71f821b840868fa3099a4cf40338711028204ec4918fad040739e441491d524163eca086c0751f7207dc7e086e103e63ef435c80eb1eda000c76a8f0b040615a43888fad124620a408641f783e63ef403a8fb901d63db40018ed51e161a6c1378f89143a133437289fd203907ce0758f6d00063b5403a8fb91e1607cc7e0869b04de3e240eb856b1f5a137c4be41f380ea3ee40758f6d03e620a449181f722ce3eb20fbcad1268107ce03a8fb901d63db402d8f0b021a3eb40f9934126a63e8c25c8fb300ce482a086c03709be050465b8cad01323e8c79c81d71fce3e22075c0031daa01d47dc8f0b008603ac1198fbd021a247486590031a0239e2086ce111f7207dc0868fa283ef38447dc82030ae607da119ce11007e3dd47dc8043045a0c5c5188869219620a448e810d1f46080c4908a090dc23ce47e0869b26ba483a101c4df0ad23eb2086c4cd090503ae7dc80eb21962474101810d04663e8a086cfbd1f7215cc08642038d7e1b542ad8fad197e17ac7d140eba00621ac5188e7905663ef42aa916c800701d47dc80031eda1afc07582031c2213b427f8fa31f5a1b448c28cbe840703ac25c80031eda01d47dc8061026a22041018209890239e20fbcfc10dc22482075c0031eda00fc7ba80751f723c2c02180eb05ca0bac7e081f71f7a28c4865891d0412384409a820284133c2c02180751f72444c35b8f89072a08cc7d18209246e3ce47e281cd248108ce35f86e50e1d08267c480751f723c2c54e81db1f65080e03a8fb900063db47858043146221a4414803f1eea28346568ff709c23ce47d18a9d1f6507de0018f6d007e3dd403a8fb91e16) (ReplayFast.packedGroup 6 0x19c8f2893080431b2401c8cd106d644fa006c003006e12e40068f7500863e8c372802104163f1402d84fb1f6601d47b683df126a07740e9891b1f123ce48798083075e0e1486d407580423ffa02dc0211f5a016c7ff8f6c804300347ba80431f4600dc25c8089000612540108fad00b63db407580a700fe020c7c48ed514063ce436890ff1e81016e0068f7500863e8c372803901ca3b5403f805b1a5a3dfa010c0370972000c27d854d0a963ecc73c8fbd00423db466681c90139008601b84fb092a00347ba80890006016407580a70042020c0ff8186801b00dc25c80030dce003403a88231042432c8798081021a13ec273854d0a963ecc7d18e791f7a16d411b8f3903ca3db2086c037010212542948075104a239400684b900063eb40868f6d1eba0a047f78f7e821b01d441489230dce00dc25c8920810301d44148923006e12e4001820b1f8a1aec8e4407580ca00dc25c8089000601d47b680390aba025c0e4808109f63ecc04ec1d31e72016407c40819f5a022c5014075801a00dc25c80030dba3d741c082811efe30ec73c8fff0a9a06247d681c92455003637380370972000c7c4800d13663dfc7b68225010201d473c82cf0dde3f1435d899b013a246c79c90f31476056c25c80891406448404c8fa303ba13a47d940818dce00dc25c8003104220a483f89230e62266c79c8fc502da3aba03ac03500ca12e47548cd503b5003601b84b91f121c2c0448003062e003473c80811eea0a6c37389b318763db441490af00e9020601a80370972010c7d1806711023db4075807f01063b5479c81d10101003601b84b9000604340068043810e010a086c3170e1602247c48f75053626cc7b68225215e3f1435d809d1c06037e79c8a3b1da900367d18f89001a03ac03f80831daa3ce409a81d101be04347d9400d9f463e24113800d1f821b9418b80370e1602247b6829d00721a6c76a813501ca037c0edcfad09f63eca075c05b1efe010c7d186e5044e00dc25c80030dba029c7c480eb1cf200d409d910281d73e8c04480370e1603ac79c81d1021a145c0adc54d1ffd04363728037097213ec6808fad1f7a27f44f740eb8006016451d8ed5026a037c7d981e701f1037e7d186e5011200dc25c870b000617bc0ee851701321534414820b00eb248c4cd8fc4801b1b9401b84b9000601d47d981dd001a246c49190f3105216d4165800b1e72017c76a40a784de3d7202dc0431f461b9411380370972000c6b580a71f821c0418191e103e609b47c48f6d00b600e47d984fb1f5a039476a80df025a04f473c8a3b043609ac89c40df80724c0a053c0431f461b941138089006e12e4385800300b235ac03a8fb30a2e016c7c4827506fe3db40538e7901be3ce40e985b521fe24c206fc227000601640b68aa1075e098c17289e5198a3b52053c0751f6600dc25c80030a9a082c7e2893507be246c18590f3014b0b2c76a407580ce00dc27d8fad198625cc35c820880b7000c0ee83df1eda1b741368cf7267e39e47de80351d61010e11380370972000c6b584e909ce3ecc7d680431f821b8402d8f7f13063db401c8921124620a47ee8ed50602334c13a8f8903ba395c0058f3900bf28ec73c405b806e139c7d6804309d23ecc38384b9062e25f4113800300b207740e98f891e7205b455083af006209ac85f89e525f1010e01b84e71f5a13a47d987070972000c0218f8903e63dfc4be81d31e722a841d7856f04d6483c83c4043806e139c7d684e91f6612e400180591ad607744be8f7f13060c0c7b690b10d7e00e41ca92411f8a082c0218fbd199a1c5473c891d1246432c41482391cae0d8479c816d2189010e36c89e121aa15142b787a0806f000c02c88110eb61272001c05b1f4602940218f3900e2017c01b8f8900063dfc03a8fb91e16029c7e29007113638447ba804f252a16347e0815919863eb2053c0a500b63e8c01b8f8901be01d47dc8f0b22f638447ef84cd203a48c47b640a580b63e8c01b8f8901be01d47dc8f0b0972140c70880670219010e021805f80ea3ee435f81f68087016c7d180371f12037c03a8fb91e16017c7b690c910d220a40218fc522f63844266901c808700dc7c480751f723c2c02f8f6d2192432c48e805b1f46010c06f80031efe401c4cd8e11098a013c540809182b23eb202fc05b1f4600dc7c480df00063dfc03a8fb91e16401c70882832441016e06f84e903ee010c01b8f8900ea3ee478586bf145a4322021c0371f12037c0018f7f00ea3ee47858d6b0dca1b9c3708fa31eea3f042748983153a266494a83031eda3ce42e28e112162432403181cb02d20e540ad403780063dfc03a8fb9006e00f637282031f4500de06f80031efe01d47dc8f0b1ad600f47ba827500be384402180371eda016c36e82cd13060dfc67b82451f4601fc0418e790592133476a8f39075204bc0e5809080bf013c28181f51e29010e06f80430fc23f12021c0031efe00f47ba827501be01d47dc8f0b014e2184423804300be384402780ea80bf12e413a84cd1f4648448ee899923823ce2021cf0b014e432c48e807512423ee201ecf0b044600f47b680a500be3844032804300aa39e40ed8fc5014e218443488291d523fac7d68ed512a60a4a0edc7e101bd010e111803d1eda01d47dc80a500be38440328f0b0086037c0018d6903b6))) (q (q (ReplayFast.packedGroup 6 0x20c7c491b303ba0e5404b8821104e43cc44f83d31f9211647bf90e723263b541658fc08073016c70880090b8a000c7ca8d6b13323e8c26080591f661f747e2805f1e7201f47b6878913123dfc03f80391da901f60018f95007626b422a8e5680bf01647d987dd1f8a016c70880031f2a00242e289991f4613043c18d6b1d7a020c7c489891eda0dac3788c2a80b3016c70880031f2a00242e289991f46130437d87831f7a089c6b585c71d7a020c6938f89131201640ee8f6d1daa333402f405b8012171433e850b24963ecc2dd85c68013002402d807d1c22142c52c407d80063e5475e8f3900ea230c47c87e30fbe3ecc7e284d703a616dc303407780063e543c487831efe24b47de407580063e543f187df1f662a8c7e2405b80063e540048f5f1eda011c75e8f3900b6384433e8a591f6612e427c8fa300e2129446590ab21f601b63ef8fc480b700247af8f6d1f5a00de0018f9509a6011c75e8f390fc63f243ef8fb30cde3f140e988f680173eb409b80fb00063e54269808900e9002637d80031f2a3e240058e11001200dc76a805b1f5a280c269806d00eb2abc19b816280db000c7ca84d300c200ec6698d271f463ce40e891e880b700dc76a8009001638447c486fb00b2334c69382651f463ce40e880031f2a130461f8981165501663c18fbd1f12000c7ca8d6b00b23e8c04391dd1312113c7b6805b09ae3ecc8b1900d0fba3b6c205841706b63f14862836b1cf20b843a9405b8f063ef403080031f2a1e2423f8f7e80b300e4021c7891efd00e60018f95098200ec506882121e60b2c68640378012002c70880031f2a35ac03f90e70d36405c4c48f7f1f823db40068fad0ad21e0c7d18fbd0982019c375892d21ea12a2006c0031f2a134c0a093768013002c7088f89044e000c7ca8d6b097200347d184f509e2021c8ee8fb31f5a26241ca81dd1eda00dc8738f7f1372050473c8a33147601444108f3903fe211c0318009034900de0018f951c2207747d68a031466209c47c8fc90cde1822006c00b1c22019c25c80031f2a35ac006807f21ce1a6c4c48f7f1f823db437586cb09521e9452888cb1f5a39e485590cb02961cb2006c00b097200340058e1100ce12e47c480031f2a141c7d984a51196234c855882b154633447e290af1ed90036708806700063e5401d8a0323ca0252005c22700f2012c98e82e5001616ec0b68a65097213e4018812d02223e8c0648ed500da4744252400b80f24c7417286fb1b06113c6b58ebb1eda19f47d9804b1f12089c0018f951e723b6c1df81d506b600c4064800b0972142c27c8fad1f4601c40068ed521ce03447bf8011937239e2006c0031f2a129446588cd119e42ac8b288f9158a042c2c386088017012c11380790df6360c1ad8031082e2ba48628112800735ac0018059001638440068fa300223ee48d0850513f63ecc7b48fc5006e3dd437d8ebb0162296403c827f04ce360c7b68fad1f12030c2dd8013148e0dac26185c7190100de00180111f7246847d9800b1c2214140068fa3049601cc37980370b763ce42e380391efe02843bf809b13e6403c0f784ab1f12234c1cb82548073003400180111f7246847d9800b1c22141401b85bb0b8e17a479c803f1eda3d7c47e8f88806f00447dc800b1c220086148828b1efe00fc7b6401180223db40068fa30016384401b84ff1f5a0084468892320d1008601080111eda002c708803709fe3eb42818fb3097200347d186e5000616d43688f391daa29940a68147007100860088f6d0016384401b84ff1f5a140c7d984b9001a3e8c37280030042246c87985b50da23ce476a808b1eea089c13b8a3b00733dfc6058e78804300447b686bf006e12e4006914f1f45004601b800b1c22000c0088fc5071242bc05d8188802300dc25c800d1f461b940058e110a063ecc0088f390b6a2344491899a80231b740058e11006e12e40068fa30dca000c02c8d6b02da01dc0f190d7019200447ba8271017a09141238387025a0a9c1bd841d076e261c67f8ed505ca32c2008c00b1c2200dc001816d03c6431c7e286bb00ee12e4006886d1f4500360058e1109da00da005c00d1f7200847b6800b0a923e8a005c003001a3ee40108f6d1ebe3e2402c80391e7246847d981dd044a132c0218ed51476004473c80c9006a002c411882f1fbe3ffc27e85291f5a04f4070404380423db40068fb91ad6000c02c80391e7232f47ba86f323423ecc2658f5f1f1207740218f7f1a221e2473c8fad006a0392021cd41026a487443a4039800600347dc91a11f6600847b68f5f1f120774044819103fe00e47d185e90b8e02cc7ba8273165d00e60068fb9031a0086001800d1f721b3c02c802101ce3e8a010c003001a3ee48d08fb30996019c250803900423ce42e381d31fd1008602d8f75044e000c0068fb923423ecc26580430a5200e4044805902da3af40418f890062334401080c9104620947e2882f11ca3da427e8fad00ea280c2c74075844e439c51d8f7f1cf2379c7b1405b800600347dc86cf00b2016c7d684fd0939016e01c8003001a3ee48d0805b1f65010e01c8003001a3ee48d08fb30d9e01642b8849b1f4613f47d680431eea016e05686f31e72039476a807d0649010e001800d1f7246847d980590ae23e8c1058fc500423e24367849b09723af479c85c703a6) (ReplayFast.packedGroup 6 0xe409a80378efe3dfa008c007057900360038f7500ca000c7ca803b0d9600340838f0b0022208c41090ab219643cc14482391e9a0d8c1b380371f5a01642b4805fa2423e8a02cc0031f2a2b140ce90f320fe001c7ba86cb044611dc6b48ed500721de47de82b70e72159c7d186f31562447448982ef0b5e22ac3ce40399eea3f044f98f44806f000c7ca8ac50a52001c7ba803f1efe019401d865b137e39e47de80510eee0b547e08f3f1da900460038f7500063e54006803b19aa395c7d98f3922c63e8c0038f751d1634da006c0071eea01940018f950076130426b84d31f463ecc7d691630ad23ce43ee83971f8a3d34430907f049a159c4f9400780063e54003827f04e609e413e8e111eda3dfc7c4803b001a130426b84d31f463ecc7d691630ad23ce476a81d1247634f4411400d801a3c2c0018f95000e09cc7b686cb04fe384401d827d1f1209e47bf822700223e8c0338a511cf200e441190cb146200dc7de805f0eee32dc7e0403980063e5401d8a0d1cae037a01bc0031f2a001c1398f6d0d9609e47bf827f1c2200447d1806714a239e401d8a3105123ef4159854f0eee33cc7e081931da900460018f95000e09fc708803b04fa3e2413c8f7f04e63db40088823104a42ac865888914623ef43bb8fc91f82116403b800704f23dfc1398f6d00063e5492b8e79001a3c2c13f8e111f5a017c02c82eb064500460068f0b00063e54003827f1c2200ec13e8f8904f23dfc1398f6d044e283472b8ed51e7215a451d80111f5900360018f95000e09fc708803b04fa3e2413c8f7f04e63db40eb830910d220a491d8ed500123e8c2b48fad00be134c1dc400989824072003c00d008600e47b68037001a001c70880031f2a002478581351daa15a47d184c100ce041c1e2806d1f1100e601b80071c2235ac01c8f7f027604d473c8ed500a601fc7404039806e001c70890e71a223b540978e78806f00343c48037000e38440018f9500123c2c0228f7f00723b5403a88c7105648ea03acf7f001a01d43c18fbc80eb001c70880391daa018401b80091e16000c7ca8d6b0d8643747d987dd1f8a124c52e8cd90a7213047b68e791f46014c0438e808073003401b80071c22000c7ca80091e16011437d8d0f0ad20e547d184c100ce024c41188272156227c01b80071c2201d47c489151f91003601b80071c22000c7ca80091e1601146b58fad09a6017c01c8f8907723db403e8f7f010201fc34d90171d023f040068053196e05947d18a7109ea0802040cfad000e017c01c8e1100fa00240018f9509a600dc0b18aaf14e21864100407d80123c2c0018f95000e38447d684d300be00e47c483b91eda00dc02290e71a223b5473c8061019614d40498823105e038202fcfad1c22050450190e71efd00e60038e111d7a3ce403180031f2a134c01b80091e1601140498823215629740364037800e38440048f0b03ae072c7c48ebd1e71001e0018f9500123c2c0228d6b1d763db401b8e79000e3b5406580391f5a14d4099805f1efe4a547e0807d01c60b0415f407d8a6a1b2c419892b0e820afa02fced51cf23eb409980031f2a14d406586cb05720fba01cc0031f2a01143c18fbd0a720b043c48f7f268600e44198fa31256159c8e28fc080730b040018f950a7201143059343097a20cc7d988690fba08ec7e24007806e39e40018f951ad63aec7b686cb00f24c7437d8d8300123c2c873869b1efe3f040038fad0ad21e0c7d18fbd0a720ac48e284bd12563ecc46287dd09263f12003c2b900063e54022813f000e3e8c92584f923da04740e481b31e7205a401c8fb30fba3f1402dc5bd02fd00e6267927a806f000c7ca8d6b1d763db43658079263a1bec6c1844f072a00247858049007200dc873869b060e051c1f489f915d202f47d184b90a1a069c7d98f3900e2016a01cc50b223d00de76a804900f21bec6c180091f5a00e401b8fa3249613e406183e723b500de79c806900063e546b58ebb1eda1b2c37d8d83072a01e40048f0b094212ec02d8fb30a1a145401b80c280b7171c8b940379ad63aec7b680091e1607ec01b8d2e807301240018f951ad63aec7b686fb1b0601e40048f0b1d7a3e249288fa30976016c0f5803880b701240018f950186143401cce911f6500de0018f9509760f12005d2951f81002600485c50016384433e804b24963ecc2e381e301f1002e01c8fad00063e546b580890076134c0058f3900c600dc7b68f5f131242bc7c4807f1f8a074450186c70126208c855848f0a6614d47de86811cf100de0058f3900723eb4004805b006e3e2202dc0031f2a1b2c03184d3007635a40e88e57140e29244118821104a16bc73c90ab219643cc47289bf091e3ef4298852b0eee3f247e08059026e0b2c2c8866b0cde23c42e7405980063e5401d86cb21da0acc269848f0a52014476a80d101ed002e01c8fad0df6089c0018f951ad605b475e80831a4e3e244c482e51eda002c7d191631f66077402c8ed521ce28ec7bf8cb51cf101660018f9509a600ec03081371492025c73c882100a220d48f78030801735ac04189891eda3af47c486fb1a4e05b40018f9500723eb4269803b0112089c2508067149231b473c8ed51406014400580950a22208c0f382948073002437d80031f2a016c708803b007212e428384f11f663e8c2e380671d7a)) (q (ReplayFast.packedGroup 6 0x1af486590c904723c2c1b081f10311016e0038fb900063e547f689b903f9015e7d980031f2a015c0048f7504e23db413d8f891d223c2c0038fb9006e3dfc3838d671332016c421936280b7000c7ca82711eda011c11385e70b62016448e90cb14621ef47de4059800e1c547dc4057806e3dfc7d9804300123dd44cc85c51ace01e411380031f2a001c7dc86bd23ba334c1ca80c3018206cc009811d1e72179c76a80690b6645cc0188f0b218a0352021c0071f72000c7ca80490096013473c8f0b1eda16e44ee403780123dd44cc85c50e0e359c03c822700063e540038fb90d7a09dc19e82e323ba334c76a839501aa00847d980371e1622ec4638819008601347b690c91f1248f479c806922e5010e03c82270aea00c40d9835b02ed00de02585bb006205c42f34021867a09dc66980d505fe0b948ee83950e0e0b8c76a89990b8a01e411380071f72258c2ee8f0b1e7205a403480211f1240340e6835b034a00c4424804d219643247b64021867a39e406580031f2a010423b8d6b19d246447b6812d04424922004c0091eda00dc7de84871efe00847d1804324be3b52021c0371f7a001c7dc80031f2a1af40048f6d090e3dfc0108fa323a63f04021856b1f59010e0038fb900063e5435e8234804300247b680371f7a121c7bf804d000e3ee437380031f2a015c76a80430042265c73c8d351f59015e0018f95000e3ee435e88e700d63eb48438392808701ec0048f6d006e3ef42438f7f009a001c7dc86e700063e5435e85731f82421c90382e9000201bc48e891b1e1e3ce4855907f0a5228ac1278e79072a34d47218fad1f66053c49e819f017d00de0048f6d009a08940038fb90dce000c7ca86bd0e22247448d90ab20fe172473c800d1f46008414182871efe3e2490487311daa3ce40a38a3b15023c2c45d8fb28043001c7dc80031f2a441c14c8153028e3eb47bf88e71da900360018f95000e259c7dc4009800e3ee4006891d001100360038fb900063e5402390cb10d60acc8558d43007e3dfc006803f1efe001c7dc86e700063e5435e877b0f0e3f047d68f1b013e39e44a88ed4801b14a40038fb900063e547de84730a723eb473c815901e90026001891f1f29001e0018f95000e3dd40048e11004200dc0218f6d007e3dfc0068f0b00ae07bc02c91f3018a403c03d81531f5a3e8c73c9121231e2d1a02cc0071eea010c7b6803f1efe0024708800d1e16015c0f780370042000c7ca850b09f23eb47d19121119622fc8558fbd158a2d1c2948e7902a6071a02bc00d1e16010c7b68037001238440038f7500063e547c480591f66015c27c8fa3129e02ac79c4057800e3dd47c4800d1e1600dc01080091c2216ec02b4059800e3dd47c480091c220034785804b006e0084286916f00af30c479c400d800e3dd40218f6d006e00840048e1100063e5402b8f8906123a444308fb321e61434006805e80af00dc0218f6d00063e543f18fb30922230c4a185b90fbe3f141b786908087002470884851aa628ba01bc021001238440018f95097200dc7d984cf097a3eb47d180431eda168488340438042000c7ca80371f66133c7d680071eea00fc02140218012384400380211ee900de25c80091c2200dc7b6804d00ae3e8c03d86f92312030a02bc7e3006e3db425c80031f2a128425d8fad000e0024708804d132e1df44f98f751f123b9479c83970782121460e830f1b26121c3fd40378fc63e2425c80091c22001c7ba80031f2a08b401f8f7f001a3e8c25d8fad0fba40447e283911e160dac8f1400d80063e5402380091c2201ec8b191f50fba3ce47858fc5039a05a402d400980063e540048f891a9600247c480031f2a001c7ba800d006e3c2c0ec806504be01b201bc05700123e240038f751ebe3db401f803680af3f0402b8fbd0e56000c7ca86c3000e3dd4376800d00123e24032803b044611dc6b480591ebe3db40338fc50b6e2a8c12f8aed117a231c0e9907f1226206412891cb0f3208e41788f7d11262bba033c009029101660038f75001a000c7ca80571f7a1b0c785806512c9015e7e0800d00123e240038f7500ca000c7ca80571eda3d7c785896524161b1c4108fc520fe0e0c37b82431efd015e0038f75007e1e147bf400d887a00260038f7500ca000c7ca803b001a002443a882911a2335404b8fb303a23ce48b1805e801b000c7ca803b000e3dd426084d709a63e8c7d98fad22c615a43c4800d1e7100260038f7500ca000c7ca803b001222f4463882b19aa025c7d981d11e72458c0f4401180063e54247893d0a6614d47858fbd1fc639e2006cf7f19ae3b52004c0091f4600347b680071eea01940018f95007602240088ed50072159c7d68a03012a015c79c869519ae068c2478f7f1e1614cc142933f1f79015e0038f7500ca000c7ca803b002202240048fa30072159c5018095104220d47d68ed5001a3db48b180851f662a8c7e280571e1625943618d0280af08940038f7500ae05b48578031050a03247bf82e70f8100460048fa3001a3db40038f7500063e542b485731f5a3f0437686f71dc63dfc79c82851a22458c73c8fb30a6a17242468fbd267e3c2a004c00d1eda08940038f7500ca000c7ca803b12022ac48d28f3905ca0e5400888d31056002404b80951e160724096805702da01640908dc280b3001c7ba80651daa) (q (ReplayFast.packedGroup 6 0x146470880291f123e547dc90051e72177401d8fad1fba3b5404b8ea90392075c73c8023164900a600380090006000400885131f5a002c7bf8f951c2200ec7dc8037007a00a448e8923215620a46a18ff5032a02542948fbd1cf201445014029800e000c0058f7f006e3e549398fb88023000470880031f2a001c7dc86bd0022208441490f31246408403340118002384400480071f72000c7ca801109de15a425684b11f663b540308ccb1caa3c2c0e481d323463ce2008c0031f2a0004708800700e23ee2005c0031f2a0004708803b000e3ee402c891b124643cc4148a0d1daa002c2b585691f823e8c3708cb88017000470880031f2a00ec02c89231052283476a891d2156002c7ba82270012001c7dc86bd1f5a144c0a081950ae6025404c8e791f82018c3418f391f1228ec036400d80c22a7a005c0031f2a0004708803b000e3ee435e80651e86421c7d68fc1001a0712000c009000e3ee40018f9500223dd40008fad0a123ecc8cc800900023eb42798fa30022323c7ba400180023ef40058f7f00223dd401f8f6d009a001c7dc86e700063e5469a88e71cf23b540a382d7229100060038fb900223dd4373800b1efe00240018f950d7a1c44701891d12363b5485589531f4613cc7d684730002421c47f401180163dfc00480071f72000c7ca8d6b00f2004436f86e51f4613cc27b8fad1f66010c0148fbd0a660e847b682711cfe1b6c7e2857d188900a60038fb9001200443728fa309e63eb427b8fb30dc23f040018f950e2a247485581951cf200a47b6804721f63f143d88414805309c49524011805200240018f95000e3ee435e87111e1e246c29490f300663eb42998d351f7a39e400884f71f461b4476a895122da0b5c7b6401180063e540038fb900521af438880331f5a34d473c8f0f123a42ac86585291f66414449e8fc51e1600447b6828904720acc1b083d08067000c7ca80071f721af448e90ab123643cc004850909e63ecc7d19051127a16d47e28f0b1e72078c421816d218e3db2014c009000e3ee40018f950082011c73c8f6d04e24a947de80290a663eb428484f302aa3ecc66e8fa28053000c7ca80071f721af40208e79008e3db413892a51f7a1c4448d90f3123a42ac0228f0b215e3f14004848b0b6e49147d9872b09ee14247e08fa31f5a1a6c147400b80063e540038fb90d7a00a47de80391f5a14cc00587110d5634d448e891b006601140238e79215641fc7858f6d02a60b3c24586ef050639747e28a65070216dc79c8f891f661cc40f88b611ee9002e0038fb90dce1b840058f74807300240038fb9000600e47ca402980521dec7e0402980063e542438f6d008e00240038fb90d7a1b8478787110a52247448d90ab219643cc49782890566017c7d68d351cf201240a989511d0603cc76a80290596027c7d18f7509ee1c1c13b8d8316c23ecc133844f20a224f41728fc51e161d9c36981ef10861ca435a87a3077d017e00480071f72000c7ca850909e63ecc7d18ce3014900e6284815909e63ecc6608fa28013001c7dc871500de3e8c03580031f2a0024708803b000e3ee435e891d124642ac4148d430a5201d473c80391f5a11cc7ee8fbd1daa15cc7e086e100a23dfc7a186831ee901460018f95000e3ee435e803d1e420b5472a8f6d00a2288c7854039801238440378fa3000e3ee40018f95007624748558d430a5201d473c805f1efe055c035803d0ad2246c83f8d6b0f0200e4043870704d20b4c07a405f924620a40378fa30006017c7ca4075800e3ee40018f950012384448e90ab124620a40378fa3032a3fac02d8fac80df000c7ca80091c22001c8928fb880d7002470880071f72000c7ca806f00d601c68928fa280df001c7678fb880d701ac7d68f8900063e540048e110076001c7dc86bd1fba401476a8f390ae63f043708713075a247473c90ab00de3ecc86e8cd51e163dd41138a3a80df002470880071f72000c7ca85dd232e26643578f7514762904036c1d71e1501ae7c480031f2a002470880071f7201ac48d8923205e41fc7d18829200a3ce42b385691daa018472a803903ba33bc4cc406b80063e540038fb90d7a453c033c71300ae3e8a02fc0091c2200ec506805b8ad23b5202bc0071f721b841c9403d80ca018c7ba92111e7100de003803d1f71002602d80091eea01e402f91f51e16015c7bf80371f46001c7dc80031f2a32ac48e90ab14ba3f143f08f89186e3f2202fc0071f7200dc7d186e500123dd40018f9504e209ec7b68f8900be32ac6198cae80bf3ce403880071f72000c0848f9480b7001c7dc80371f461b940048f7500063e547d9805b04e209ec7b68f891d2232ac785891d1236210c8798cc680b73ecc0038fb9006e3e8c37280031f2a345c2dd91b71e15015e01b8fa300123dd413b833d1cf2015c7d980071f72000c7ca8cdd0e3e024202bc0071f7200247ba80371f46015c7b682770dca01e48fa8f0b01fe00247ba929504ee00dc0fa922f201e15e202bcdeb009a000c7ca833d1292056473c8ed50c0a3eb201bc0091eea266402b85dd00be477466980371eda01346f581bb023a03640098240806f015c0048f7500f2017c8fa8f0b19a647744cc85dd006e3dfc02d8e79009214547c48edb1e95017e02b80091eea001c7dc827104f63db47c4936300063e5402380071f72) (ReplayFast.packedGroup 6 0x2c42df87a90fee02343fa40b1a2ae47dc4f4408d8132455c4f4808d13c6193c05689d70b0e04b4321847708fa11ec39b87570a7626c407a88d901b622a466d8ce50c1e1542056c09b237e272a04dd157101227a204cd15713d2035404c809b139502668ab89e90c9e02f44d2808d13c611f423d82d90cce02c41e380ad131e02cc1e689bd0132270a056c661035e3eac698839b1385026e8ab89e90c9e11f423d809b089a03044d2409b811a278c23c809b040a373c6f089a50bb217742a1409ba2ae27a4327847d08f6199a046c08d0136272c0568699134902b604d89cb01b2023410280ad034232cc4e1409b81b2455c4f4864d013602f640480c8813703648ab89e9013622dc46f88c08137269406c915713d20234404843b013603443df89c3035a0f9c22889a1137a108405e896d08c20c744d58e31136d02f64d289c3035a04b405e40d9a2ae27a406ac64113bd0346329847d08f21f0c6e58916819718643564031822a043c018408d811a263a064c47d08f6030610286668137193423e84790b9e026c40d840325b902c623e847b0cea02c44828401115102ce21083cf016311f423d89af0806199a04bc8dd0a7902364ef915713d2023405986410ca6171434f847708fa1a5c349869d08f211ec058809b012e23a42e085bf02f607340e586670ffa1eac4a0893f1252247439e80c1019212e438680cb09d213b42758e4a8197032c71e85011c7d032e281850520b503268ab84790c36032482e8e3d009e4aaa064d2871c9e39349368015255503068ab847708f2030430d904b207638cc03d926c818311dc34b869308f212e438680c1207638cc27c9046818311dc23c80c120621f8c81e40c189ee13d471a40b38b8a02ca05ec9a512da270c331811b109502ce8ab847708f2357c6ac80b31aa9023605e85870c82194c046847708fa11e40608905120e244447680b111d622e42e88403080217040e680bf014d030632088c1014d02f606080bd13950306320865308ee11f423c847b101210ec3398667120a241c20088ed11d626bc2e881cd0b8102fe404845e817b190432986730c8211dc23e8479120a241c47688eb0b9e17042df87c302f205ec3d489c307ae26f2059c4e90c3502c623e847b0ca622a204dc47d08f2026a056c653012d02ae10280a792da272c40689a4812f11f423c8096814b1e44050c7b1007d027e02a9178813b172c4ac409b80fa422204cc3551afd025e03e88ef0ba100e6292850f0a2e013c01c408d8cae111c44285f501190256102847d08f6189c42f820e812712b48d78d8e811b216440d808c812312b442e408d88fa11e40cc85d08117095c1f2844f21360bec18a408788760a7c2118c12810b113c12b830d0716105c1e38d468103255c232881c80ff0a94195803f0bb61eb203ec47b08fa229a03cc44f25c101de18e8f8680eb190c49c40718eae1e42037c3ed031101b60b98c8280d7046418740678c2e3892032ceff00372ee4581817b17b5004600d80108017006c005406380361bfa030c01b031d017e00d82a880b7006c3da4059803606d202bc01b0e91014600d81aa809b006c2914047803627aa022c01b0241010e00d874a8083006c4b4403f80361dba01ec01b13a500ee00d87cc8073006c0db403780361ef2019c01b0d6900c600d8030805b1c8424e40298c923ba2011c4211409006e00d80231352062c4e489e71012006c0164023811a261200dc02300360d1c1a49157144e202450a402380360d241a08347066e0c5c5078a0b142a10dc2118029004622bc22e83c721720d6450840238052198c00d8347066e283c1a08a0b053e0d2450a84230046168418b84650066284c1ce89170ec228942bc90430af612b485d8a1f0b3e28644c98a270c060f343218c7a806700a485c801a8053006c1a389ed0692285419b8a0f086e0d04505831702a2372445784652591008e011801b023603ec1a48341068e0cdc18b8a0b13da0d5c6ea8dc88047006c1a48347142900860c88d9a8037006c4b5401988a63d92008c42b0cd900363c9872f0f29002e092811f006206d448c40098e460cc4003c29b009a0a5a001c3b7076a1072000c0071f72000c7ca800109a23eb425f8fa300ae1af449280071f72000c7ca800109b238442688fad097e3e8c0048f6d12de3dfc026856700f613547d984b90016177479c82291eea1c1c6f582710ad22cb466980c30026036472e400b800e3ee40018f95000213447d684bf1f4612e44cc8f750ad218e2004c00b1f1200040018f95000e3ee426a8fb309b2384400481eb03e23ce478590c906d2219c422817c8013002c7c480010972000c7ca80071f7213447d684bf1f46015c26c8e1100f613547d983db1cf200247bf802102b23dd48ef80bf1e160064864886120fe3b8c79c85dd0ad245d2004c0071f72000c7ca800109a23eb425f8fa30ace3f0435e80088017001c7dc80031f2a000426c8e1109a23eb425f8fa30ace3f0403d84d51f6612e435e81f508ea0f6c7bf8e7924ce3db4004cef705722194444931f00b500060038fb91d9e00a47c480070006000400480110a263eb40058f7f1f2a384401d8fb90d7a3f748028ed51e72008c0328f75044e1c1c1808d27001a09b47e08f6d0dc233ac29a87111cf2247451d90cb21923c2a011c0070012000c00080110a26))))) (q (q (q (ReplayFast.packedGroup 6 0x6d62cd8d4c82df05bc404820902de06d421d864f25ee000c0f88ac3156a2b1c53a83cd084619fa0dac11b100210ec3278afb175a2e9c32183cd036a2e4c33b84231c4108260b7880925ee0824001816f03e2193c5788677122222e40ff8a868417190c3208b62841305bc08d8801036a16840f9842d0412108c2108b94841325ec502876105d20bac2bc90b11dd505be5d4816f25ee07c4547416f836a046c40085a103e6449c0c48b0117322f0c5db8bd3053e193c2228425069e05ec2ff8d2502de19ca101c5a104031d5c1a0879083ff10dc18c8dc883fb2e9c0b68ba483f71d3c05941f78b5628d20fac42314ad07ce37887b31d1a1d3c0238f3c83e3000c88d81f1000607cc3278b0103ea190c06d80f51cd239c42cc87870de246b40c486731cb6242c00d884101fd07d60f88bd083e7000c5cc41f1901210ec001911b03e2190c03a81c1122222e41fe8b97079a2be20f8c64f03e207046e48641115e22dc23288df02ae1874651860316c507c63278b3718aa41d445788b708ca237c0ab861d0c06316a0f7c527055d01363d887b70099001600281ef083502ee05d872503e104d685881350bc905a6256816882e70ba48094141985a104c19f842906723d2209cc1891e19013e027849e826b42c460f41319f861c147bb82e9026203ec00b8e130282285c0c98bee82633b5c09c8131026a3ebc73d8e13053203146c4850902e507c61f9829a83df1cdc8dc41e98c52462a0f3cc21029a2fca0f2c4f509ee45420f1c4ad244d07760bd8afa83b71fbc0ecc50f0a2e013c897413d9c2639ec09e8fae83ab30f47da41d38ca221544dd41d1967e17f459e41cb9646053458640039c2e18bc6a981b50005071e30189f081f3143c027851680270d543e7844f07ba004c4d0838f1d0a03e20e2c33b1b5d06fe21a8437158506f618e8e3a837719045e941b78c9e38aa0b2c72302c9009e4c087231485006615280188007197c03f8e1708621d7470c862b0f62011c02f87cb0e3212cc72887091b2617b4309808321ca009c00181be814f183c05341b5915a197c3ab8e170eba386431587b100be011c3e5871909661c243c685ed01060cec0de8262835706240ca8f0c8347161c0a640a78b2a197c2568721014e0232011c3170045067e4ab8465033b375c3a292ca832b0bb454a41938ca243aa0c7d2550bd9063621d89051222240c45c80be831710ec37a41879c8e311c711903882ff10ec2228c6482fb162464941798b621e9a0bbc7bf05b105ce31885e4802706cc00941718b0e43c203bc42100ed05b621086d682d3197c2f290570bc5059619d878c82b70f344d74159879e17fc4d741578c1e05420aac3eb0f5e1ee43788e0f05a245820a9c5831e5d05462cc8092829f386402a833f0eae10ac6a9846f08261a2c3d6414d8ca2207c4dd414b8f7e1ffc187404b8096356a0a4c0470f1501568ab8054826f1d3401d413381ea3ad202ac05517d501fe21887571c321d743d8807e823f0ec43c540578a3e1e8402b405580aa20245ea40eb8e32337a02dc6430bfa122433988dd0a7d015654b8bd5023e052c02d864f02661d543248a970b2a17ec95b8e0700aa45243b8857901d60c5c18f9235182a3062099cba108462ec458c8b7a80b7052c08f8bd50c9e016a075c7550c921d6c3f987b1007e29a401987190f16160409b814880b710ec3aa8649152e16542fd86631a7e4adc07580552292410c3b0876d0ed2201402d8961026633e20a5c635023d05260e08ba0828f3ebc3c38f80823f2a5c0a28bd5023e1d5c6a9875d1c3204cc3d8804700be1c643c6878b062e1604502414581ea04fe0898e7a82771ec402341378c822f9a099c421177d04be1178231021104960bd81e082430f7476d411f8c862f8a075c0eb023d028e12c80a31eb502be39183f9015d047e625831d18ad043e1fb8d74821304240874115a2661fb2089cbe301b62e8203ec07d102d043e03e88d6821b01f4350410980fa205206bc42901ad041e14f831b058d03fe047814481e70c7c0e040ed8b0e19ca075c31f1559039e0cb89f081cb309418d8c1881c735f47d040d38cba113421580d3146e4b42070c7570cc6081c84a86491b5a147c2ca91110f421b64076804700be1274257921681bf00fc18840d9888e08144ab8465073e228206bc33f1e2503562188635092e3b2c36c87f481a31fa43f687910f62032638c803681830d7465340bd8c261ecc37887b907e200dc3e587e881671f2c3e380328163035c39b8a6680b30aac02c40ad8cc6046c2cb91c680a3081c28f875b0b2a36b432487551aae18f42ac84090b6216cc02a804700a1026e06b8dac812b10348d4408d895a147c2c98d8c80fb455c4f480d5011a01f433480ad0bde11f423d89df0bfa17c44e889e3095a026c52389cb138625dc4d28205087e229c04a8857032216646eb80fb1af101f6046807d13a217f44ef407d811a01f405889e280fb1664056808d0bde11e42568a471386193c220809312b6373c03e40b18be2277a056c98f011a17fc4ef40aba5e2339a049c803100a1efc3b08092814f16142878495008d02661f08d74811b02648ab89e908fa11ec05689d70c86026c4e5808d12da02ac053864f0c4e217c3f88349131e3f946bd89c2811b455c4f48099015a275c2c3864308ee11f4215864f13be) (ReplayFast.packedGroup 6 0xd409e80f503123b4c02680b2831f00d409e8017042a0d244068fe515f607443278643031e19cc2c18bf918ce006c3a18c60831f24144ab8ba71af62db200bc42d002d018625684430422083c07d81910af2078c030818e83db16840238790839b183c0fd4017806a005c7698b8a838f17fc5dd8e1b178d06562d0807080df160c0e34017806a005c7698af6802f00d409e842b0c9e01bc0018017089a07345278b7f032a160c2c38a90832b2a1406d831b171203e630186b301fd005e00180f5031200d493c801703da03e460880db16de2de40bd8e5a81f32a0c0ca8a7f15161d0c54640e78b06161c55d40b38256396a037c03500de04f4222864f069216844068fe501f202cc07385830cde2dd400d8bb90e862f12073c22316de2ee45da860301cd088e5b48b85025630f43a141ed972e2dac5cf8b9503da386a059c5a106921c8c1fa87950f2600343a780b3008e1ec43f340719c321d7409d8070827b1ee43d986f107da4a1401b87850f961f9a00bc4ad0c1e1c842cc8d6303b60fd46c480171bb1033e22290a480df01bc5d6842d006a033c001806f01ea2a4c5ce831b027a086e215844d149e2e2a0e6c599039904f65bb8f81029a04041a285811dae005c09e41fb8f9e07ea067c06f175a10b42d08035101a01bc0678b1b043603e43018c06819f00d42d0834900de04c411180f916be40cc06742238c0617fc07c8ca2843711142d083491d921d843c9872306be07c2098c4450c9e43a4764867501f61d8448289a30af204c485841fb87c21ab20f6cb9b0c062be20f3ce7b03ab036c5b54021895a00820e5c59b1bb105e620c878e826311241f08f1308163512067c6510cee241404085a1204901be01a8215019e17bc03785810b0e29fc1a48131187905ce21587b90de2354c84f83ed027310446b941318e460fd43ca800d03f61fb2037c035019e17bc10a81d1088a190c09889470ec210ac037844d149e0752098c643042a00d406781d1088a251c21583491e2605ca067c035042a190c06785810b06161c5488349101a10ac93b880b1d921efc3b087930f221c6401b87b30f62062400d81791e4a10440f640cf842a00d409c842b0436190c2228ec90ec201bc2268a4f1cce1efc00190ad019e2bdc215844d149e3fcc0c480f5026204ac8848e60826306240628a91032a3c8c7308f1f1bfe1e1c79382c1154d033e21587b9036e0fb4067406f888a00d410a842b0c863ebc0378131068a1e1c37881cb035504c601a9279018e4a147c083f5026206aa037cfaf00de0d143c380c50de2384c0d5808f03cd01be063928500de0fd40958f0c843700d409c800301ea013473d4139843604e2110c7690eda1d7470c87b10065086e21583491e26190c2228ec902e71d842d08173204a045c17490bf202504e621583491e26203430e890512ae16840db81891e462bec09c817b174905ce3b085a10f26045c812871b263a05ca0e8c1d10c0617fc63842158b3203e2010c46512ae197c8de8e7d12b218dc01041f1a0560bac1748ef3202e405209ccbfb1af631a2026ca8901b62e4a01ac04d101210b402681f1087600d42c081b701f22c1409c801b0c06230448888b905ba2eea01cc599007102fe21d80be83e314a40f840bb868a02ea051c331014502be19d80ae841317c4526406f87ee01ba100c441040101fe6a9807e829f000c0a740c18f920302101c44f07b108060cd865483e703e458141f1809a2024026803503e210ec32185870b0616040db8b030402230448888b903560b740f98c60840317fc5ed41f39d9223043b0891111720b740ff820118a107c601a858101f3183c25687210a1e03e424f86d503b2358c3f981db0f2a24ec0f141cd8c1e12b43908d630072076c28780f91276013c36a8f2a82df111c0b7418f8cbe063a026cbd1006a161c54780350b0601345e741b78f661bc4746874f006e18b40238db6809b00d42c084ad0c1e1c840ed8d63009a076405c87e50f9e0fea0b7c4ad0cbe255c2328211041e03ec0c88d4d24aa1d846c285ec80731984256860f0e4215dc01c8dd8809b1ee43d986f10fca1f2c01b4035806a20245d48035101201320b5c3cb211901365e88b0102d60134082c5ff17a501363288643088627c40e98673032e24144ab8dd701f601345e18105151e16845db818917a605ec78241058f9e10bc1ee81f3019f033c3f3404d8f6e1ec4023804d0b422a3a01ac10502de10e4328803518ee19dc482891112ae22e457d81b71af60b743df8ba5174e1ee41ee8faf0de21e0c3f3416f806a05bc5b64105975200d62168105086e00d40b782030ca219dc482891112ae22e4107808107fa07340f88138840710dc3278677122222e40ff82dd16de354c5b54105a24e05ac3278677120a255c73e8191088a251c0c982f301f602040a687d70f7e1d840f8915b020a06aa0f8c1470de105ae0b78b72820b16848099025068e334a01ac16f006a082c08286510cee244445c81ff029a05ac52a8a7282d7295400141058c9e25ec33b8761122222e40ff8b0f0406000a01ac16f0c9e2d644ca8b170cbe190c22289470fae081433b8193029a1d843b18765120a241c48580fb020a040c53d85a1036a255c46d88d50b1615e46738b57041e25d4250851b0bde229c0b5879b16b6122429d853d09ca138c01a86b90211)) (q (ReplayFast.packedGroup 6 0x111c35889f110ae217c47580c6805710bc3dc86f107ba0d543a787471ae600ec01540c7976e048c5e940bf8c9e10ac00980bf1da621f493c81c3018e03943d787b907da044e09c86f081cb04c45b440c781ea190c54b8587022603947318e7101f216641e140bf8016004c332815b018e02fc2fc813116f22dc45b7819b040202ce42780b2826317e432182050332111c35889f110ae216442f88eb112a206c0988bb5177a1f0c3e2413184022f24091c5af02f60c4c31340c782b60d2474487b907da3b140b98fff0e461fbc30d81e51c1902fe0ad81c303122dec05f815b018e19bc30185ff194a32442d581971df1031e0ad8be7177e386c5e54071895e076202cc1490c86004c3ab8e171c321d746a987a90f6201c43278c9d028a031c3398059120d031e2c085830b0e04c4570804700be12bc89840598c862edc475805880e338643d48d530c86048c19f80d700e2053c06385810c9a17e43ef86731ac22414483876108ca23ac0dc8bb50b862f220a4c149029505962098f48829338643d8875d0eae190c0b28b730bf2190c0cc844700de27c42c08bcf0e4205220b2c5f91aa6193c06b80710b0219cc4828957112223b43588b710f86066c10083a517f901c619f807082971d5c70c87b10eba05160a78131868207b207bc64d14a5014e02983e8817f2efc0bd8be680b3170c5e9400b8016004c07b80590262190c2fc88c1122222e416c87c30f7e05145cb8423017e2e141e387230f721f9a0a2c3550c8617e416c87bf0cca10bc1ee87b91d0a0e343f487e70e4e186a098c05901ee004c098814b116e237c327814482972e8421180bf079a2f2a098c00b01ee004c098818f0c860b643df8bb104062e3a098c64f026222dc46f8145931a2f9a098c1ff174101666a9800b81ee002c03a89111172062c321858701e62e5403a89111172062c321858712f61d843ab81651705002e07b8013001601640d586430bf210ec76486650262190c2fc88c1122222e4482846505b21f0c0e8864f172a07fc5da8ba516de2e0c08c814a82631d843ab834100fe07dc3c6861b0e4607c45d24059977e002e32783cf0876190c21089af0bfe17e45f3400987ca0cc412b800900161d7c02c8ec681ef051409880f701ea2a3c70f8b98828b004c09880f700aa17e43328a8f0b0e10c46a9875703123ed47d787f51e1a186c28487e11c26075c7c540f782620514321864f0bf219d44828465122e07cc07b844d04463b645c24223844603d470f842b08d22dfa111c6430856193c2fc8675120a119448b8a8d03f711a454241f3867e10a443980f6828b004c0a240f78c86004c0a281d103e603d407b41f380260514321864f0bf219d4482846501ae07ca0a2ca97029e05120a5c32f04ae052c84d41e78f86202a098c643002604c419b83330c9e2f540f385f9023219d44828465122e2f0c3b885a111f615e485a83ab21a104c63218013026220345ea8ba90bf2399c3e190b9178504c6321864f03ce04c42fc815b0cea241423281f383a2245c5b841e797aa2dcc0e8c44714bd04c61a4864316f62ec42d08131031f17fc5f3415b86923f9202ec7ed077e0ef439187191a4d005e3d887e48027004c582815b1012056c02e80131526000c5ce8017031e42cc5bb418f8ca2275445b88df131a2f8202ec05d1012056e0c7801317a1017600b8013031e10b403f805d023220045e881d117c22f1c327843b0bfe056a02ec01700fe0cdc009818f17a207445bb8be10ca21b044c68bc7120a017448841d188462e720e3c1c717c105ae2f085dd0fc9058619885da824b1ea4212816a81670f2c09240498846108455b4013802e42cc009402f866e02ca009c0130092063c58b8809002601240c78b170c8600bc0018a6f161e022e2c380f2809301244048013031e2c02024c013031e00bc00180490b06161c10a8a7c809319443218677122222e457c8a6d13aa2c02017c01314aa16042c181f28027004c0c780490115004e009818f02c2022c001801703a2036c0f3833101ea39a418f84470b0e190c00b8bd30bfe27c40c88197005e2f0a0f3c809170d074600181b590122e620b0c08b0026063c08bc809151d022e009800301ea022c07bc1e71505022e00986430ca2022c4c686770b0e2a52045c6510026000c07a8017120a255c2328fa11cf64b2c4ac8e7d1bae1d843df819101f6022c54680db172d022e045812116fe036c0d540b38ee227dc19b811d016500d612b92810ebd004e00980f7006a01264048b72806b202432880170c8601245e985ff0ce6160c10a8bce8027005c0b08013066e192c08e85a10069004e00b80f702c206d45b98117122222e40c58b6b16de108c05f83cd085e1ee40098b70836b19443218337036a19d44c6860317b61dc41d541b5866e1944482891112ae119445c8fa1009210e416e81b5176a27043d986f1170a096c01b41b588720b747fc83c707ba4c1c2118b948093194448289571f4201245e1416180fe005a08bc6430cea2634301811d0ee206d46044035a56a05840b185250069030e2118b6a80930cdc08e87710b42058c0b081d1096a045c02480c283c7047476041d1823a06d20c7c87d002d03de19980168167168467e404d82c2058c01ac04901ed005e00b8035009a3b4c611404d806a005c0c7804d1da62c8a026c0170006) (q (ReplayFast.packedGroup 6 0x2e5a0a3c64d08c23dcc45785f108ca245c56e4119823220245368afd1aa635c43788b33028e161c58241198232114422b8665018e1d546b886491aae1fcc0c4840b25ee01542fc88091f6a3c343f087d50fba186c7c583bf077a16947cf81d701061e2c8f082771c25058e17a80fb1b71046608c80c71ae220240d54119823205245d24119901204620a4cd71018d046618e80c71ae2046448888b920ea07fc31a8c4e8233031c6b88457023205240aec2091779052602a81891e1a029c00d41198c06298a017c5a1005d03de2d58de281df16ac8af40e9834e3c42072c65702dd01be0b2846e8017002c01ec341032900c610c81810061002e0058d711746002c091803c80b3194c02c403d807a0394037800b1d1a18a43788737085e1ee45eb8be9073203a45f585a1036d03a65d98319053e0f3422086530f86066c1d288ef11ea21ec44c8e87074e08b45c8834d227501be01e80e500163a34316862900562f5c1e6806f256a2eca072c00b00562f3201ec00b1d1a1ee40a580bd07e236fc01e80dd8b42057203dc1a10f8603da01ec00b0056052c3ed80dd08821ee41f88dbf017a3a3401e8c051942327c64c865703421f0c2d785f30ba623d442f85a1042603ec03d40dd807a3232037c06f115e255c6d48bcc81671cec06e4089866e1dc4235400b801602cc3aa85a90222306a005c0e5001600b63aa86490fe61ec43ad85a91b5a4adc02380e9005a1e2a005c00b0fe2022463f40e581ca02cc44e8d5681cb002c3f880b30eaa16a405280e5022203bc61c4111868e36ba077cb7d04362eca059c00b0fe22f5c0058089839200f2035c11125f1002e5d18bc100162034035814b011210ac5d9832d1721022680580cf044501ae00580e5068630d2005cba317822f5c072814916162f341a78435047a06241e78425025a2fa40b18bb3014a04642298be50c8a07cc1fd872301662fac10f8191001601ac44688db040603bc1b886251a5633c43d482bb057205ac2a0899d1a4101ae19b8851112607840ef83a7074617bc30080890f7e092c5ef87e500d607dc2d585170f6e1ec4031400b869e10d41e7845b00161b3445987a90f7e214c74987e4816708040cd85f5016507ce1e781f282c7109414f831900de22c468c8347172105265eb80e51802052419b814b03ea0d3c1e7900b047a058c101822390ae36a2101c425111a0ad440941f581ca2f320a4d00b02920f3c0f983fb068e058c18c8bb283e7062411e8efe83e335ec44780ee814b0cdc32487550b521d6c05287f2806b111c4ab84651bae39f407d8191096a359401a4163831208f477e411387da10ac3d787b9022502e605c816281633a1c05882c282932d545a18087169d028e441914c80170f3c848800a806b113c01a403d83e200f40a48bc0807b07d40f8803d07922f3201ec14b06c22e4419b80a3016a4acc39183f91eb625fc12d81f30fde498c36d8037007907ce30c918903e507d60f8814b1722042619b80b50e461d4206ec0dd021107c65d9814b040607c45d1831917820fc43dc8dbf17be2b8c5c88347016a1c8c7ad90b11b4507c65d1820302960a7c18c8421043607d45e68b7d069e0f240f882f710f2222c1118373058a1ea439b889d0fe9088e11692b3172107d614f8319084210dc5e68b7d079207c40fa81d9115e2fac43f8d5d0431086e10280871799080e101802b1781080e1b080e581ca2e420f9ca6b17bd07c61258b9103db0d1c05a8f5a838f0cbc0e341e5862e3fe20b1c59b02c5076621d9008838f0f8c76341b98c22072a0cccaf5031f068457f415d94b6046c2368f3d24da489a03dcf3d244e49b48c3807b02b9061638c878c828b191c0a2414ba2ae2c2a0a4d2eb1d19021e18c83c9069e021a0a2c65901a504e61e48afe81ef17cc6d540c7885a031c40480c70012004c5f185f901ee10ec16c89110f8622e45e382dd177604c66a9802a81f32eb40ff8b9c818f031c0048bd10012086a063c00901f2031c0918c02818f03e406385f9001206646a9802b0246326c64585af087e1f0c31041238de21ee42178d5307da1ebc769813881f300245bb864f00122f4493e81c6818f004c0048be280170f3c210845a8013002c4048008817f0cdc08c85a10ee236841d590c280df108c21b89ce80b3066c3e183a480130164321806f017e193c06385f900123a3401580f9151e2f4c5e185870f86066c33990a7074903e62fc864317a62f0c3e1819b074a206c4ae8909037219cc3b085810309002606385f900b201bc05f864f0016190c07c80f5024619cc4828907112221ec5478b99176e036c1008ccf170e2f0c1f280091cd6446c5d483ff025711147be41238b0e045a07cc0c700b201bc05f8bb701f22f0c3e1819b0402225c47987c517a503e65c380e58b420036391834707ca1e4c3ca800d0e9e00ec3f387b1082a3a9a063c01300b201bc5ea80bf889a10ac5278427101a03d405f80c701ca193c2fc86430ce624144488b8504022e0a063cfe5062e031c072c5871509031e321864f16fe062454280db01f22e2409585991cbd02fe226842b149e004c5c7406f80b2004c32780bf17aa031c0e18b730bf2190c0cc84470d6201bc79888590cf6225440d895f178608040dc87c31496175400086eb0faa1f6479b8f3320ca266a063cb73005617e432182050332) (ReplayFast.packedGroup 6 0x10840288b6b0c9e10ec06189af06320f245b48b6d02122dc2089c5ef00a2026c046c4390ca200ac5de8b950c8227fc211818d004a26bc482808d22a9026e0158b6e81270c5c08989b5170902360aa8317078e3fe45da408b8c921f543ad81370fe501460288119173e2a54049866112ee2f4c045843b063e007445788b508ca21044cf87610b2a471c04680fb17b6162404d81428127014408c8a95173e00ac5de8be701262f4c8598baf063636cc5e4891712b6033c5c683451a9d024e0288be702322a545cf802b177a022c21d831f02d600745e488af035a0f9c232887f1076267c3df87610782092c6918baf053e058a028cdb300a242cc0188119012625dc5d48a8f17322f0c0bf829f084a05dc2fe8227179e14a42c380db0b3204ca0bbc34f0c9e190433a89051142184c6f0409380a242cc08c86990c822f0c02a817f0be2079a028c6631f56193c85980310876108422b811902a2446c23088af08ca06bc02a86630c8205dc7c385ef0b02024c028914a82a3115c21d81af00aa1904546864f02da05dc45785ef0bfa11940a88a90835f190432685f102ef108422b8f73135e446c1e48a8c82e7245c5e1416b922e118c0b64119a16600c408c90b9179205ac85d8be682d7245c4b088b902da05aa08cc80d216600c432090bb217204645ea8bb117422f2c6b6808682d720345e9411b86320f240ec41198c9a17c408d883914b610cc0c8816b120a19c408c858118522e120b5c46511da267c4fa8761094225e2089c31916fd00ae0b5802a80f7244445c81ff16e500ae015836102420fc40bb81af00621ee40b985f70be236fc604402b82d6044c1b0817700f6110c09083f1035e032401587bf042617c46d582d903422f0a0b9c36102ee01ec09083f101921efc733411382420fc40b985ef022607ca0b9c6f10f721fbc391878502e507ce6b8842d0de21ee4217836102ee01ec221812107e206bc68e819103e60d547f283bb071a09b46b941f3888634748c181a1151905de859812103e606fc5bc81770be202f45bd4177a166048411a8b7307e205dc06441f3885e048411b83f10f7202f40158d7101921fd421687bf03e61d1c11582d8846f048411a80bd00562f546c38bc2845717bc3f78723045635ca064c42f0f721fdc31587f50fce34540644235885e0fac6ba4233920a06347fc8b96845b359c95a40c38c9e10ec061422997aa2f3c077c721016e12b4077416f93aa22bc32f865101e616042c4819f02de2f62113cbd317a217f40538bce844b0c7c5bf41d583aa31ac5fa40df8662037a111c641041216bc90a41f98f0e1fd2090cd53024235c4063836102923a240c1c809160104860fc8d71018e082c090802b0026060c58441219ae207e43278675120a119406383610292080c57a8d87088e34744ac81910f7e048457f421f9d92202c9918ee11a39060e2f8818284372c742f88b1e8433060c223861483eb031c00981f503ad084e6c38bc88407004c58441f986c242cc0a4c123029107ce35386a30fa106662f88b62830707cc58e4149830620240c18149035e055401881f9086e354c015819903e507e60aa8183029206bc0188b1d0412244445c81ff1aa62c3a0ccc6410be2066468e41f59b0e2d420f9cd8716a506be09181ae83c346fc00941df8e321dfc3c281c18a4200ca0d7c1551ae207045ea81df03c20fc43dc8d531b7e2e843218319035e2f720f0c0091611077e6b881c117c5075e0638b64838335c405e80128187030c7b941bf8c822de20d7c583038106560638b5c82ab2e9403dc195006206bc0aa807a836f17f42c4867280f72db43dc80bd00562ebc8f58bb1174e111c03d8baa82270d0c08941af9aa606540188b6d035e20245d441af817a00ac0d78bb080b7160c02d41af9b0e2e9a0d3c641175d06565d2814915f5051e8df80c68063051c01881950d322eda0a3c031032a2edc8df8146800f0a5c0039092832b06540ae819500621a641f88a8f0f7235c43788dbf17a22f4c6a98bcf15c6452c5cc80f52236122406d8e990f0e3aaa0cdc5f10bee32520cac031084e060e0a48b0081cf12cc6c840dd8f521fda018c0dd0062039c08d85a118522e0a06ec03101ba051e0638afc81bb00b40734031828e039c6b8803101ba05960638afa806300c4009414781ce354c0a3815d817a03763dc8e8d07e236fc06e4147901200ac6b887b9018e004c3788af915fe2c2439b842306320a7c48b81d912b62bdc1e3887b0e460d1c6c082c48153192402b8dc68063184c0188183006206bc05481f8811710b45f0808b173d04663e1891724ca1f12073c0e7029e354c21887570c6a1fd45de842d0eba2eec40487a90f6208242f885af008e017c483871911d61e2c2df859909122ee2073c11908ae05740738ac1005602f481a81bf158601543e18809159217c440540e782ba0464545845707e21ee481a8a87005635c405e8dbf08460154404843708ae051c18c8abd1572039c3e187d682bb04640ae8ba507e21ee45c98d711b7e31dc63780f282bb04640b2880902b906062f8867282bb115c0c08055172a07fc45b88df02b9060618e8437172a2ef421181ff0c9e19044578f8708ca16240ab8bb882cb202422b80bd00aa05940b5c63f1d19059632687b907e20c7421b802b1ae236fc8a586771f0e24142118465122e)))) (q (q (ReplayFast.packedGroup 6 0x2045cd8b7f016e1c8404680f6809b014401a806900562dbc06185ef16ee2dac007811d16da013403d80b71ac612b404d8b7a806b003c07d802b005a024432884390422255c33d88af12be024c5438b95084205b42308b97062e446c01a8224812710e421189d5150a07fc6e4930715162a2418b83c9006a2a32048c05116d600b4541800f012236f46d640918c9e10ec00e88af08ca20143b080858b2a19243aa8d570fe61e2c3ad8d9f081a1ec40ef4081805607fc06c4035a5961d84042400f806a003c5478b99010203d470f8bd08103014401a8b73001e2a3c0408ba902023b5a040c771147a01546c38bc3096a2e1a01ac00f00a2020401a80f5009210e40158091172a2e7421086430b0e068c530807512f6064c5c98317044a37943b0830f04f608ca048c423063e298421680aa8093075473d40358102003c5498a87005601445418049006a160c5488581012618640488a9704122a52040c09d0ca20204007802b01622e542108b1917261dc451e805502d62e5c25a8b7e8163165404e86510102003c21189d5163222bc23280b1033e20ec965865f0f7e1d8402a85790c82069c109875507ce06c408f40b1813a003c040852901570c7c328842308723dcc4ea88af12ae19e4232883b02de172c02a409d80a22dac040800f0c9e10ec00e88af116e119446f88050ec234e402a809b84122de2040c00f0101024e21c89051222063445c8a8d03fe37241f381e515110206543802b1516014454180931aae2a2454a840b081207fc0a888af07ce351201ac651206a19dc5938081120a063418b8a89151a00d454240938c921d546ab875b0fe6102420687b101be2a12046c97f256502068788b2705d625ea026c06916ea2dac5b6858300f644f200fc3370b4202243b8804d0af2007c29287071f9901a63218b76801f003c5e980690be217f4007822880d3003c5e9800f011a19440dd8675120e21ec482846512ae0814059802b005a2edc5cc89c717a210940498ba9053e110c68e8211032201a408185a12596399c04087650ec63df43b087bf06a60d44055812f17aa0b1416185af0a5e199a049c00f011a19440dd8675120a11944ab80b3066e111c73e92cb101606443b087bf0b4202ac5ea80fd02e502360288b7280fb255c232809d1cf9003e059809b001e10b403e8b9f011a17f42f88b9b01de2e82046c02b172a108421c86511a3a26bc8aa867503220f244828b9716fe071c0408b9280fb003c216807d01262f8405880cd17ce023432886770b02160c0488bda819b00ac2fb8bdb016e1c8407b897f25662e32058c6510cea02360468904812701f4211800f085a10e432882050392024c0ff8319053e22bc8aa895708ca17c433c821100d2021c4028803021622843b280b08127108c21c809312ae19ec457890512be4c1c6e48317001e10b432886770b020f1c21c880510061d84068409380fa003c2168651005619e40c88093115e24140b686750cee08242fe8581019a03660fe800d1701033621686510cee16040668771039602ac3e78bc4819b2e3c0f18bca812719e43288439042201f4211812d03920234104846500d2081440288030dd2024c450810b01b202c61a9884c81270a84151873e811b119421184390ca2244445c93071b9205b41e3809310061c8c6e6407d801e10b421c865100562ef403e81911a3a083c2fe8957177216ac08c407d80562ef45dd8651011a244403e88b903fe0552046c15304122ee40dc8bbe80fb00ac089400f805616a40078b9500fa22bc0b68b97001a2dfa03ecb9f0c8200ac5ca85a912ae119409b85f1033a197c5d0400f811a003c31f864100fa22bc0ff80a5175d01f64ed842308721944102895708ca19e41088069014a2ebc0ff8319053e040c45888a110f60d4c1a880b1046208bc402807d0eca1d8c086400f826602343288675001e033445781ff02da2ebc5c681091791033621c865112ae119433c8803033a172c32f8be6801f194409986770cea02342948439025a072410485fd0b1e23844978945019a22bc0ff816d001e19ec4af880510061ba44a6400f8872194433c800f0421033632881330cea17f4294812d0cee163c47088470412023421184390392255c33c821100d2033414f810b840a03644508351034903360348529025a163c470883508460724007810b019a0362099c08d084616a421c865100562414488846511724c1c6e4816d078e0c5c04980b502be04cc402408d8b5219440158bbd0232255c232808d0be2067432f8bbe8233190401589050cea17f45c18bb9016a4acc4bf90a28227108c482891111724c1c5c181c712062ed2007c0690b1e238441a8847001d03463df80d0813701445bc809b0be217f45bd80ef16e9026e0288119013502ce089802d085a17bc028802b17a22edc5cc89c716e6109410286510cea2414483887b02c62ea414f84431a3a4c8c0348103145202047be87650ec60d4c1a8812f058a02cc1614163822600b42f7842d00a22dcc3288675120a11944ab833702c6111c76487610b4201aa0b1c9c104ae05cc3098bd4822700b40b18113085a17bc2d0813682c700b4028809b085a17bc061406b99fa0134227806a826f10e432884210056455433a89af062e24141e383c9012602d40af8ec902671d84959872302f1046602881bf0187) (ReplayFast.packedGroup 6 0x5434c92d917e100260918008804f06846d58a94801346fc01b8015004e00240098b49169a111c2c38643169617c40e989f102aa068419a8fe51689009e0a08027002a10ac0878155237e2e546088bba804f005400392d91555002600a800714ee0024569401580ae009c00a803f006e060a02bc015004e015c404807f1731015e00a807f004e001c02b80f500c220245e98bd10c9e036c03e85ef0bfa2f3c2cc806e80fb036c2c3877100fa2f3c30c856280fb036c02d873702c22e1a037ce730cde39c2030c02700a1015e00a803f80521d6c3d8803f010900e61f3803b19d9009e43e80159012001c013814f0c9a018400a8e190eae385c31a87a90c7e1d743d88bd30be216bc5e880ed005f241c47585bf0912017c02380eb179d009e4048061175201844048b99004e20240308015000e2c040178036804f20240308b990c9e20240308015000e109418d829f00ae03d45e885870c86036c6088b7317a6009c5e180391ea618946708599179e122404b80b0807320f44828143016219cc07d8bcf0be200e402a4027800e009c10b805501f601ba02bc06110120054003802f8eaa3b44014840d081e00bc02b8b72805f1d6c14f831b084a202401784070ec21ff41a7901b000200ec5e140578c92015a037c5f11c39015e331804d00ad01867698b811da610ac1b08061067e01ba030d1bf006e2bdc34c8b6924fa46fc00a89bb10ae01846088b7e80c308145ce80cf178d005603e801500a200dc003869914d900560288007150601f401b800714da001c5448205000e01f4578842b0c9e110c00a8a97029e009c3098a93152a2a3454380cf10ae241c1078211032203ec04486730bfa2a442cc8060811316042c18dd915210056221800701122a5400a8a8c8113001c21581fa80fb46fc028c007022d00f6003880915ad00be4dd81010886028a016d2451239001e01680070fe20782003c02d000e1fc48df8037161100b6404802d000e0294055802d007a00bc3098a43153606cc52387cf0e424bc4116402d80fa0144016801280fb20240288613170e07b41fc8723022a01f2028c809007b001c5ea4025837619345b98bd3004a0602003c0890fe2001c7448050800f00f4044887d0b4202243f8815b237e00dc0038af6802b06843e180f0800f0d241fa872302221e4c00387011a26001c2028249002a42fa044c5a1011220245e98d7117a200dc58087b907e236fc5e784890b062b8c06485f102622f0c82087d902ba2dcc0d08f5122ba07ac0c340899012023404485ab016e1d540888b86816f00dc5804089805a0222046c02d011216ac39080b71bc63ffc9598b868113066c0dd864d0b8a2edc5e88bd3179e160c24485af0ce6241c47585c10b7e0dbc1b285a1007a02247b08b9912fe2ea46da812a81131dc4044811d218501ae0bd8bd2804b24144ab8cf51785007e2fc864d0cea244445c81d103162dca006c02d016a004c01b8b09001a0d247f280bb041a02d401b81f50c86063c10c400d801a0cdc03f811d0ee2168400f80b900d5003605a8013006e2c2405a8037160202ec05a808d017e00dc006812102aa009459a40bb817621f405a80c3006e2c4405a803701862c6c3218013163e02ec0ad8b1504361f0c73340c3901a02ee05d80b5006e2bd205fc341018502ee05a8037017e0d041a3833701762ca4006c0b50b4204840098037001a031a05fc0cb016a004c05f40cb816a00dc05d80c3016a048400980370b42031c580800d884202d40908013006e2c2457c811b15fe003457b40c7818e003459140c796822cec0b58b3881871d5c05a8121002600dc332818903ee3c3430d80d500363ed451085f716cd02ee0288031162502d601e800e816717c411140b18c8206da055c0130329029e22792de813b029c10a409b8392051a049c01303ad0246105814a811b00dc1054019840e0062040c15518c501461b08148801314a400440378392031a007c037173e00dc0288081001e46fc215810f150e19045ce81a31725014601b8051001e383c1a28bec806f00dc0078051085602348df810f16f210b45f081a3175d023601b8081152900de0468081012600dc00783f701961efc007842b021e46fc07a8e7b01b602445d6403781260204046809b0bde17c454b800f07ee032c8f5879f0f9600dc969862b02d1026e007842b0c820fdc065810f0f7e399c5444093810202340498051001e46fc07a809b0be217bc00791bf01ea014421583f7019647ac087879f027e07343e5803725a618ac314813501762da204dcc6b0c323ada049c08100a22a0a048c10119510236007805107ee02342fe8641085646fc6ba809116ea2eac8a5814c81230204548408d8102003c1fb92b9001e0fdc2158d7500a219045b48a8523062e02040c7f1001d01f605a907c806b193c01a404991b623ac31140258872108c0ff802500fa22ba01ac43b135d003e01a800f00a22dcc024806880f7190c0d14069951e03ec6eb8957120a01d45e8804d8b2a3702024c035005a2f44321805116e6194400780fb088e064c6eb93230b0619ec5e98bcf12be17c40ab8bd4806b003c07d8051005600d402680490ca210e410889570cf622bc4af8093150e2e743218170809303d40248a82809b00d400780fb0056013432884390422255c457811d01f2190c87885810b06)) (q (ReplayFast.packedGroup 6 0xc566409180062b9a046c003179902260018af2810b000c5f5407d8006303203dc00316f901e60018aa480ef000c629407580063212038c00315a901be0018c8680d7000c6444069800631fa030c0031615016e0018abe80af000c5fb40538006317a028c003166101360018c2e808b000c5d1404380062f5a01bc00317bd00d60018be48063000c5e0402b80062fa2013c003153100960018b908047000c621402180062eca00fc00318e900760018c5c8033000c11f400b8006002a00ac755005207a404f8d3a8027000c6204011800618ea004c009001f000c626400d800630e2004c00315ce2afc18c8acc800f000c61340059566000e00380031aa600aa001c007001a00543278003176e10ec001801315fa2a2c003804d172a007445b88df131a2ef2001c003001210ac196800f000a2bdc2ff8b8c801f00c4004c0270012003c0028013002201540a7800321660062008c013000e17e40b58afe8013001400880090be22f4a007c027000a003c004814f00aa4bdc0088019800e00642ff860303162de45ed8021115d00660038a6d15f22bd458389d50c8217f445780f3160616040724011820a2c02007c0050bf217c40098b06800b009c00280070c9e003c00c8009029e004422b842100aa007c40387610049007e1e781388023001400891bf03750046002800f003200240c4864f0006001c33a890512ae007c01a803717ce2f246bd8b79002204a401140378856001432780070cea241c446800f0032053c324800302f60cb43fb8b85024a2dfa01ac00700d63c3200fc003160210ac1968af68033007c003816b0876193c0018bc90c820064021401f8c92001c00f8905120e119401b88eb02e6245c57f842b17921904028401f800e08248df8bd2801f193c0028007001e00240a7801f08ae108401a80550c8240d497b8b07173e06fc1e7831f0e06201c07d87611a71007e00f927d0375007e007927d000e000c02a92f716e6111c10f8257170d003e002801f0c6a001c0078003006a190458381a9216606fa01ac43b0842193c001800705b200d47648f730f7e0f1c1e78af70ec20c5c03c401f808a49f400f405181ba170a00fc003000e06ec58090b3003d01160028037800e18d40074005885a001c01b80030c9e19d4482891108ca22e4022891700a2108421d82d9006a118476487bf062e1d84002804380fe003c57f4005878e00dc001807915ee029c130844f000e003c0748431054a0014871804305be014c16d4051885a001c3278675120a119402289170006014443e8bc280a3001c001804d001e02dc2158098809b01fc0014045806e002410140318856000c2258007001e0c9c23740238eea039a00ac87d0005004e001800700fe003a004c007001e02d40a74003800e00340098007002a003c94e8007001e00240d38009000600c40118ba8802b2bec004c0090136002401b84450c9e000c0188007002a02b43b0899f12be258446f88b9131a062c5e940158012004e01b802f000500260098003001211342158a4f15ed004e0018699001301440048003025a00ba004c64f088a001c001803100a2011400a88b711be01d40048013012501160048b00805f198c10380e1009a3b7c054400980a20024003800f01c2000a004c007001e000c0188009085a008a004c003025a001c007814f088a193c0dd8009120a119440189170f7e2f0c2288217035a0f9c0b3812701d20f0402280af04ce1a8c0dd8bd117a61d5c2d785f11c321ea4017405180a2001c0068a6c80a3000c0188007016a40d4007805100471d5c3ae8e190f62011c02f87190f161e342c0802280a3001c05a8a8e802702440038421063a004c003843700ed000e01380028033108400c4027800e0032001c00316da009c001805101362bd2028c003004e2bd401b803f8b2a00f2013c007001e18d40018007001e11140a78a83007e354c003800f0282009c5b7403f800e01d41048c0e804f244445c8b73063a3f3a012c04d1a71006600381588007001c00191bf003218d4015800f0312355c786841f004a05540ee8bae804b001c3288101163201a476b40198006001c31a802b001e06aa001c007006e000c536816500f600640494003885a19441028007001e053c2188757004a000c3fa87a91f7e2eb45d785f10b5e14b40594003800e10b4001807b2362460a012ca89000e003c3ab8431029e10b4001875d0fea1ec401285ef0be217dc575805f0b321c8403840258886001c9918d1d10163b247da85cd05e618647d289991eed00660038037012201ec0cc9182802b10840de40139ee6161c0cc40098006015400382090cee2b942c38c9a8007001c0098003001d001e4048061002a001c00c8009036a018437887370f7235c401b805100122f445e98b0101b6193c1f88dbf00b62f3a00cce190eae0064195837c800f20240034015901200540188007800e00245b94007801200942c080270b0e001c09083f11ae21ee46df880902f9001e0048015000e00f44048c7c807b18d43aa80290eb600fc3d880471a65009e012866f0012001c02b8131024200f405e83f100aa03243df8026804b00240038061024204c405e805500122024106802480c3002400a8809176d0146004805080af002400a800710122b3a013c43f000e009a004c123237e00dc00a8afd0012) (q (ReplayFast.packedGroup 6 0x624001801300a237b2007c0150ff2191c01380190036003c3db800501ea00ec000ce771cf61ff400040158036005c00787b70066001400a878b001204c42058409085600842ce801c803f00cc01d8041003d007607a802700320072010c03b07ce00e400fc3bd04ba0d2a007c005002a1e2c2c080f500120c5c09881f914f21fcc9008027003218a4316863f003a0f9c6df800e803b0624027400f804e006420f8a4307ce1f9c3f78e290bde15fc07d8143107e210445a800f008600c401580350876116c2448c5906da012200dc005002a1e2c004801b03f21fcc2068aa8803700140f78015003a18a431686470e6a105c20982ad003e00843ea801b0fc20ef41df8a43010626640d6930e8043005400e8647003e1a9424b8027003203d4500800e803f001400a8cde803b001404a87f8802b005c004871d0e321c8c019927d0029005e3d880c10c561fca00ac77306950026002878d0e46002401240118e321c7400280291aae1ec420681c0801300143c687190e3a191c53c87f90f621f7420680330e6a18cc3424005806e455c0058007000a1c8439187770efe3f94008805f001100460029157000e00a46ab87df004200363ee87d30816102402e4009804e004476180f500323a6474e8ea30a66008a002d157000e49f48ab8007001a0f9c00b8619148600dc00487950016001419d801d0eb600a46ab86490116157c00a87b10816102401f401d806e00243ca800506760cc48ab8007001a005c18b8761008a002c521805507ce18643f987f50fce18a42048e29210a009c00c80f51cde39c473a84c5003a007c04d807c800b455c003800d07ce002401b8795002e002c110834b00420c1418180290fea102c8a381eb00090036004801722ae001c09880370312000c01680d71c3207143f080991dfe00341e7804c805b455c00381310012000c0c48017003614a43ad80291aae022c3d887e1081610240008f071e120ef437186b9139a1c3c394802c8037001c09880030312002c01380f5003500260179157000e1dec7f2874f0e8e00ec3ab8755001600dc1f387e70f62008401380f50032018c4f080091d363a947508e951d3a3a5c03984c522d100be8ab80070ef63f943ab87550262002c0174017a2ae001c09880170096000a00bd157000e005c1f28046802f00dc00b9157000e04c4005803d00970f9c023c7ef24c61edc023403d804e0624062801300a237e46fb84db1bf5005e8ab80070262002c01b80170a2e143c013803d092a1d740ed80f500320f941f3804b009f000c72d403da2ae002c01b80170a1e145c01e804e800701840018030802f455c0058037002e00f68df803c802f455c0058027000e04c400b87b70eba1f943f780f500320ecc1f380990312398c73981cf1cb5005e00b813b006e1e548ab8007001638643f287ef240200ec1f2876b0695005e8ab80070e8e018c01d8016806f00dc022c7b7027500fe1de83bf139a1ccc0ba40378ef21e049008e19005229e40058027003203d43b880091cd100be07a8027003202640c48e5b00b6000c03440218f6e028200dc0191cb5003e01b864716422ee40078b750cba05140338685179e2c0c0c483cf00ca028c5c4400f806e191c94c8b03006e191c32c8bdd16422ee45ed800f013e2f3a007c0371642062458186470cb249f4069801a800b03d47058004800f001c04c8025001e46fc052812d007d003e1fc80a52572003a00cc12d00a5003e0968019015603d4046800f00a639aa007c043079200c2003c0a5001e001c02c8019004200c404680430016011403d802f079e072400c80f500b6023c7358ccf07f60cc40354021803200c400c802106760092010c1c9031201b2007c00700b2003c021831d00fe0082007c00f00860c7c02b406980d20c7c03b406d80063bf2035c08700410046008800c80b703d47348053815e02c4029400780b2002c0038019015201e2003c059000e271403d4007808a023401891bf001602c402c805b237e002c03d844d01ea01ac14f800680d710941e5834f039201ac39b92010f5206240018cc906ea01b4445406b889a10940358107000f001c856406ba37e00d443c889100d501b622088a080d702b4100808480b710ac0058079089a029a02cc0910016195c102887d011202347d088570282016402d8093019e01c202cc1c90282195c7d088591036216c42091bf012e01d4040806f00ee016418d80db00d603fc04e806c812f050401086571f42215c10280cf0089022632b80190112025c7d088591036016409e8a968123002c046809100fe009c0228043079a37744864091812200640134091806207240c48197041a0f2c0018eff1dea0fec6e187231d72195c07187430f7e17bc3f280210f5204040f880908037070c00d83c31de902ce323800a8163009c047c0db006901460478050815f036c02240ad815a010c226842b149e0092056c529014a04b485992f7011a008401280ab008a03d404380db199d02ae19d805e8153113421580a7949e0012052c00b004d017e3ab875d1c321ec402f80470309027e2fa809e8147197432386870c1a0f949418409043a15944ec409f879e05ec25b4045a2ae0112003c335000d015e8598056800f0d14003409b888604040518cfa8007000c11e40998006052a036c00300d9025e0018ade8127) (ReplayFast.packedGroup 2 0x9157000d00068ab800b00061d543ab874f0e8e00ec00280f5004e00640004003801a000c004833b25520092006c009000a0cdc00580b30b5a29e43fc878b0fbe0032001c017001204c4002800f237e1d6c6ab801108161024206878b0a42169c2d28033003e009c01083e508ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34917 : (runProg 6 (evenMask 217) (s34917,get4 s34917 0) p34917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h63 h78 h80 h103 h106 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s34917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 (R Z3233 u61 61) 63),Z7548,(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4218,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1471 29),Z5253,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2257,(R (R Z6764 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1026,Z4745,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5611,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u128 128),Z6949,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z308,Z3741,Z308,Z308⟩,⟨Z1180,(R (R Z4910 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1858,Z6130,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z4014,Z488,Z488⟩,⟨Z1347,(R (R (R Z5074 u14 14) u20 20) u78 78),Z1347,Z1347⟩,⟨Z2030,Z6390,Z2030,Z2030⟩,⟨(R u120 Z2876 120),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7659 u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4280 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5330 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),Z6820,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z174,Z3589,Z174,Z174⟩,⟨(R u29 Z1050 29),Z4774,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6976,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3797,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4937 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z1905 109),Z6197,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7256 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,⟨Z1380,(R (R Z5096 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6470,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2927 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z7741,(R u1 Z42 1)⟩,⟨Z930,Z4424,Z930,Z930⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5377 u20 20),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2330 45),Z6851,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,⟨Z1114,Z4813,Z1114,Z1114⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z372,Z3845,Z372,Z372⟩,⟨(R u120 Z1243 120),Z4973,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1948,Z6266,Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z7309,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z560,(R (R Z4142 u14 14) u78 78),Z560,Z560⟩,⟨Z1410,(R (R Z5122 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2158,Z6562,Z2158,Z2158⟩,⟨(R u63 Z3011 63),(R (R Z7484 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R Z7790 u128 128),(R u1 Z89 1)⟩,⟨Z980,(R Z4596 u106 106),Z980,Z980⟩,⟨(R Z1630 u16 16),Z5511,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2421 109),(R Z6916 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3689,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1146,Z4849,Z1146,Z1146⟩,⟨Z1838,Z6069,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z7088,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3886,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨Z1976,(R (R Z6322 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2787,(R (R Z7403 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1446 124),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,(R Z6649 u128 128),Z2235,Z2235⟩,⟨(R u124 Z3094 124),Z7510,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3274 63),Z7555,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4232,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5270 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z141,Z3547,Z141,Z141⟩,⟨Z1030,(R (R Z4754 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1723,Z5638,Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u128 128),Z6953,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z322 u39 39),Z3760,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1193,(R (R Z4915 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1862,Z6146,Z1862,Z1862⟩,⟨Z2626,(R (R Z7197 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4028,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1353,(R (R (R Z5078 u14 14) u20 20) u78 78),Z1353,Z1353⟩,⟨Z2048,Z6410,Z2048,Z2048⟩,⟨(R u120 Z2885 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7668,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4296 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5340 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3595,Z178,Z178⟩,⟨(R u93 Z1077 93),(R Z4785 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,(R Z4941 u20 20),Z1230,Z1230⟩,⟨Z1924,Z6206,Z1924,Z1924⟩,⟨Z2681,(R Z7291 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z542,(R (R (R Z4126 u14 14) u20 20) u78 78),Z542,Z542⟩,⟨Z1388,(R (R Z5104 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u120 Z2072 120),Z6494,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2946,(R (R Z7462 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,Z7749,(R u65 Z62 65)⟩,⟨Z934,(R Z4488 u106 106),Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z5403 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6862 u128 128),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨Z1122,(R Z4819 u106 106),Z1122,Z1122⟩,⟨Z1826,Z6033,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3854,Z382,Z382⟩,⟨(R u120 Z1247 120),Z4982,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1960,(R (R Z6293 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u120 Z2763 120),Z7314,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z565,(R (R Z4146 u14 14) u78 78),Z565,Z565⟩,⟨Z1414,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1414,Z1414⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R Z7802 u128 128),(R u1 Z99 1)⟩,⟨Z986,(R Z4656 u106 106),Z986,Z986⟩,⟨(R Z1653 u80 80),(R Z5525 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2441,(R (R Z6934 u16 16) u80 80),Z2441,Z2441⟩⟩,⟨⟨Z286,Z3707,Z286,Z286⟩,⟨Z1155,Z4859,Z1155,Z1155⟩,⟨Z1846,Z6078,Z1846,Z1846⟩,⟨(R u49 Z2586 49),(R Z7094 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3975,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R (R Z5057 u14 14) u20 20) u78 78),Z1321,Z1321⟩,⟨(R u103 Z2010 103),(R (R Z6341 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7407 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z599,(R (R Z4171 u14 14) u78 78),Z599,Z599⟩,⟨Z1450,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1450,Z1450⟩,⟨Z2239,(R (R Z6733 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u124 Z3101 124) u128 128),Z7515,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R Z7604 u128 128),(R u1 Z15 1)⟩,⟨(R Z748 u16 16),(R Z4262 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5313 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,(R (R Z6791 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R Z162 u20 20),Z3572,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1034,(R (R Z4758 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1736,(R Z5687 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6957,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z329,Z3764,Z329,Z329⟩,⟨Z1198,Z4923,Z1198,Z1198⟩,⟨Z1866,Z6170,Z1866,Z1866⟩,⟨(R (R Z2651 u20 20) u56 56),Z7203,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z512,(R (R Z4052 u14 14) u78 78),Z512,Z512⟩,⟨Z1357,(R (R (R Z5083 u14 14) u20 20) u78 78),Z1357,Z1357⟩,⟨(R (R Z2055 u39 39) u56 56),Z6426,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7446 u16 16) u80 80),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7688,(R u65 Z34 65)⟩,⟨Z901,Z4330,Z901,Z901⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5353 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2318 109),Z6840,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z182,Z3615,Z182,Z182⟩,⟨Z1091,(R Z4793 u20 20),Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5978,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),(R Z7008 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3820,Z356,Z356⟩,⟨(R u120 Z1234 120),(R Z4947 u20 20),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1935,(R (R Z6233 u16 16) u80 80),Z1935,Z1935⟩,⟨(R u113 Z2714 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,(R (R Z4131 u14 14) u78 78),Z546,Z546⟩,⟨Z1395,(R (R Z5109 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7468 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R Z7765 u128 128),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R Z4528 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z5433,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z6868 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,Z4828,Z1134,Z1134⟩,⟨Z1830,(R (R Z6042 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨(R u29 Z1260 29),Z4993,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1967,(R (R Z6302 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2772 120),Z7354,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z573,(R (R Z4151 u14 14) u78 78),Z573,Z573⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5139 u14 14) u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2211,Z6602,Z2211,Z2211⟩,⟨(R Z3051 u127 127),Z7494,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R Z7831 u128 128),(R u1 Z103 1)⟩,⟨Z1018,(R Z4735 u20 20),Z1018,Z1018⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5544 u106 106),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2456,(R (R Z6938 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨(R Z295 u78 78),Z3719,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1166,(R Z4869 u106 106),Z1166,Z1166⟩,⟨Z1850,Z6101,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z7136 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3988 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R (R Z5061 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u103 Z2021 103),Z6350,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7414 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z606,Z4200,Z606,Z606⟩,⟨(R u124 Z1455 124),(R Z5195 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,Z6753,Z2243,Z2243⟩,⟨(R u126 Z3204 126),Z7524,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z7645,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R Z4274 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5321 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2288 124),Z6799,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3579,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1038,(R (R Z4763 u14 14) u78 78),Z1038,Z1038⟩,⟨(R Z1760 u106 106),Z5712,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2498 49),Z6972,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z334,Z3774,Z334,Z334⟩,⟨Z1203,Z4927,Z1203,Z1203⟩,⟨Z1870,Z6185,Z1870,Z1870⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7209,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,⟨Z1369,(R (R Z5091 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6454,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u49 Z2902 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,Z7733,(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z4382,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5368 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),(R Z6847 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z186,Z3619,Z186,Z186⟩,⟨Z1107,Z4801,Z1107,Z1107⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z363,Z3825,Z363,Z363⟩,⟨Z1238,Z4967,Z1238,Z1238⟩,⟨Z1943,Z6246,Z1943,Z1943⟩,⟨Z2744,(R (R Z7305 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z555,(R (R Z4136 u14 14) u78 78),Z555,Z555⟩,⟨Z1406,(R (R Z5117 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z7775 u128 128),(R u65 Z70 65)⟩,⟨Z968,(R Z4562 u106 106),Z968,Z968⟩,⟨Z1624,Z5459,Z1624,Z1624⟩,⟨(R u109 Z2409 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z260,Z3671,Z260,Z260⟩,⟨Z1142,Z4839,Z1142,Z1142⟩,⟨Z1834,Z6058,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z7082,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,Z3881,Z398,Z398⟩,⟨(R u93 Z1287 93),Z5003,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,(R (R Z6313 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2776 120),(R (R Z7399 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z580,(R (R Z4156 u14 14) u78 78),Z580,Z580⟩,⟨Z1441,(R (R Z5148 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R u124 Z3086 124),Z7503,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,Z4739,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2460 u16 16),(R (R Z6944 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3729,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1172,(R (R Z4906 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1854,Z6114,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7180,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,⟨Z1337,(R (R (R Z5066 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨(R u103 Z2026 103),Z6366,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2869 120),(R (R Z7424 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4213,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1459 124),Z5225,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2249,Z6757,Z2249,Z2249⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7533,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 (R Z3234 u61 61) 63),Z7550,(R u1 Z4 1)⟩,⟨Z618,Z4220,Z618,Z618⟩,⟨(R u29 Z1475 29),Z5259,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2260,(R Z6778 u128 128),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z128 65),Z3542,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1027,(R (R Z4751 u14 14) u78 78),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z6950,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z314,Z3756,Z314,Z314⟩,⟨Z1181,(R (R Z4911 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1859,Z6134,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,⟨Z1348,(R (R (R Z5075 u14 14) u20 20) u78 78),Z1348,Z1348⟩,⟨Z2041,Z6394,Z2041,Z2041⟩,⟨(R u120 Z2878 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z7660,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4288 u20 20) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5331 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z6822,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z175,Z3591,Z175,Z175⟩,⟨(R u29 Z1051 29),Z4775,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1786 u39 39),(R Z5754 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6977,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3799,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4938 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6198,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z7271 u128 128),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z533,(R (R Z4122 u14 14) u78 78),Z533,Z533⟩,⟨Z1381,(R (R Z5097 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2067,Z6478,Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,Z7742,(R u1 Z43 1)⟩,⟨Z931,(R Z4442 u106 106),Z931,Z931⟩,⟨(R u29 Z1567 29),(R Z5385 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R Z6855 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z191,Z3637,Z191,Z191⟩,⟨Z1116,Z4814,Z1116,Z1116⟩,⟨Z1823,Z6022,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1244,Z4974,Z1244,Z1244⟩,⟨Z1950,Z6270,Z1950,Z1950⟩,⟨(R (R Z2758 u56 56) u62 62),Z7310,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z561,(R (R Z4143 u14 14) u78 78),Z561,Z561⟩,⟨Z1411,(R (R Z5127 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2159,(R Z6566 u128 128),Z2159,Z2159⟩,⟨(R u63 Z3018 63),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R Z7793 u128 128),(R u1 Z90 1)⟩,⟨Z983,Z4600,Z983,Z983⟩,⟨(R Z1631 u16 16),Z5516,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z270,Z3690,Z270,Z270⟩,⟨Z1147,Z4850,Z1147,Z1147⟩,⟨Z1839,Z6070,Z1839,Z1839⟩,⟨(R u49 Z2577 49),Z7089,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3894,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1309,(R Z5022 u106 106),Z1309,Z1309⟩,⟨(R u103 Z2004 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u63 Z2802 63),(R (R Z7404 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z593,(R (R Z4167 u14 14) u78 78),Z593,Z593⟩,⟨Z1447,(R (R Z5159 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,⟨(R u124 Z3098 124),(R Z7511 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R Z7556 u128 128),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4254 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u60 60),(R (R Z6785 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z146,Z3563,Z146,Z146⟩,⟨Z1031,(R (R Z4755 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1733,Z5654,Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u128 128),Z6954,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),Z3761,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1195,(R (R Z4916 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1863,Z6154,Z1863,Z1863⟩,⟨Z2628,(R (R Z7200 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z509 u106 106),Z4032,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1354,(R (R (R Z5079 u14 14) u20 20) u78 78),Z1354,Z1354⟩,⟨(R (R Z2051 u39 39) u56 56),Z6414,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7672 u128 128),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5342 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2314 109),Z6830,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z179,Z3596,Z179,Z179⟩,⟨(R u93 Z1082 93),(R Z4786 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5962,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),Z6993,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,Z3816,Z347,Z347⟩,⟨(R u120 Z1231 120),(R Z4942 u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1925,Z6209,Z1925,Z1925⟩,⟨(R u49 Z2682 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,(R (R (R Z4127 u14 14) u20 20) u78 78),Z543,Z543⟩,⟨Z1389,(R (R Z5105 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u120 Z2075 120),Z6498,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7464 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z7750,(R u65 Z63 65)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5425,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6863,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,Z4820,Z1125,Z1125⟩,⟨Z1827,Z6034,Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3855,Z383,Z383⟩,⟨Z1248,(R Z4984 u106 106),Z1248,Z1248⟩,⟨Z1962,(R (R Z6294 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z7316,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z567,(R (R Z4147 u14 14) u78 78),Z567,Z567⟩,⟨Z1416,(R (R Z5132 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2199,Z6586,Z2199,Z2199⟩,⟨(R u124 Z3033 124),Z7490,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R Z7816 u128 128),(R u1 Z100 1)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R Z1654 u128 128),Z5536,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2443,(R (R Z6935 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨Z1158,(R Z4861 u106 106),Z1158,Z1158⟩,⟨Z1847,Z6086,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z7099,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3978 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1322,(R (R Z5058 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u103 Z2013 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2817 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z600,(R (R Z4172 u14 14) u78 78),Z600,Z600⟩,⟨Z1451,(R (R Z5178 u14 14) u78 78),Z1451,Z1451⟩,⟨Z2240,(R Z6747 u128 128),Z2240,Z2240⟩,⟨(R u124 Z3102 124),Z7516,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R Z7611 u128 128),(R u1 Z18 1)⟩,⟨Z750,(R Z4266 u20 20),Z750,Z750⟩,⟨(R u93 Z1490 93),(R Z5314 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2278 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z163,Z3574,Z163,Z163⟩,⟨Z1035,(R (R Z4759 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1737,Z5708,Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R Z6958 u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3765,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,Z4924,Z1199,Z1199⟩,⟨Z1867,(R (R Z6174 u16 16) u80 80),Z1867,Z1867⟩,⟨(R (R Z2652 u20 20) u60 60),Z7204,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z513,(R Z4058 u20 20),Z513,Z513⟩,⟨Z1359,(R (R Z5088 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u103 Z2057 103),Z6434,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7447 u16 16) u80 80),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7691,Z35⟩,⟨(R Z904 u20 20),Z4332,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,(R Z5357 u20 20),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6841,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z183,Z3616,Z183,Z183⟩,⟨Z1095,(R Z4794 u20 20),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5986,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),Z7009,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,Z3821,Z357,Z357⟩,⟨Z1235,Z4952,Z1235,Z1235⟩,⟨Z1936,(R (R Z6234 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z548,(R (R Z4132 u14 14) u78 78),Z548,Z548⟩,⟨Z1396,(R (R Z5110 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R Z7767 u128 128),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4532,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6877 u128 128),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,Z4829,Z1135,Z1135⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨(R u29 Z1261 29),(R Z4995 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R (R Z6306 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2773 120),(R Z7376 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z574,(R (R Z4152 u14 14) u78 78),Z574,Z574⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z5141 u14 14) u78 78) u106 106),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2212,Z6606,Z2212,Z2212⟩,⟨(R u124 Z3080 124),Z7495,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R Z7847 u128 128),(R u1 Z104 1)⟩,⟨Z1019,Z4736,Z1019,Z1019⟩,⟨(R (R Z1658 u80 80) u128 128),Z5545,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2457 u16 16),(R (R Z6939 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z296,Z3722,Z296,Z296⟩,⟨Z1167,(R Z4884 u106 106),Z1167,Z1167⟩,⟨Z1851,Z6102,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z7157 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R (R Z5062 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u103 Z2022 103),Z6354,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z607,Z4204,Z607,Z607⟩,⟨Z1456,(R Z5198 u20 20),Z1456,Z1456⟩,⟨Z2244,Z6754,Z2244,Z2244⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7525,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z7646,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z4275 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5322 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2290 u106 106),(R Z6805 u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R Z167 u20 20),Z3581,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1040,(R Z4768 u20 20),Z1040,Z1040⟩,⟨Z1761,(R Z5718 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2499 49),Z6973,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3793,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1204,Z4928,Z1204,Z1204⟩,⟨Z1871,Z6186,Z1871,Z1871⟩,⟨(R u120 Z2661 120),Z7212,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,⟨Z1370,(R (R Z5092 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u103 Z2063 103),Z6458,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u49 Z2907 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7734,(R u1 Z39 1)⟩,⟨Z908,Z4384,Z908,Z908⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5373 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2326 109),Z6848,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3620,Z187,Z187⟩,⟨Z1108,Z4803,Z1108,Z1108⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨(R u49 Z2524 49),Z7039,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨(R u120 Z1240 120),Z4968,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1945,Z6254,Z1945,Z1945⟩,⟨Z2753,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z556,(R (R Z4138 u14 14) u78 78),Z556,Z556⟩,⟨Z1407,(R (R Z5118 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2152,Z6546,Z2152,Z2152⟩,⟨(R u124 Z2987 124),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,Z7776,(R u65 Z71 65)⟩,⟨Z969,(R Z4564 u106 106),Z969,Z969⟩,⟨(R Z1627 u16 16),Z5464,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨Z1143,Z4840,Z1143,Z1143⟩,⟨Z1835,Z6061,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z7084,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3882,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R Z5005 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R (R Z6314 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u126 Z2777 126),(R (R Z7400 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z581,(R (R (R Z4161 u14 14) u78 78) u106 106),Z581,Z581⟩,⟨Z1442,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1442,Z1442⟩,⟨Z2223,(R Z6626 u128 128),Z2223,Z2223⟩,⟨(R u124 Z3087 124),Z7505,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z4740,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2461 u16 16),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1175,(R (R Z4907 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1855,Z6118,Z1855,Z1855⟩,⟨(R u113 Z2605 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z4008,Z475,Z475⟩,⟨Z1341,(R (R Z5067 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u103 Z2027 103),Z6374,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2870 120),(R (R Z7425 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4214,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1460,(R Z5228 u106 106),Z1460,Z1460⟩,⟨Z2251,Z6758,Z2251,Z2251⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7538 u128 128),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 (R Z3235 u61 61) 63),(R Z7551 u128 128),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4226 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2263 u60 60),(R (R Z6779 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1028,(R (R (R Z4752 u14 14) u20 20) u78 78),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6951,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z317,Z3758,Z317,Z317⟩,⟨Z1184,(R (R Z4912 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1860,Z6138,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4022 u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,(R (R (R Z5076 u14 14) u20 20) u78 78),Z1349,Z1349⟩,⟨Z2043,(R Z6398 u128 128),Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7666 u128 128),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4290 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5334 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2310 45),Z6823,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z176,Z3593,Z176,Z176⟩,⟨(R u93 Z1070 93),Z4779,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),(R Z5768 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z6980,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z343,Z3800,Z343,Z343⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4939 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6201,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2673 120),(R Z7277 u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z536,(R (R Z4123 u14 14) u78 78),Z536,Z536⟩,⟨Z1382,(R (R Z5102 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u120 Z2068 120),Z6482,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2934 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R Z7747 u128 128),(R u1 Z44 1)⟩,⟨Z932,Z4474,Z932,Z932⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5397 u20 20) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2334 45),Z6856,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨Z1117,Z4816,Z1117,Z1117⟩,⟨Z1824,(R Z6026 u128 128),Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3850,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1245 120),Z4979,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1956,Z6278,Z1956,Z1956⟩,⟨(R (R Z2760 u56 56) u62 62),Z7311,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z562,(R (R Z4144 u14 14) u78 78),Z562,Z562⟩,⟨Z1412,(R (R Z5128 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R (R Z7486 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7795 u128 128),(R u1 Z91 1)⟩,⟨Z984,(R Z4650 u106 106),Z984,Z984⟩,⟨(R Z1632 u16 16),Z5521,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2435,Z6918,Z2435,Z2435⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨Z1148,(R Z4852 u106 106),Z1148,Z1148⟩,⟨Z1840,Z6073,Z1840,Z1840⟩,⟨(R u49 Z2578 49),Z7092,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3950,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨(R u103 Z2007 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u63 Z2805 63),(R (R Z7405 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z594,(R (R Z4168 u14 14) u78 78),Z594,Z594⟩,⟨(R u124 Z1448 124),(R (R Z5160 u14 14) u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2237,(R (R Z6716 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R u124 Z3099 124) u128 128),Z7512,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R Z7577 u128 128),(R u1 Z11 1)⟩,⟨Z724,(R Z4256 u20 20),Z724,Z724⟩,⟨(R u93 Z1486 93),Z5272,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2274 124),(R (R Z6786 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z148,Z3564,Z148,Z148⟩,⟨Z1032,(R (R Z4756 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6955,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3762,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1196,(R Z4921 u20 20),Z1196,Z1196⟩,⟨Z1864,Z6158,Z1864,Z1864⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7201 u16 16) u80 80) u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4050 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1355,(R (R (R (R Z5081 u14 14) u20 20) u78 78) u106 106),Z1355,Z1355⟩,⟨(R Z2052 u39 39),Z6418,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7444 u16 16) u80 80),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R Z7684 u128 128),(R u65 Z31 65)⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z5345 u20 20) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3613,Z180,Z180⟩,⟨(R u93 Z1083 93),(R Z4788 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2513 113),Z6994,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1232,(R (R Z4945 u20 20) u106 106),Z1232,Z1232⟩,⟨Z1930,Z6210,Z1930,Z1930⟩,⟨(R u49 Z2693 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z544,(R (R (R Z4128 u14 14) u20 20) u78 78),Z544,Z544⟩,⟨Z1391,(R (R Z5106 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u120 Z2076 120),Z6502,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7466 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R Z7753 u128 128),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z4520,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6864,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3645,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1132,Z4821,Z1132,Z1132⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3857,Z385,Z385⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z1963,(R (R Z6298 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u126 Z2768 126),Z7318,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z568,(R (R Z4148 u14 14) u78 78),Z568,Z568⟩,⟨Z1419,(R (R Z5133 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2209,Z6590,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z7491,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z7818,(R u1 Z101 1)⟩,⟨Z1016,(R (R Z4733 u14 14) u78 78),Z1016,Z1016⟩,⟨(R (R Z1655 u80 80) u128 128),Z5537,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2446,(R (R Z6936 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,⟨Z1160,Z4862,Z1160,Z1160⟩,⟨Z1848,Z6090,Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R Z7106 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3979 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5059 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u103 Z2016 103),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z601,(R Z4190 u20 20),Z601,Z601⟩,⟨(R u124 Z1452 124),(R Z5193 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R (R Z6749 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u124 Z3103 124) u128 128),Z7520,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R Z7617 u128 128),(R u65 Z19 65)⟩,⟨Z767,(R Z4270 u20 20),Z767,Z767⟩,⟨(R u93 Z1491 93),(R Z5316 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2285 124),Z6796,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R Z164 u20 20),Z3575,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1036,(R (R (R Z4761 u14 14) u78 78) u106 106),Z1036,Z1036⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2494 49),Z6959,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨Z1200,Z4925,Z1200,Z1200⟩,⟨Z1868,Z6178,Z1868,Z1868⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7206,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,⟨Z1360,(R (R Z5089 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6438,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7451 u16 16) u80 80),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7699,(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z4336,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5358 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6842,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3617,Z184,Z184⟩,⟨Z1096,Z4799,Z1096,Z1096⟩,⟨(R u103 Z1809 103),Z5990,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),(R Z7015 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,⟨(R u120 Z1236 120),Z4953,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R Z2731 u125 125),(R (R Z7303 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,(R (R Z4134 u14 14) u78 78),Z550,Z550⟩,⟨Z1400,(R (R Z5115 u14 14) u78 78),Z1400,Z1400⟩,⟨(R Z2133 u106 106),Z6537,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z2979 126),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z7769,(R u65 Z68 65)⟩,⟨Z962,Z4536,Z962,Z962⟩,⟨(R Z1604 u127 127),Z5445,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2395 45),(R Z6880 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3656,Z244,Z244⟩,⟨Z1137,Z4833,Z1137,Z1137⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z392,Z3875,Z392,Z392⟩,⟨(R u93 Z1281 93),Z4997,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,(R (R Z6309 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7382 u128 128),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z575,(R (R Z4154 u14 14) u78 78),Z575,Z575⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5142 u14 14) u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2214,Z6614,Z2214,Z2214⟩,⟨(R u124 Z3081 124),(R Z7500 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1020,Z4737,Z1020,Z1020⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨(R Z2458 u16 16),(R (R Z6940 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z297 u78 78),Z3724,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1169,(R (R Z4904 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1852,Z6106,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3991,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5063 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u103 Z2024 103),Z6358,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z611,Z4208,Z611,Z611⟩,⟨(R u124 Z1457 124),Z5213,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2246,Z6755,Z2246,Z2246⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7530 u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R Z7651 u128 128),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z4276 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5328 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R Z6817 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3582,Z172,Z172⟩,⟨Z1041,Z4769,Z1041,Z1041⟩,⟨(R Z1762 u106 106),(R Z5732 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2500 49),Z6974,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3794,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,(R Z4930 u106 106),Z1209,Z1209⟩,⟨(R Z1894 u39 39),Z6190,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7213,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z524,Z4084,Z524,Z524⟩,⟨Z1375,(R (R Z5093 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6462,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R Z2916 u61 61),(R (R Z7455 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,Z7735,(R u1 Z40 1)⟩,⟨Z921,Z4386,Z921,Z921⟩,⟨(R u29 Z1564 29),(R (R Z5375 u20 20) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6849,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z188,Z3632,Z188,Z188⟩,⟨Z1111,Z4804,Z1111,Z1111⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3841,Z366,Z366⟩,⟨Z1241,Z4969,Z1241,Z1241⟩,⟨Z1946,Z6258,Z1946,Z1946⟩,⟨(R (R Z2755 u56 56) u62 62),Z7307,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z557,(R (R Z4139 u14 14) u78 78),Z557,Z557⟩,⟨Z1408,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1408,Z1408⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R u126 Z2990 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z7777,Z87⟩,⟨Z971,Z4567,Z971,Z971⟩,⟨Z1628,Z5468,Z1628,Z1628⟩,⟨(R u109 Z2412 109),Z6903,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z266,Z3675,Z266,Z266⟩,⟨Z1144,(R Z4842 u106 106),Z1144,Z1144⟩,⟨Z1836,Z6062,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z7085,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3883,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z5006,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z6318 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u126 Z2778 126),(R (R Z7401 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z585,(R (R (R Z4162 u14 14) u78 78) u106 106),Z585,Z585⟩,⟨(R u124 Z1443 124),(R (R Z5151 u14 14) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,⟨(R u124 Z3092 124),Z7506,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1024,Z4741,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z6946,Z2466,Z2466⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨Z1177,(R (R Z4908 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1856,Z6122,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4012,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1342,(R (R Z5068 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u103 Z2028 103),Z6378,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2872 120),(R (R Z7426 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z615,Z4215,Z615,Z615⟩,⟨(R u29 Z1468 29),(R Z5240 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z6761,Z2253,Z2253⟩,⟨(R u63 Z3216 63),Z7546,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 (R Z3237 u61 61) 63),Z7553,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4228 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5268,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2266 u60 60),(R (R Z6781 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R (R Z4753 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1712,(R Z5633 u106 106),Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u128 128),Z6952,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z321,Z3759,Z321,Z321⟩,⟨Z1186,(R (R (R Z4914 u14 14) u78 78) u106 106),Z1186,Z1186⟩,⟨Z1861,Z6142,Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4024 u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1350,(R (R (R Z5077 u14 14) u20 20) u78 78),Z1350,Z1350⟩,⟨Z2045,Z6402,Z2045,Z2045⟩,⟨(R u120 Z2882 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7667,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4294 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5335 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6828 u128 128),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z177,Z3594,Z177,Z177⟩,⟨(R u93 Z1076 93),(R Z4784 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5954,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),(R Z6981 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3811,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1229,(R Z4940 u20 20),Z1229,Z1229⟩,⟨(R u109 Z1917 109),Z6202,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2674 124),(R Z7286 u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z541,(R (R Z4124 u14 14) u78 78),Z541,Z541⟩,⟨Z1383,(R (R Z5103 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u120 Z2070 120),Z6486,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2942 u125 125),(R (R Z7461 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,Z7748,(R u1 Z45 1)⟩,⟨Z933,Z4476,Z933,Z933⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5398 u20 20) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6857,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨Z1119,Z4817,Z1119,Z1119⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u49 Z2530 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3852,Z380,Z380⟩,⟨(R u120 Z1246 120),Z4981,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1957,Z6282,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7313,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z563,(R (R Z4145 u14 14) u78 78),Z563,Z563⟩,⟨Z1413,(R (R Z5129 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2197,Z6574,Z2197,Z2197⟩,⟨(R u124 Z3028 124),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,Z7797,(R u1 Z92 1)⟩,⟨Z985,(R Z4652 u106 106),Z985,Z985⟩,⟨Z1637,Z5522,Z1637,Z1637⟩,⟨Z2440,(R (R Z6932 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z285,Z3694,Z285,Z285⟩,⟨Z1154,Z4854,Z1154,Z1154⟩,⟨Z1845,Z6074,Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z7093,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3973,Z406,Z406⟩,⟨Z1318,(R Z5036 u106 106),Z1318,Z1318⟩,⟨(R u103 Z2009 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7406 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z595,(R (R Z4170 u14 14) u78 78),Z595,Z595⟩,⟨(R u124 Z1449 124),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2238,Z6729,Z2238,Z2238⟩,⟨(R (R u124 Z3100 124) u128 128),Z7513,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R Z7596 u128 128),(R u1 Z12 1)⟩,⟨(R Z747 u16 16),(R Z4258 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5278 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2276 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z159,Z3566,Z159,Z159⟩,⟨Z1033,(R (R Z4757 u14 14) u78 78),Z1033,Z1033⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6956,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z328,Z3763,Z328,Z328⟩,⟨Z1197,Z4922,Z1197,Z1197⟩,⟨Z1865,Z6162,Z1865,Z1865⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7202,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4051 u14 14) u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1356,(R (R (R Z5082 u14 14) u20 20) u78 78),Z1356,Z1356⟩,⟨(R (R Z2053 u39 39) u56 56),Z6422,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2889 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7686 u128 128),(R u65 Z32 65)⟩,⟨Z900,Z4328,Z900,Z900⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5347 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2317 109),Z6839,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3614,Z181,Z181⟩,⟨(R u93 Z1088 93),(R Z4789 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1797 103),Z5974,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2514 113),Z7002,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3818,Z354,Z354⟩,⟨Z1233,(R Z4946 u20 20),Z1233,Z1233⟩,⟨Z1934,Z6218,Z1934,Z1934⟩,⟨(R u113 Z2708 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z545,(R (R Z4130 u14 14) u78 78),Z545,Z545⟩,⟨Z1394,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z6506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z7467 u16 16) u80 80) u128 128),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R Z7762 u128 128),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),(R Z4526 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z5431,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6865,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1133,Z4827,Z1133,Z1133⟩,⟨Z1829,(R (R Z6041 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,(R (R Z6301 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7342 u128 128),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z569,(R (R Z4150 u14 14) u78 78),Z569,Z569⟩,⟨Z1425,(R (R Z5138 u14 14) u78 78),Z1425,Z1425⟩,⟨Z2210,(R Z6597 u128 128),Z2210,Z2210⟩,⟨(R u124 Z3035 124),Z7492,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R Z7826 u128 128),(R u1 Z102 1)⟩,⟨Z1017,Z4734,Z1017,Z1017⟩,⟨(R (R Z1656 u80 80) u128 128),Z5542,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2452,(R (R Z6937 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R Z294 u78 78),Z3718,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1165,Z4863,Z1165,Z1165⟩,⟨Z1849,Z6094,Z1849,Z1849⟩,⟨(R u49 Z2589 49),(R Z7117 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3980 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R Z5060 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u103 Z2020 103),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2820 120),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z605,(R Z4192 u20 20),Z605,Z605⟩,⟨(R u124 Z1454 124),(R Z5194 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2242,Z6750,Z2242,Z2242⟩,⟨(R (R u124 Z3104 124) u128 128),Z7522,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7643,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4272 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5317 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2287 124),Z6797,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3578,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1037,(R (R Z4762 u14 14) u78 78),Z1037,Z1037⟩,⟨(R Z1759 u106 106),Z5711,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2497 49),Z6971,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3773,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1201,Z4926,Z1201,Z1201⟩,⟨Z1869,Z6182,Z1869,Z1869⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7208,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z518,Z4080,Z518,Z518⟩,⟨Z1368,(R (R Z5090 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u103 Z2060 103),Z6442,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R Z7711 u128 128),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),Z4380,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5363 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6843,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3618,Z185,Z185⟩,⟨Z1102,Z4800,Z1102,Z1102⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨Z2522,(R Z7021 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3824,Z360,Z360⟩,⟨(R u120 Z1237 120),Z4957,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1940,Z6242,Z1940,Z1940⟩,⟨Z2734,(R (R Z7304 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z551,(R (R Z4135 u14 14) u78 78),Z551,Z551⟩,⟨Z1403,(R (R Z5116 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2150,Z6538,Z2150,Z2150⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,Z7770,(R u65 Z69 65)⟩,⟨Z967,Z4556,Z967,Z967⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6882 u128 128),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,⟨Z1140,Z4838,Z1140,Z1140⟩,⟨Z1833,Z6054,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z395,Z3880,Z395,Z395⟩,⟨(R u93 Z1286 93),Z5002,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1970,(R (R Z6310 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7398 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z579,(R (R Z4155 u14 14) u78 78),Z579,Z579⟩,⟨Z1440,(R (R Z5143 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2217,Z6618,Z2217,Z2217⟩,⟨(R u124 Z3082 124),Z7502,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z4738,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u16 16),(R (R Z6942 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z298 u78 78),Z3726,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1170,(R (R (R Z4905 u14 14) u20 20) u78 78),Z1170,Z1170⟩,⟨Z1853,(R (R Z6110 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7174,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,⟨Z1335,(R (R Z5064 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u103 Z2025 103),Z6362,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2867 120),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4212,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1458 124),Z5217,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2247,Z6756,Z2247,Z2247⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7532,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7654,(R u65 Z24 65)⟩,⟨Z776,(R Z4278 u20 20),Z776,Z776⟩,⟨Z1500,(R Z5329 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z6819,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z173,Z3585,Z173,Z173⟩,⟨(R u29 Z1044 29),Z4770,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u106 106),(R Z5733 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2502 49),Z6975,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z340,Z3795,Z340,Z340⟩,⟨Z1215,Z4931,Z1215,Z1215⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6194,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2668 124),(R Z7214 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z525,(R Z4094 u106 106),Z525,Z525⟩,⟨Z1376,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1376,Z1376⟩,⟨(R u103 Z2065 103),Z6466,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2921 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R Z7740 u128 128),(R u1 Z41 1)⟩,⟨Z923,(R Z4396 u106 106),Z923,Z923⟩,⟨(R u29 Z1565 29),(R Z5376 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6850,Z2329,Z2329⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z1113,Z4808,Z1113,Z1113⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z7054,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z369,Z3843,Z369,Z369⟩,⟨(R u120 Z1242 120),(R Z4972 u106 106),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1947,Z6262,Z1947,Z1947⟩,⟨(R (R Z2756 u56 56) u62 62),Z7308,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z559,(R (R Z4140 u14 14) u78 78),Z559,Z559⟩,⟨Z1409,(R (R Z5121 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2157,Z6558,Z2157,Z2157⟩,⟨Z2999,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R Z7781 u128 128),Z88⟩,⟨Z979,Z4568,Z979,Z979⟩,⟨(R Z1629 u16 16),Z5476,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6909,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3677,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1145,Z4844,Z1145,Z1145⟩,⟨Z1837,Z6066,Z1837,Z1837⟩,⟨Z2575,Z7086,Z2575,Z2575⟩⟩,⟨⟨Z402,Z3885,Z402,Z402⟩,⟨Z1304,Z5012,Z1304,Z1304⟩,⟨Z1974,(R (R Z6321 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u126 Z2780 126),(R (R Z7402 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1444,(R (R Z5152 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2229,Z6638,Z2229,Z2229⟩,⟨(R u124 Z3093 124),Z7509,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z4744 u106 106),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z6948,Z2472,Z2472⟩⟩,⟨⟨Z303,Z3737,Z303,Z303⟩,⟨Z1179,(R (R Z4909 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1857,Z6126,Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z483,Z4013,Z483,Z483⟩,⟨Z1344,(R (R (R Z5073 u14 14) u20 20) u78 78),Z1344,Z1344⟩,⟨(R u103 Z2029 103),Z6386,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2873 120),(R (R Z7432 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4216,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z5248,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2255,(R Z6763 u128 128),Z2255,Z2255⟩,⟨(R u63 (R Z3232 u61 61) 63),Z7547,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34917 ok34917)
