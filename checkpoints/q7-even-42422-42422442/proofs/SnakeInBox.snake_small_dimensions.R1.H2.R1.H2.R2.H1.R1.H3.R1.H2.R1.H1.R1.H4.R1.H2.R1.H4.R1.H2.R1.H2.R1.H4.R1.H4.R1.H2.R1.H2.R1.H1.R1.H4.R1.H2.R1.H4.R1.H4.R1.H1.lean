import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s41107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975260727) (lf 8781478918390379118604) (lf 57349)) (node (lf 1279072875734892564) (lf 918841536031588368) (lf 8781587036667273412678) (lf 1279072875734892564)) (node (lf 101717107859607) (lf 963857191877132318) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691))) (node (node (lf 13355901063) (lf 3318163) (lf 8560027921910960783380) (lf 13355901063)) (node (lf 127005338443943) (lf 1144001175226966046) (lf 127005338443943) (lf 127005338443943)) (node (lf 499757) (lf 1008922874964869204) (lf 499757) (lf 499757)) (node (lf 778315) (lf 1062934734143586324) (lf 778315) (lf 778315))) (node (node (lf 1171471) (lf 3440943) (lf 96768163627040) (lf 1171471)) (node (lf 59926403964941) (lf 1008906383028650038) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912925767) (lf 9371954882630858309662) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 130853695873134) (lf 1876131) (lf 1876131))) (node (node (lf 14161207443) (lf 3359067) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 864788446912544912) (lf 6420178585559972954128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082885) (lf 9371756733043346669614) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1098953083653980168) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1597575) (lf 16577781975) (lf 96766552965134) (lf 1597575)) (node (lf 8191210140077751713934) (lf 98966986489908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772813353) (lf 819749700382408748) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804037) (lf 698140414741495816) (lf 14832804037) (lf 14832804037))) (node (node (lf 92919001325703) (lf 3244301) (lf 8781478922788425629716) (lf 92919001325703)) (node (lf 57728185999399) (lf 963862690173468712) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341871) (lf 7084324430306089467934) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 11812429856) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911367) (lf 3309881) (lf 135251742343200) (lf 96217938911367)) (node (lf 130304007577765) (lf 1144019869408149568) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 7896026211044618059816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1071964473856475204) (lf 7852630117) (lf 7852630117))) (node (node (lf 954862087049461892) (lf 3342691) (lf 1071953479478394918) (lf 954862087049461892)) (node (lf 29140480991253) (lf 7084324422609508073488) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 9371900848231422787630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040495) (lf 1044931879700856840) (lf 1040495) (lf 1040495)))) (node (node (node (lf 4630683653) (lf 16443580601) (lf 9002749776382260445198) (lf 4630683653)) (node (lf 1368227) (lf 117657945423939) (lf 1368227) (lf 1368227)) (node (lf 12953526453) (lf 1144009973065302062) (lf 12953526453) (lf 12953526453)) (node (lf 14430134423) (lf 698140415009931276) (lf 14430134423) (lf 14430134423))) (node (node (lf 7379454317793767399558) (lf 3375389) (lf 891795194289324054) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 1144008874291871788) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208975238779568160) (lf 7379508364282998194206) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8523604055) (lf 96768030367780) (lf 8523604055) (lf 8523604055))) (node (node (lf 44532435656717) (lf 3227973) (lf 1062958370958917664) (lf 44532435656717)) (node (lf 11142328842320922066958) (lf 1144026463994478659) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455598217) (lf 6715425585324827770924) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1099008061853302892) (lf 1892455) (lf 1892455))) (node (node (lf 118208171548823) (lf 3309941) (lf 891820490170613828) (lf 118208171548823)) (node (lf 103916265447589) (lf 7896017190651223769104) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879004368910) (lf 9371846808334429126708) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7449944145) (lf 6051171644292049518604) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 2617319431) (lf 140204310388927) (lf 792716007721582612) (lf 2617319431)) (node (lf 125906229502117) (lf 819744752982736926) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 900825488791502912) (lf 1548467) (lf 1548467)) (node (lf 14430052505) (lf 96767426281486) (lf 14430052505) (lf 14430052505))) (node (node (lf 5167521805) (lf 3309861) (lf 7674728322658879438870) (lf 5167521805)) (node (lf 8560118009301034123400) (lf 900827139937992756) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1728707) (lf 8265006123018195828766) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 891803996086911014) (lf 15101321425) (lf 15101321425))) (node (node (lf 792713258540826760) (lf 3359055) (lf 7305658340891777351716) (lf 792713258540826760)) (node (lf 8781442908838841073806) (lf 1144037463741677664) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893333) (lf 3539327) (lf 8560181064089500958776) (lf 10268893333)) (node (lf 34638441930791) (lf 9371864802941729341456) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 9371909859828724056118) (lf 6510223433) (lf 6510223433)) (node (lf 1675403390463279188) (lf 1071933684510359564) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 548871) (lf 69826975031351) (lf 9002947933666353479692) (lf 548871)) (node (lf 18144022421519) (lf 1008895936393117712) (lf 8707908152260916215888) (lf 18144022421519)) (node (lf 135801968418967) (lf 783718704340123688) (lf 135801968418967) (lf 135801968418967)) (node (lf 46734814781461) (lf 9371954907919625748556) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 22541129293831) (lf 3482023) (lf 792724803814735892) (lf 22541129293831)) (node (lf 127005875364007) (lf 878297596123529256) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058221) (lf 1144037460855996512) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 738675561106538518) (lf 1827037) (lf 1827037))) (node (node (lf 25840603750411) (lf 3375413) (lf 936839987327189024) (lf 25840603750411)) (node (lf 11068532865973856059428) (lf 1144014369366499382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 963880284776317062) (lf 7895981175048344272936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 891813891691561016) (lf 1892515) (lf 1892515))) (node (node (lf 5704687637) (lf 3490139) (lf 8560181053094384680996) (lf 5704687637)) (node (lf 3691421747) (lf 7379409277394614468624) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 6789140484234552836104) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1335443) (lf 140204310421687) (lf 1044913185855111182) (lf 1335443)) (node (lf 35736342749201) (lf 100065759223862) (lf 35736342749201) (lf 35736342749201)) (node (lf 1405158271937331240) (lf 954857689203769388) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 134704470204565) (lf 96767426232328) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110510650499205) (lf 3408145) (lf 7674737328758622568468) (lf 110510650499205)) (node (lf 57727112224777) (lf 1008913530189774888) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 107762541953056) (lf 761941) (lf 761941))) (node (node (lf 783713206245908618) (lf 3440955) (lf 1044936275599491104) (lf 783713206245908618)) (node (lf 130303739076749) (lf 954873085252239432) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 7896107275837910876200) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 1062958374113345606) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836371475) (lf 3309929) (lf 8560118003799113007142) (lf 47830836371475)) (node (lf 64325255864357) (lf 9371720687753653223440) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 7084369478396991160372) (lf 7449747527) (lf 7449747527)) (node (lf 140203773485231) (lf 8560117987306438590472) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074084997) (lf 1040507) (lf 1044931880103510030) (lf 11074084997)) (node (lf 29140078370853) (lf 123158389784672) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 918833290231250996) (lf 106115288604825) (lf 106115288604825)) (node (lf 14430036119) (lf 96767426265100) (lf 14430036119) (lf 14430036119))) (node (node (lf 9814001136676590682123) (lf 3490077) (lf 1107967979624333334) (lf 9814001136676590682123)) (node (lf 128104984289445) (lf 864786790463569966) (lf 128104984289445) (lf 128104984289445)) (node (lf 869299194305118384) (lf 8264952079822667284510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523603999) (lf 882795697320525860) (lf 8523603999) (lf 8523603999))) (node (node (lf 10035389081661512728584) (lf 3162439) (lf 1044949469739221024) (lf 10035389081661512728584)) (node (lf 97318524510351) (lf 1008922875703066708) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 7896017206044386557996) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 630578716770140168) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 3309943) (lf 1044943977013116998) (lf 118208171532435)) (node (lf 134702591025301) (lf 7379517363785671557136) (lf 134702591025301) (lf 134702591025301)) (node (lf 663629) (lf 9371900851529957670964) (lf 663629) (lf 663629)) (node (lf 893009) (lf 792714907673067532) (lf 893009) (lf 893009)))) (node (node (node (lf 4764852231) (lf 140203706269886) (lf 828743699054985236) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 864777994370547742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564843) (lf 1008911879848591424) (lf 1564843) (lf 1564843)) (node (lf 1745097) (lf 936826796073680910) (lf 1745097) (lf 1745097))) (node (node (lf 81000834017446539126980612) (lf 3260711) (lf 9076861016248450646038) (lf 81000834017446539126980612)) (node (lf 3020251147) (lf 963869282075697204) (lf 3020251147) (lf 3020251147)) (node (lf 97926090784102505085681668) (lf 7896107270340352737310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 1071947981182058534) (lf 942181) (lf 942181))) (node (node (lf 936845489248256136) (lf 3490127) (lf 882802294994272292) (lf 936845489248256136)) (node (lf 97318524526761) (lf 783709907710230544) (lf 97318524526761) (lf 97318524526761)) (node (lf 42336231399437) (lf 7822338316140471222316) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 675614713043927048) (lf 1908841) (lf 1908841))) (node (node (lf 101715094446217) (lf 734173610343907344) (lf 8560226100085774745656) (lf 101715094446217)) (node (lf 65424633258023) (lf 8265105194513416765456) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085556937) (lf 8265042170506912530496) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007283) (lf 7674584201973245181964) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1106053) (lf 13798700558169410289718) (lf 792714907807285262) (lf 1106053)) (node (lf 10551960982613844549646) (lf 1144021517400522768) (lf 9076861061328427384936) (lf 10551960982613844549646)) (node (lf 7010591510958326464662) (lf 900812294651969576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 85221547401228) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9740205138888510980100) (lf 3211529) (lf 828759098391986196) (lf 9740205138888510980100)) (node (lf 8486285992611741450374) (lf 819747494782369827) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592311) (lf 7084306415907579953182) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 891797948437413910) (lf 1827027) (lf 1827027))) (node (node (lf 3154370575) (lf 3506485) (lf 101166881374240) (lf 3154370575)) (node (lf 97318390292645) (lf 954870336271843392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1062950677531951160) (lf 1990851) (lf 1990851))) (node (node (lf 117110136283283) (lf 3408225) (lf 8781587017975575740452) (lf 117110136283283)) (node (lf 12148170899) (lf 9371657637358869921808) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 7896071250339426730030) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 6789149491433807593480) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 872488965) (lf 9372058511608756486326) (lf 792723703900438542) (lf 872488965)) (node (lf 6509830161) (lf 107215269855296) (lf 6509830161) (lf 6509830161)) (node (lf 106115288719529) (lf 810743600639279150) (lf 106115288719529) (lf 106115288719529)) (node (lf 52232641372183) (lf 936833943771676680) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 92919001391241) (lf 3424531) (lf 8781587009179482718228) (lf 92919001391241)) (node (lf 97318121824421) (lf 878307491996762156) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325175) (lf 7379481342685233922078) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 127553751547936) (lf 1810645) (lf 1810645))) (node (node (lf 9346855575561) (lf 3350935) (lf 891820483057057824) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 1008916280780783688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 7896161319033439420456) (lf 14027399367) (lf 14027399367)) (node (lf 15638241477) (lf 1062963871671484496) (lf 15638241477) (lf 15638241477))) (node (node (lf 10256632915856606773254) (lf 3408241) (lf 8781587019075087368230) (lf 10256632915856606773254)) (node (lf 93091568025198314593337380) (lf 7527055287578597376016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 9371765743541136310324) (lf 5033746447) (lf 5033746447)) (node (lf 131407344877742) (lf 7674737322161552801800) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13221601413) (lf 16376496316) (lf 7674674275065304383502) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 756694358199435294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7084382990303170461848) (lf 1144013271600185396) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9076798001593970114710) (lf 891797947766325260) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624270987) (lf 3440927) (lf 792724803948953622) (lf 13624270987)) (node (lf 101716705222793) (lf 1008901984982138926) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115490054320) (lf 7527091324072197799966) (lf 106115490054320) (lf 106115490054320)) (node (lf 17114587351) (lf 936838890701586468) (lf 17114587351) (lf 17114587351))) (node (node (lf 114908697059469) (lf 3342663) (lf 1071984262045827104) (lf 114908697059469)) (node (lf 131403519221927) (lf 1144030862041055299) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 7527091331768779194412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 792711608869699592) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 1071971072335528016) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 7822284257551779889168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 8265006136212335362102) (lf 5436416017) (lf 5436416017)) (node (lf 111830139851395719213236274) (lf 7674512144379207122956) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 9597689991) (lf 794689) (lf 1044916484389994516) (lf 9597689991)) (node (lf 30239724216359) (lf 918823944785068062) (lf 30239724216359) (lf 30239724216359)) (node (lf 1400987) (lf 963880281621315656) (lf 1400987) (lf 1400987)) (node (lf 15101141145) (lf 85222083526676) (lf 15101141145) (lf 15101141145))) (node (node (lf 112709673787525) (lf 3375405) (lf 882795691481792544) (lf 112709673787525)) (node (lf 11611234443) (lf 1008913530995081268) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 7896125284738862252062) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 101166881923128) (lf 843843) (lf 843843))) (node (node (lf 3422724115) (lf 3424597) (lf 1062946280089419812) (lf 3422724115)) (node (lf 97318524493969) (lf 900803498022076432) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132727140365) (lf 7896161321232462676012) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282128667113555558440) (lf 96766150311944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 828746454143238280) (lf 878297594512916496) (lf 9076861034940148318264) (lf 828746454143238280)) (node (lf 93696104730989123407855654) (lf 774706007527227422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 8265060184905422045248) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007253) (lf 828759097855115276) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1597573) (lf 16577880247) (lf 792716007318929422) (lf 1597573)) (node (lf 855771350710796430) (lf 92369916723240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653869361651826838) (lf 1008898685709058088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726246480931749908) (lf 135250333098102) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 9740205152083120300036) (lf 3326217) (lf 1107982275289464852) (lf 9740205152083120300036)) (node (lf 31338833174565) (lf 900827139132686376) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309039) (lf 8264898036627138740254) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 1098963531296833558) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365063) (lf 3473719) (lf 127555160834080) (lf 87420906365063)) (node (lf 130303739125925) (lf 1008911876090232867) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 9371756729744811786280) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 810731505810817156) (lf 3162467) (lf 9076861023945032040484) (lf 810731505810817156)) (node (lf 8929043885775664726162) (lf 7527028265980833103888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 9371846805035894243374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 828759097586679816) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1409392645) (lf 2023657) (lf 7674584203072756809742) (lf 1409392645)) (node (lf 319523) (lf 116559172534356) (lf 319523) (lf 319523)) (node (lf 12416639145) (lf 918829991696367662) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856248672278) (lf 1098963530357309448) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 6198790635083801870468) (lf 3211543) (lf 738672804677025814) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 963864884029186092) (lf 101716705222823) (lf 101716705222823)) (node (lf 1581121) (lf 8264925058224903012382) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 134150821412896) (lf 794719) (lf 794719))) (node (node (lf 44531361898505) (lf 3473729) (lf 1098986069003108384) (lf 44531361898505)) (node (lf 25841409253391) (lf 1008918477656555596) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 9371954888128416448552) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 1062977065811017832) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301523) (lf 3539315) (lf 1044936280431722552) (lf 87421443301523)) (node (lf 101716973740197) (lf 9371729694952907980816) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 9371810779537410097204) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449976937) (lf 9002947931467330224136) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 8781587005880947834894) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 783715955963707422) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 954863186761908278) (lf 417835) (lf 417835)) (node (lf 15101255881) (lf 1062934733606715404) (lf 15101255881) (lf 15101255881))) (node (node (lf 42332338626571) (lf 3178789) (lf 1107982275423682582) (lf 42332338626571)) (node (lf 6789194545579406164104) (lf 1144021519413788718) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 680003) (lf 7379562407478526738462) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1071946879522947108) (lf 1843297) (lf 1843297))) (node (node (lf 97316510998665) (lf 3440973) (lf 1108016358136594464) (lf 97316510998665)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 614411) (lf 9371765739143089799212) (lf 614411) (lf 614411)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 3408255) (lf 7674728341350577111096) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 7527172381168909221904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 7822338321638029361206) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 96766418747404) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 6125057704176870785044) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 1008895937332641822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 963882480644571212) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 828747553519894548) (lf 778333) (lf 778333))) (node (node (lf 7527046280383705464964) (lf 3506477) (lf 1062939679260966944) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 864791188510081078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 114361021456464) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3408215) (lf 7305739405685070168100) (lf 10134659219)) (node (lf 106114751766673) (lf 1008889889079164944) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344237589254090412032012) (lf 9371909854331165917228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 936823494652723208) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214764557) (lf 878307490117713936) (lf 8781587035567761784900) (lf 2214764557)) (node (lf 101717107957927) (lf 864778000074801182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 8265105220901695832128) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 1071953477733564428) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155653) (lf 65428660084791) (lf 9076626823570268815372) (lf 155653)) (node (lf 1279072875734892556) (lf 954852740864573456) (lf 9002947965552190685254) (lf 1279072875734892556)) (node (lf 135802102669479) (lf 1008893188150919198) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443))) (node (node (lf 13356032135) (lf 3326211) (lf 8707601874500905631764) (lf 13356032135)) (node (lf 127005875314855) (lf 1144021518340046878) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559221) (lf 1144030863786229844) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 1071938083429924884) (lf 680011) (lf 680011))) (node (node (lf 25840603766799) (lf 3457327) (lf 828753594659684384) (lf 25840603766799)) (node (lf 33538124849165) (lf 1008906378532118582) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839052807) (lf 6715389554328785485864) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 134152231018612) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7674728330355460833316) (lf 7748434236364146507923)) (node (lf 864788446912512144) (lf 6641539514444890226704) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323595) (lf 7084369475098456277038) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1107960283042938888) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1204363) (lf 16577781943) (lf 828740400520101902) (lf 1204363)) (node (lf 2214846481) (lf 98966247596084) (lf 2214846481) (lf 2214846481)) (node (lf 35737953558569) (lf 864785696656195628) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416773) (lf 85221278220296) (lf 16443416773) (lf 16443416773))) (node (node (lf 110511187370119) (lf 3260685) (lf 9002839851673342902292) (lf 110511187370119)) (node (lf 57727112241161) (lf 1008898681950502947) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341855) (lf 7379472335485979164702) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 11812167712) (lf 6510321741) (lf 6510321741))) (node (node (lf 6420178585566483398790) (lf 3326265) (lf 882806686598234144) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 1144019866924638272) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1107993270875504708) (lf 7315693637) (lf 7315693637))) (node (node (lf 954862087250813060) (lf 3178857) (lf 1107982276497424422) (lf 954862087250813060)) (node (lf 64324987412517) (lf 7822194185559232315408) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436432455) (lf 8265105211006091182126) (lf 5436432455) (lf 5436432455)) (node (lf 8523735087) (lf 7231952413996934955016) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 4630814725) (lf 2007225) (lf 792724803412082702) (lf 4630814725)) (node (lf 1400995) (lf 117660831645782) (lf 1400995) (lf 1400995)) (node (lf 101716973658265) (lf 819754098428919860) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038151) (lf 85221546655756) (lf 14967038151) (lf 14967038151))) (node (node (lf 7379454317793767399556) (lf 3391773) (lf 1044917583901622294) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 819750800632234030) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 7527082316872943042590) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054815) (lf 96768030105636) (lf 6376054815) (lf 6376054815))) (node (node (lf 44532435656713) (lf 3260741) (lf 1071965570347876384) (lf 44532435656713)) (node (lf 11142328850567594852366) (lf 1144026468625399884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012101) (lf 7084360466799689891884) (lf 15638012101) (lf 15638012101)) (node (lf 7449944167) (lf 1108015261108060268) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834823) (lf 3162487) (lf 936856486444400708) (lf 100615582834823)) (node (lf 103916265447573) (lf 8264952072126085890064) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 8265060178308352278580) (lf 1712209) (lf 1712209)) (node (lf 909393) (lf 8781289767206029213708) (lf 909393) (lf 909393)))) (node (node (node (lf 4764803079) (lf 140204243271902) (lf 738671705165398036) (lf 4764803079)) (node (lf 125905692565637) (lf 819741998096760862) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548459) (lf 918839887301017664) (lf 1548459) (lf 1548459)) (node (lf 1761433) (lf 828747553117241358) (lf 1761433) (lf 1761433))) (node (node (lf 42334217707533) (lf 3326245) (lf 7674737329858134196246) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 954862087988478004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 936839992360697894) (lf 15101305041) (lf 15101305041))) (node (node (lf 936828446616682632) (lf 3408207) (lf 7674593222366639472676) (lf 936828446616682632)) (node (lf 8781505959783715651726) (lf 711652313672171536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388921925) (lf 9371810775139363586092) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 7674512142180183867400) (lf 16577781959) (lf 16577781959))) (node (node (lf 101715094462601) (lf 89620399390736) (lf 8781541992974418231352) (lf 101715094462601)) (node (lf 31339772698647) (lf 7896161305839299887120) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750363153) (lf 9371954895824997842998) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675403390463279156) (lf 1107962482066194444) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 155659) (lf 13798732086116386390102) (lf 9076734909961325903884) (lf 155659)) (node (lf 10551816850933027094542) (lf 1008885487811190800) (lf 8781695128555888640080) (lf 10551816850933027094542)) (node (lf 105015642742935) (lf 810740302104395816) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158293) (lf 9371909876321398472788) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 40133315338247) (lf 3514795) (lf 8560036929110215540756) (lf 40133315338247)) (node (lf 127005875298439) (lf 810740295393411107) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548469) (lf 6420223629252828135454) (lf 1548469) (lf 1548469)) (node (lf 1810643) (lf 747682760361295894) (lf 1810643) (lf 1810643))) (node (node (lf 2080497675) (lf 3391797) (lf 1044926379994693664) (lf 2080497675)) (node (lf 11068532857727317475340) (lf 900827140743299136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035937878814244998) (lf 8264916056523206393896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 936849887965347896) (lf 1990891) (lf 1990891))) (node (node (lf 10182981059645083369476) (lf 3539291) (lf 8781541981979301953572) (lf 10182981059645083369476)) (node (lf 3557187603) (lf 7822131135164449013776) (lf 3557187603) (lf 3557187603)) (node (lf 121510062301381) (lf 9371765740242601426990) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 7674584199774221926408) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597587) (lf 140204310323415) (lf 1071934784021987342) (lf 1597587)) (node (lf 53328528793617) (lf 107214598766646) (lf 53328528793617) (lf 53328528793617)) (node (lf 1405158271937314856) (lf 963864888458526764) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9003002017000365523092) (lf 828747552714588168) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 92919001325701) (lf 3457297) (lf 8560181044298291658772) (lf 92919001325701)) (node (lf 57728185999369) (lf 1144006675268616232) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114341567) (lf 9371720695450234617886) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 108862053597216) (lf 761933) (lf 761933))) (node (node (lf 783713206245908614) (lf 3473723) (lf 1071957873766367264) (lf 783713206245908614)) (node (lf 6936768500368374268044) (lf 963880277192015939) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 8265042157312772997160) (lf 13490512069) (lf 13490512069)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832446984211) (lf 3342697) (lf 8707691956389057855526) (lf 47832446984211)) (node (lf 64325255864341) (lf 6715398548333900709904) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 7822239241346715402292) (lf 5436399631) (lf 5436399631)) (node (lf 140203773452463) (lf 8781478916191355863048) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221568645) (lf 1007731) (lf 1071953477867782158) (lf 13221568645)) (node (lf 55528894341157) (lf 139648916717694) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526441) (lf 954862087250280500) (lf 12953526441) (lf 12953526441)) (node (lf 16577650839) (lf 96766419492876) (lf 16577650839) (lf 16577650839))) (node (node (lf 9597722763) (lf 3522845) (lf 792723704437309462) (lf 9597722763)) (node (lf 101716168319113) (lf 900827139535339566) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115624304824) (lf 9371756724247253647390) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431))) (node (node (lf 10035389081661512712200) (lf 3211591) (lf 1071971067906097184) (lf 10035389081661512712200)) (node (lf 131403519221931) (lf 1008922871206674499) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399305) (lf 8264952087519248678956) (lf 14027399305) (lf 14027399305)) (node (lf 7449927751) (lf 792710509358055432) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 3342711) (lf 1071965574777389126) (lf 100615985488007)) (node (lf 103915996881045) (lf 7527091316375616405520) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 9371909858729212428340) (lf 5436448785) (lf 5436448785)) (node (lf 860241) (lf 6789068428839538032652) (lf 860241) (lf 860241)))) (node (node (node (lf 2617434119) (lf 1148553160883421374) (lf 882786895388737556) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 878307491057238046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564827) (lf 1144019868669952064) (lf 1564827) (lf 1564827)) (node (lf 14295834777) (lf 1044920335231418382) (lf 14295834777) (lf 14295834777))) (node (node (lf 95117487743115) (lf 3309863) (lf 747687700647411744) (lf 95117487743115)) (node (lf 7181017131) (lf 963877534721294388) (lf 7181017131) (lf 7181017131)) (node (lf 97926681079912863791333380) (lf 8265042151815214858270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 1098969578946330662) (lf 827459) (lf 827459))) (node (node (lf 936845489248239752) (lf 3539279) (lf 891809494249029668) (lf 936845489248239752)) (node (lf 106114751783085) (lf 810731505474502672) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710733) (lf 7896125292435443646508) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274569) (lf 8781325793804024987656) (lf 7047274569) (lf 7047274569))) (node (node (lf 10268876937) (lf 878288798419763216) (lf 8781587028970692018232) (lf 10268876937)) (node (lf 65424633258007) (lf 9371909838938003128336) (lf 65424633258007) (lf 65424633258007)) (node (lf 114912724066449) (lf 9371846814931498893376) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662517) (lf 8560027917512914272268) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138821) (lf 13798732086115580952630) (lf 8781316789903305113614) (lf 1138821)) (node (lf 10551960982613777367054) (lf 89620802109470) (lf 9076870070726705397868) (lf 10551960982613777367054)) (node (lf 9076653869361651925158) (lf 918826693161484328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879364) (lf 11812429947) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 891809493175287828) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 864783498371137576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592303) (lf 7379454321087469649950) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019))) (node (node (lf 81604190059559036492267526) (lf 3522869) (lf 107763951239200) (lf 81604190059559036492267526)) (node (lf 97318390292621) (lf 963875884313002048) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 7822230227550390878248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 1071957876786708536) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190661) (lf 3473761) (lf 9002947946860493013028) (lf 99516071190661)) (node (lf 16308936883) (lf 6346436645261274316816) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 7674593206973476683784) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1409359877) (lf 16577896681) (lf 6789140487533087719438) (lf 1409359877)) (node (lf 6510092321) (lf 109962102767688) (lf 6510092321) (lf 6510092321)) (node (lf 106115288719513) (lf 819750799894036526) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187435657) (lf 3195157) (lf 8781713109969049321492) (lf 110511187435657)) (node (lf 101716168335525) (lf 900827139401121836) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 7527055295275178770462) (lf 12819226783) (lf 12819226783)) (node (lf 1810637) (lf 129752774836256) (lf 1810637) (lf 1810637))) (node (node (lf 18143082831885) (lf 3375425) (lf 936856480001851424) (lf 18143082831885)) (node (lf 8707709974640019669132) (lf 1144024264971190339) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 9371900844932887904296) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1071971070926241872) (lf 15638241445) (lf 15638241445))) (node (node (lf 10256777031044682629126) (lf 3457393) (lf 9076861025044543668262) (lf 10256777031044682629126)) (node (lf 93091568025198314593337364) (lf 7822203192758487072784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6375923727) (lf 7527136372163099492404) (lf 6375923727) (lf 6375923727)) (node (lf 139654017663150) (lf 8781541966586139164680) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 11074183301) (lf 16376365244) (lf 8781478919489890746382) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 756691603313459230) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499755) (lf 864791194214334518) (lf 499755) (lf 499755)) (node (lf 15101255893) (lf 936833944040112140) (lf 15101255893) (lf 15101255893))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 828759098526203926) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 1008901980485607470) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 7896026205547059920926) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111))) (node (node (lf 97316511015049) (lf 3457353) (lf 1099005860212703264) (lf 97316511015049)) (node (lf 105015240155279) (lf 1008923975214694486) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8781289765007005958152) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 1062977067220303976) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 7896071233846752313360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 9371810780636921724982) (lf 794705) (lf 794705)) (node (lf 16577896691) (lf 8781316788803793485836) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 1071938082556870676) (lf 10134560903)) (node (lf 56628540203047) (lf 954852741804097566) (lf 56628540203047) (lf 56628540203047)) (node (lf 855787295240175770) (lf 1008916277895102536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843353) (lf 81372115107860) (lf 1843353) (lf 1843353))) (node (node (lf 112711552868493) (lf 3391789) (lf 891802890870751264) (lf 112711552868493)) (node (lf 15772000427) (lf 1144013272338382900) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 8265060166213724373022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843811) (lf 107763951951940) (lf 843811) (lf 843811))) (node (node (lf 5570207763) (lf 3490133) (lf 1071953479344177188) (lf 5570207763)) (node (lf 106114751783057) (lf 918817896531591184) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 828737101985218568) (lf 15638257833) (lf 15638257833))) (node (node (lf 1302683) (lf 810737552788455440) (lf 7674737355146901635140) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 783713206781984798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912656949392) (lf 9371864829330008408128) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007221) (lf 936845488912203788) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1138823) (lf 17114783975) (lf 8559964868217642598414) (lf 1138823)) (node (lf 999886538786652302) (lf 107213659242536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 1144006674530418728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509764628) (lf 698134917183275016) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 84122371432583) (lf 3391755) (lf 7231952420594004721684) (lf 84122371432583)) (node (lf 22542605918217) (lf 918826693899681832) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309023) (lf 9371702681051725103134) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1107970730551590934) (lf 1663131) (lf 1663131))) (node (node (lf 96216999387271) (lf 3178809) (lf 129754184122400) (lf 96216999387271)) (node (lf 130303739125901) (lf 1008911880586788928) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 7379517376979811090472) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349))) (node (node (lf 954846693886673028) (lf 3195235) (lf 828759099599945766) (lf 954846693886673028)) (node (lf 1482805) (lf 7822176171160722800656) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 7822338317239982850094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 882802293115224072) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2483134469) (lf 16577798329) (lf 8560027918612425900046) (lf 2483134469)) (node (lf 352291) (lf 116558433779779) (lf 352291) (lf 352291)) (node (lf 12416639129) (lf 954858788715397166) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248573974) (lf 1107970729612066824) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 7379382255801213173892) (lf 3277079) (lf 747680004065984534) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 1008900885470511148) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362592313) (lf 9371729702649489375262) (lf 4362592313) (lf 4362592313)) (node (lf 8523620447) (lf 135250333057056) (lf 8523620447) (lf 8523620447))) (node (node (lf 44532435656719) (lf 3547567) (lf 1107993268392067104) (lf 44532435656719)) (node (lf 34637770711055) (lf 1008918473160097859) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 7084333445201925619756) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1071984265065775208) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 3178869) (lf 1062950678941237304) (lf 100615582834835)) (node (lf 101716973740181) (lf 7084360451406527102992) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920481182422974478) (lf 7822320306140008218676) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 909421) (lf 8781695088973470040072) (lf 909421) (lf 909421)))) (node (node (node (lf 1105927) (lf 8523800687) (lf 8781695092272004923406) (lf 1105927)) (node (lf 99517145063557) (lf 878297595452440606) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007659) (lf 963870386016665654) (lf 1007659) (lf 1007659)) (node (lf 1843415) (lf 1107970729880502284) (lf 1843415) (lf 1843415))) (node (node (lf 3020005387) (lf 3195173) (lf 7231952421693516349462) (lf 3020005387)) (node (lf 8560118009301034123428) (lf 878301994975412276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 7527136360068471586846) (lf 1614019) (lf 1614019)) (node (lf 6510321697) (lf 1107975678689460260) (lf 6510321697) (lf 6510321697))) (node (node (lf 114908697043081) (lf 3457357) (lf 1108019656671526944) (lf 114908697043081)) (node (lf 131404458745999) (lf 1144037459110920227) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 7527136367765052981292) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 792714907404632072) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 8560172056890246201400) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 8265042144118633463824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 8265060179407863906358) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 828739301008474124) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 792723704303091732) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 1008893184392585246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 532541) (lf 1008918476918358092) (lf 532541) (lf 532541)) (node (lf 761931) (lf 882790749048438804) (lf 761931) (lf 761931))) (node (node (lf 918828891648401546) (lf 3522861) (lf 1071946878649925664) (lf 918828891648401546)) (node (lf 1417261) (lf 918834390481076278) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 9371900839435329765406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 127555161251944) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3424599) (lf 7674674287159932289060) (lf 12013707411)) (node (lf 106114751733905) (lf 1143997877900525584) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827885064449117683724) (lf 9371954890327439704108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1044909887320227848) (lf 1925227) (lf 1925227))) (node (node (lf 4093812749) (lf 900809545336029200) (lf 9003074065242245660740) (lf 4093812749)) (node (lf 101717107957911) (lf 900806797093830686) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 9371909865326282195008) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 1098975075497836556) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 90119) (lf 69826975162455) (lf 7674737324360576057356) (lf 90119)) (node (lf 1279072875734794252) (lf 954870333050617872) (lf 8781695123058330501190) (lf 1279072875734794252)) (node (lf 135802102669463) (lf 1144001176972279838) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 8265105227498765598796) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8781388850795878055956) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 774711505823563816) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559213) (lf 1008923974476496982) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 85222217744406) (lf 1007691) (lf 1007691))) (node (node (lf 2080514063) (lf 3506479) (lf 882796790993436704) (lf 2080514063)) (node (lf 59926403915789) (lf 1008913531129298998) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 7527046293573482151976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 135251742646390) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3440987) (lf 8560172045895129923620) (lf 1220629)) (node (lf 864788446778294416) (lf 6715326490739862650896) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912724082829) (lf 7379517380278345973806) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1335435) (lf 16577650871) (lf 891790796242812942) (lf 1335435)) (node (lf 4362346527) (lf 107214464548916) (lf 4362346527) (lf 4362346527)) (node (lf 35737953542185) (lf 900814493675225132) (lf 35737953542185) (lf 35737953542185)) (node (lf 14295802005) (lf 738675560167014408) (lf 14295802005) (lf 14295802005))) (node (node (lf 84122371432581) (lf 3162383) (lf 9076626827968315326484) (lf 84122371432581)) (node (lf 31338833158153) (lf 1008898686447255592) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 101165472088096) (lf 794717) (lf 794717))) (node (node (lf 711647915559436422) (lf 3359035) (lf 891813885987192864) (lf 711647915559436422)) (node (lf 130304007577741) (lf 1144021520621748288) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 936857584546742342) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 3211625) (lf 7305739406784581795878) (lf 1237015)) (node (lf 33538930286629) (lf 7895981161854204739600) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436432399) (lf 9371909855430677545006) (lf 5436432399) (lf 5436432399)) (node (lf 909359) (lf 7305739390291907379208) (lf 909359) (lf 909359)))) (node (node (node (lf 9463472261) (lf 1908921) (lf 828759097989333006) (lf 9463472261)) (node (lf 1466531) (lf 123156242301024) (lf 1466531) (lf 1466531)) (node (lf 12416622761) (lf 864790094702706740) (lf 12416622761) (lf 12416622761)) (node (lf 14967038103) (lf 738675560435449868) (lf 14967038103) (lf 14967038103))) (node (node (lf 1138699) (lf 3440925) (lf 1071939182068498454) (lf 1138699)) (node (lf 101716705222821) (lf 878301994572759086) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171377) (lf 7822230222052832739358) (lf 106115557171377) (lf 106115557171377)) (node (lf 1040479) (lf 828752501791981604) (lf 1040479) (lf 1040479))) (node (node (lf 10035172900632860393480) (lf 3293509) (lf 1098987168514752544) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 963886874261880899) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490495625) (lf 7527082324569524437036) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 1108015258960576620) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782161559) (lf 3252619) (lf 1044942877501489220) (lf 118209782161559)) (node (lf 101716973625493) (lf 9371756716550672252944) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 7896161325630509187124) (lf 5436448841) (lf 5436448841)) (node (lf 893033) (lf 666609712812425228) (lf 893033) (lf 893033)))) (node (node (node (lf 1543626759) (lf 140204243271870) (lf 747678904554356756) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 878301993499017246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548443) (lf 954868684320047168) (lf 1548443) (lf 1548443)) (node (lf 1843413) (lf 891797947900542990) (lf 1843413) (lf 1843413))) (node (node (lf 3020005381) (lf 3162407) (lf 8781541974282720559126) (lf 3020005381)) (node (lf 1400875) (lf 954870335466537012) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 7527172388865490616350) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 1044926383417786406) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7674638247921714299016) (lf 3440975) (lf 8560036937906308562980) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 756688309945958416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921869) (lf 7527172396562072010796) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 8559955857719852957704) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893321) (lf 83572547936272) (lf 9002902921859335503928) (lf 10268893321)) (node (lf 65424767508519) (lf 8265096187314162008080) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 7527172407557188288576) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 792723703766220812) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 548875) (lf 13798732086116386390070) (lf 9076861010750892507148) (lf 548875)) (node (lf 10551960966121102950414) (lf 1008913528579162128) (lf 8781713142954398154832) (lf 10551960966121102950414)) (node (lf 135802505322663) (lf 819747501359153192) (lf 135802505322663) (lf 135802505322663)) (node (lf 51132995510293) (lf 9371954912317672259668) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 40134926016521) (lf 3547567) (lf 8707610881700160389140) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 810740302842593320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548461) (lf 6641584558137745408030) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 96767426347030) (lf 1810635) (lf 1810635))) (node (node (lf 3154239499) (lf 3424565) (lf 1071947978161569824) (lf 3154239499)) (node (lf 11068532865973856059404) (lf 918839888039215168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 7379481348182792060968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 936849885817864248) (lf 1925315) (lf 1925315))) (node (node (lf 99516071190675) (lf 3318163) (lf 8560226089090658467876) (lf 99516071190675)) (node (lf 7717953587) (lf 7895918111459421437968) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 7527136368864564609070) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 8560027915313891016712) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 7158066364012550996100) (lf 140204310323383) (lf 1107963581577822222) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 105564056256576) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974297) (lf 1008900884732313644) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367))) (node (node (lf 110511187370117) (lf 3490065) (lf 8781541973183208931348) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 783720904101576748) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12819292335) (lf 6715398556030482104350) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 108859906113568) (lf 15101305037) (lf 15101305037))) (node (node (lf 783713206178758790) (lf 3506491) (lf 1098979471933243424) (lf 783713206178758790)) (node (lf 8707709976289488486564) (lf 963880284506996808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7822338313941447966760) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650327047) (lf 3285391) (lf 8781478932684030279718) (lf 30238650327047)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376005647) (lf 7896026217641687826484) (lf 6376005647) (lf 6376005647)) (node (lf 139654017663206) (lf 9002839845076273135624) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 10000375941) (lf 16443613405) (lf 1098975075632054286) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 139648178307139) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526425) (lf 963869286505037876) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164759) (lf 828747552983023628) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13624254603) (lf 3359007) (lf 7305649325995941199894) (lf 13624254603)) (node (lf 128105521160357) (lf 918829992434565166) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115624304816) (lf 7084369466302363254814) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114603743) (lf 891802894427799588) (lf 17114603743) (lf 17114603743))) (node (node (lf 79724190736521) (lf 3260743) (lf 1098992666072973344) (lf 79724190736521)) (node (lf 105015240155303) (lf 1008922877850550356) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 9371756731943835041836) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 8781280757807751200776) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 3449251) (lf 1044949474571255888) (lf 118208171532423)) (node (lf 134702859460773) (lf 8264961079325340647440) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 9371954894725486215220) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 7231790286609372577804) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4764917767) (lf 1040481) (lf 891794094777696276) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 900809546275553310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 918844285347528776) (lf 1466539) (lf 1466539)) (node (lf 1745049) (lf 1062934733740933134) (lf 1745049) (lf 1745049))) (node (node (lf 112709673787531) (lf 3326247) (lf 96768029392928) (lf 112709673787531)) (node (lf 3154468875) (lf 1008905283517022260) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 1107976778201088038) (lf 827427) (lf 827427))) (node (node (lf 1204243) (lf 3375445) (lf 936845490522816548) (lf 1204243)) (node (lf 97318524526737) (lf 819738704729260048) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162629) (lf 8265060173910305767468) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258153) (lf 738665108095631368) (lf 7047258153) (lf 7047258153))) (node (node (lf 12416393365) (lf 756694357259911184) (lf 8781695115361749106744) (lf 12416393365)) (node (lf 65424633159703) (lf 9371954874934276915216) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556881) (lf 7822338327135587500096) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 8707601870102859120652) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204357) (lf 17114783987) (lf 675618011578810382) (lf 1204357)) (node (lf 105014031999119) (lf 86871619690526) (lf 9076897092324469669996) (lf 105014031999119)) (node (lf 9076653869361651925142) (lf 954855490180513832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200348022960848916) (lf 129752774959212) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 9740205152082650513412) (lf 3260681) (lf 1044931880506163220) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 900812295390167080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592287) (lf 7527028273677414498334) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1062934734277804054) (lf 1826971) (lf 1826971))) (node (node (lf 87420906365067) (lf 3359031) (lf 108863462883360) (lf 87420906365067)) (node (lf 130304007577771) (lf 963875879145463872) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 7896017203845363302440) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1071957874639224888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235077) (lf 3514795) (lf 9076734923155465437220) (lf 117108257235077)) (node (lf 12282388627) (lf 6420223621556246741008) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 9371810776238875213870) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8560036922513145774088) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483101701) (lf 2023669) (lf 7231862345302922264590) (lf 2483101701)) (node (lf 53330676293649) (lf 109964250251336) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953526455) (lf 864786796167823406) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 1062934733338279944) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 110512261177481) (lf 3277077) (lf 9076861015148939018260) (lf 110512261177481)) (node (lf 92919941079177) (lf 918828892922937388) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 7822203200455068467230) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 130852286480416) (lf 1826911) (lf 1826911))) (node (node (lf 44531361898509) (lf 3408193) (lf 1044942872669356064) (lf 44531361898509)) (node (lf 8707709976289488437388) (lf 954875282128011340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 8265105207707556298792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1098992668690514000) (lf 16443613413) (lf 16443613413))) (node (node (lf 10256777044238822162438) (lf 3482023) (lf 882806693846089784) (lf 10256777044238822162438)) (node (lf 93091568025196665124454420) (lf 7895990169053459496976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449665551) (lf 7896071253637961613364) (lf 7449665551) (lf 7449665551)) (node (lf 139654017630382) (lf 8560226073697495678984) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 13221666949) (lf 15839494332) (lf 7674737325460087685134) (lf 13221666949)) (node (lf 99517413531813) (lf 878294296917508126) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 900819991233364022) (lf 516147) (lf 516147)) (node (lf 1761493) (lf 936825696562053132) (lf 1761493) (lf 1761493))) (node (node (lf 1155085) (lf 3490079) (lf 1044931880640380950) (lf 1155085)) (node (lf 128104984289417) (lf 1008913530592428078) (lf 128104984289417) (lf 128104984289417)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1062939682415673380) (lf 17114587295) (lf 17114587295))) (node (node (lf 114908697059465) (lf 3375437) (lf 1108013059601661984) (lf 114908697059465)) (node (lf 131403519221903) (lf 1008923970718318659) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 7896026213243641315372) (lf 630859) (lf 630859)) (node (lf 16040927463) (lf 666607513789169672) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 3359103) (lf 1108015262517346412) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 8265006115321614434320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 8265042165009354391606) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 6789077436038792790028) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1098959680723746836) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 954870333990141982) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 1144024266716463176) (lf 1548349) (lf 1548349)) (node (lf 1646745) (lf 96767426330644) (lf 1646745) (lf 1646745))) (node (node (lf 774698310208405636) (lf 3440941) (lf 936838887815544864) (lf 774698310208405636)) (node (lf 11745452171) (lf 1144013269854871604) (lf 11745452171) (lf 11745452171)) (node (lf 7822338331541218279556) (lf 9371864810638310735902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 108863463579718) (lf 942147) (lf 942147))) (node (node (lf 3422740499) (lf 3539285) (lf 1098975077108449316) (lf 3422740499)) (node (lf 106114751766697) (lf 954846693550620688) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 882780298318970888) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269907) (lf 878301992559493136) (lf 8781541999571487998020) (lf 1269907)) (node (lf 93696104703966975552176150) (lf 810734804546256926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734800) (lf 8265096213702441074752) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443547829) (lf 1044931879969292300) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1204359) (lf 17114783959) (lf 738668406630514702) (lf 1204359)) (node (lf 999903581552459926) (lf 94568939978796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1515577) (lf 783720903363379244) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 698136016694919176) (lf 14295916741) (lf 14295916741))) (node (node (lf 92918464454791) (lf 3178765) (lf 7305739396888977145876) (lf 92918464454791)) (node (lf 57727112241189) (lf 918841537642201128) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341879) (lf 6641602572536254922782) (lf 8523341879) (lf 8523341879)) (node (lf 999920077649821850) (lf 90170355646496) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96217938927759) (lf 3211577) (lf 130853695766560) (lf 96217938927759)) (node (lf 103915728511141) (lf 1008911876090257472) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 7527091329569755938856) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 954862087250813074) (lf 3260771) (lf 936845490657034278) (lf 954862087250813074)) (node (lf 31339638579237) (lf 7895963147455695224848) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 891809492369981448) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630618117) (lf 2023609) (lf 8707601871202370748430) (lf 4630618117)) (node (lf 417827) (lf 116561320018004) (lf 417827) (lf 417827)) (node (lf 106115288703145) (lf 963865987970154542) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038389123694614) (lf 698136016963354636) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7379454313395251101828) (lf 3293463) (lf 96767089836054) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 1008900880973979692) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592289) (lf 6715425577628246376478) (lf 4362592289) (lf 4362592289)) (node (lf 6510338079) (lf 135248185573408) (lf 6510338079) (lf 6510338079))) (node (node (lf 18143082815497) (lf 3178821) (lf 936857579513495584) (lf 18143082815497)) (node (lf 61026049777679) (lf 1008918479804039244) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 8264925065921484406828) (lf 14027399365) (lf 14027399365)) (node (lf 16443547813) (lf 1108013062084804712) (lf 16443547813) (lf 16443547813))) (node (node (lf 87421443301511) (lf 3228021) (lf 1071957878195994680) (lf 87421443301511)) (node (lf 99517816152213) (lf 7527082309176361648144) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 7896107282434980642868) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449976913) (lf 9076861008551869251592) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 1006706695)) (node (lf 125906229469349) (lf 810737553727979550) (lf 125906229469349) (lf 125906229469349)) (node (lf 11585104751533025017898) (lf 1008906382290452534) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101255833) (lf 85221680873486) (lf 15101255833) (lf 15101255833))) (node (node (lf 5167489035) (lf 3227941) (lf 7305739397988488773654) (lf 5167489035)) (node (lf 8560081976655523119240) (lf 864790095440904244) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 6510223393) (lf 96768164585510) (lf 6510223393) (lf 6510223393))) (node (node (lf 114910844559501) (lf 3490125) (lf 792724804888477732) (lf 114910844559501)) (node (lf 7010555477762724118670) (lf 1144037461594194016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 7822284272944942678060) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 6789068426640514777096) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122774184073) (lf 3473791) (lf 9002893914660080746552) (lf 84122774184073)) (node (lf 1499191) (lf 7896125277042280857616) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 8265096208204882935862) (lf 53331750395921) (lf 53331750395921)) (node (lf 1108019665060905138) (lf 891789696731185164) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7305649324896429572116) (lf 13355835527)) (node (lf 100617059377319) (lf 1008913529518686238) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074925) (lf 1144026465739718732) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 891797948303196180) (lf 1007709) (lf 1007709))) (node (node (lf 918828891447050372) (lf 3359023) (lf 1098968476816801824) (lf 918828891447050372)) (node (lf 24741897609229) (lf 954863187500105782) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 8265105202209998159902) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 129754184507500) (lf 1990885) (lf 1990885))) (node (node (lf 14161191059) (lf 3473751) (lf 8560118002699601379364) (lf 14161191059)) (node (lf 864788446912544936) (lf 6198817656675055681552) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100344827939109294114947084) (lf 7084360467899201519662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1062924286098145288) (lf 7449976939) (lf 7449976939))) (node (node (lf 6241296397) (lf 900827137522073616) (lf 9076861041537218084932) (lf 6241296397)) (node (lf 135802102669491) (lf 918821195603345438) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151123) (lf 9371954901322555981888) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 286727) (lf 69826975162423) (lf 8781587004781436207116) (lf 286727)) (node (lf 1302559) (lf 963877532305375248) (lf 9076861042636729712710) (lf 1302559)) (node (lf 135801968418983) (lf 774711505085366312) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 9371909871923351961676) (lf 1744981) (lf 1744981))) (node (node (lf 1122313) (lf 3449251) (lf 9076536755975767752724) (lf 1122313)) (node (lf 100617059360903) (lf 783718705078321192) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581245) (lf 1144031963297857622) (lf 1581245) (lf 1581245)) (node (lf 12765696389844770111562) (lf 82471626735638) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 3154255887) (lf 3522863) (lf 891803990382395424) (lf 3154255887)) (node (lf 11068316684945203691532) (lf 1144014371850010678) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575462789314) (lf 7822194198753371848744) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 882806692436803640) (lf 1892547) (lf 1892547))) (node (node (lf 5704425491) (lf 3473755) (lf 7674737337554715590692) (lf 5704425491)) (node (lf 1466419) (lf 7084261372214724771856) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 7822239238048180518958) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 792723703497785352) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597579) (lf 140204310421719) (lf 936826793187606542) (lf 1597579)) (node (lf 6509830175) (lf 100066498117686) (lf 6509830175) (lf 6509830175)) (node (lf 1405154423445291048) (lf 918828892184739884) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16443416725) (lf 747682759421771784) (lf 16443416725) (lf 16443416725))) (node (node (lf 92918464454789) (lf 3375377) (lf 8560172037099036901396) (lf 92918464454789)) (node (lf 57728185999397) (lf 1008898681950724136) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 101163324604448) (lf 6241820749) (lf 6241820749))) (node (node (lf 783705509597364358) (lf 3391803) (lf 936849882931986464) (lf 783705509597364358)) (node (lf 103915460010125) (lf 918844288233209928) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532530700077023240) (lf 9371810772940340330536) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650327059) (lf 3260777) (lf 7674674288259443916838) (lf 30238650327059)) (node (lf 31339638464533) (lf 8264916043329066860560) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376005703) (lf 9371954891426951331886) (lf 6376005703) (lf 6376005703)) (node (lf 8523735087) (lf 7674674271766769500168) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 10000343173) (lf 135256306679992) (lf 891809492772634638) (lf 10000343173)) (node (lf 1351717) (lf 123155503644739) (lf 1351717) (lf 1351717)) (node (lf 12416622745) (lf 900818891721736244) (lf 12416622745) (lf 12416622745)) (node (lf 16577650887) (lf 747682759690207244) (lf 16577650887) (lf 16577650887))) (node (node (lf 1006739467) (lf 3473693) (lf 1098960780235374614) (lf 1006739467)) (node (lf 97318121808009) (lf 864786796906020910) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 7896017198347805163550) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778271) (lf 828752499644497956) (lf 778271) (lf 778271))) (node (node (lf 10035389081661512728588) (lf 3342661) (lf 1107994367903711264) (lf 10035389081661512728588)) (node (lf 97318524510375) (lf 963886881576763476) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 7822230229749414133804) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 1108016360619688046) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 3277175) (lf 936857585956028486) (lf 100615985488019)) (node (lf 134702591025317) (lf 7084369458605781860368) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 8265096207105371308084) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 6051198665889813790732) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 2617368583) (lf 140204243140798) (lf 96766955618324) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 864780749256523806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564851) (lf 963875883574804544) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 936833944174329870) (lf 15101239449) (lf 15101239449))) (node (node (lf 5167751181) (lf 3211559) (lf 8560226081394077073430) (lf 5167751181)) (node (lf 3154485291) (lf 963869287243235380) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 7822320294045380313118) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 1062940781927301158) (lf 843877) (lf 843877))) (node (node (lf 936845489248256140) (lf 3457359) (lf 828759099465728036) (lf 936845489248256140)) (node (lf 8781505959233624260750) (lf 774702708455473168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 8265042159511796252716) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959))) (node (node (lf 12416393367) (lf 107212585435152) (lf 9076689898154307928120) (lf 12416393367)) (node (lf 65424767508503) (lf 9371900831738748370960) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223377) (lf 7822320312737077985344) (lf 6510223377) (lf 6510223377)) (node (lf 1675403389523623988) (lf 7305649320498383061004) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13798732086116386258998) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 10551960982613844549654) (lf 1144003925214478352) (lf 9076861048134287851600) (lf 10551960982613844549654)) (node (lf 135801968320663) (lf 864783497632940072) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327672045589) (lf 9371954913417183887446) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 9740061023700435124228) (lf 3178761) (lf 8781397857995132813332) (lf 9740061023700435124228)) (node (lf 8486322024707362447522) (lf 878300894658461736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564735) (lf 6715371534432717832222) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 828747553654112278) (lf 1810587) (lf 1810587))) (node (node (lf 3154239495) (lf 3473717) (lf 1107976775717404704) (lf 3154239495)) (node (lf 11068532865973856010252) (lf 954868685058244672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575395639430) (lf 8264925063722461151272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283))) (node (node (lf 117108257235091) (lf 3375457) (lf 8707800041680603316260) (lf 117108257235091)) (node (lf 12282405043) (lf 8264852992934283558928) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 7822284274044454305838) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 792724803009429512) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1089541) (lf 140204310192311) (lf 6125057700878335901710) (lf 1089541)) (node (lf 4362346513) (lf 105563317362752) (lf 4362346513) (lf 4362346513)) (node (lf 12416639157) (lf 1144008873553674284) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 891797947497889800) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 110512261111941) (lf 3522833) (lf 8560226080294565445652) (lf 110512261111941)) (node (lf 10920940896786378424328) (lf 864785697394393132) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12819292319) (lf 7084333437505344225310) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 114359611818016) (lf 1843421) (lf 1843421))) (node (node (lf 1187857) (lf 3522875) (lf 1107986671322202144) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1008916278633300040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 8265060171711282511912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1044949473161969744) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 3375473) (lf 8781541983078813581350) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 7379481334988652527632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 8264961099116549947444) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 7674728314962298044424) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 11074117765) (lf 16376496348) (lf 1107982274886811662) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 139651064201342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416524441) (lf 1008905282778824756) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 882790748511567884) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11476787339) (lf 3408159) (lf 7674584207470803320854) (lf 11476787339)) (node (lf 128104447385737) (lf 954858789453594670) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624272048) (lf 7379517371482252951582) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 936838892849070116) (lf 15101321375) (lf 15101321375))) (node (node (lf 97316511015053) (lf 3293511) (lf 1107999865461932064) (lf 97316511015053)) (node (lf 97318524477583) (lf 1144030864524427348) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 7084369473998944649260) (lf 15638012041) (lf 15638012041)) (node (lf 7986798663) (lf 639585916024897544) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 3187075) (lf 1062963873080770640) (lf 118209782210711)) (node (lf 134702322458773) (lf 7527136352371890192400) (lf 134702322458773) (lf 134702322458773)) (node (lf 663625) (lf 7527136373262611120182) (lf 663625) (lf 663625)) (node (lf 7986913395) (lf 7305577262904345001996) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4765048839) (lf 1040449) (lf 936830091722489876) (lf 4765048839)) (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 954873082366558280) (lf 1466523) (lf 1466523)) (node (lf 1843401) (lf 1071941932995690510) (lf 1843401) (lf 1843401))) (node (node (lf 95117487743109) (lf 3457321) (lf 828752495148040224) (lf 95117487743109)) (node (lf 11745468587) (lf 1008905279020490804) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 7822338308443889827870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 101166882185272) (lf 942183) (lf 942183))) (node (node (lf 1543675923) (lf 3391829) (lf 1044931881579905060) (lf 1543675923)) (node (lf 106114751783081) (lf 864774701003046928) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535388872717) (lf 9371864818334892130348) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 747672307484590088) (lf 7047028777) (lf 7047028777))) (node (node (lf 12416393353) (lf 783715955024183312) (lf 8781713129760258621496) (lf 12416393353)) (node (lf 93694038668630720082395158) (lf 756691609017712670) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 7896125303430559924288) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 6789149493632830849036) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335429) (lf 16577880279) (lf 6051207674188580175886) (lf 1335429)) (node (lf 122606218043535) (lf 107212988153886) (lf 122606218043535) (lf 122606218043535)) (node (lf 9076626847213796245654) (lf 963862689435271208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 130852286586990) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 9740205152083120300038) (lf 3293449) (lf 1071953478270435348) (lf 9740205152083120300038)) (node (lf 1384489) (lf 900812289283219496) (lf 1384489) (lf 1384489)) (node (lf 8523358271) (lf 7895963155152276619294) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715))) (node (node (lf 96216999387275) (lf 3424567) (lf 114361021104160) (lf 96216999387275)) (node (lf 95119232770189) (lf 963877535526600768) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 8264952085320225423400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1107986673805738040) (lf 1876069) (lf 1876069))) (node (node (lf 117110136316053) (lf 3539297) (lf 8781695104366632828964) (lf 117110136316053)) (node (lf 16308953267) (lf 7379454313390888255504) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 8265042160611307880494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8781397851398063046664) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630585349) (lf 16577896633) (lf 7305649321597894688782) (lf 4630585349)) (node (lf 303139) (lf 112160387203139) (lf 303139) (lf 303139)) (node (lf 101717107875993) (lf 900815593186852910) (lf 101717107875993) (lf 101717107875993)) (node (lf 12617996332616565440534) (lf 1071941932593037320) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 110512261243017) (lf 3162391) (lf 9076897043945958047764) (lf 110512261243017)) (node (lf 128104447402149) (lf 918841537910636588) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325151) (lf 7895990176750040891422) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 130850138996768) (lf 6510338135) (lf 6510338135))) (node (node (lf 18143082831881) (lf 3440961) (lf 1071964470836232224) (lf 18143082831881)) (node (lf 1433647) (lf 963882476215304259) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 9371909852132142661672) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1107999867945271376) (lf 15906676933) (lf 15906676933))) (node (node (lf 10256777044239291965446) (lf 3506545) (lf 936849889374634040) (lf 10256777044239291965446)) (node (lf 93091568025198314593222676) (lf 8264925050528321617936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879407054918) (lf 8265006135112823734324) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1144045712696983726) (lf 8781587002582412951560) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 13221798021) (lf 134156258083004) (lf 8560226076996030562318) (lf 13221798021)) (node (lf 95119098552453) (lf 774708756708950046) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 918834389742878774) (lf 516139) (lf 516139)) (node (lf 14430150809) (lf 1044920335097200652) (lf 14430150809) (lf 14430150809))) (node (node (lf 1140957195) (lf 3522847) (lf 1071953478404653078) (lf 1140957195)) (node (lf 128105521160329) (lf 1144009973803499566) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 9371765731446508404766) (lf 614467) (lf 614467)) (node (lf 1144037465621446814) (lf 1071946881670430756) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 114910844559503) (lf 3391821) (lf 1108015258624950304) (lf 114910844559503)) (node (lf 131403384971407) (lf 1008923977362178134) (lf 131403384971407) (lf 131403384971407)) (node (lf 876619) (lf 8264961094718503436332) (lf 876619) (lf 876619)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7305793459875714990136) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 9371810759746200797200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663569) (lf 9371846809433940754486) (lf 663569) (lf 663569)) (node (lf 16443662515) (lf 738667307118886924) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3195139) (lf 1107966880112705556) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 963877533244899358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 954875281389813836) (lf 4362575925) (lf 4362575925)) (node (lf 1008923978503880856) (lf 96766956363796) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 918813498284261508) (lf 3457325) (lf 1044925280483049504) (lf 918813498284261508)) (node (lf 15772016811) (lf 864791194952532022) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 7896161313535881281566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 114361021718608) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10109185075051545919507) (lf 3359063) (lf 1107982276363206692) (lf 10109185075051545919507)) (node (lf 97318390276241) (lf 963853892805378064) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947140) (lf 8265105209906579554348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 891787497707929608) (lf 15638012073) (lf 15638012073))) (node (node (lf 1269899) (lf 864780748316999696) (lf 8560226106682844512324) (lf 1269899)) (node (lf 93696104730988573316399126) (lf 819742003801014302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329702032) (lf 9371900858127027437632) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443547861) (lf 1062946278478807052) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335431) (lf 17114783927) (lf 747675606019473422) (lf 1335431)) (node (lf 999903581552459918) (lf 95668451606574) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953558581) (lf 810742501127651372) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443416787) (lf 698139315229851656) (lf 16443416787) (lf 16443416787))) (node (node (lf 110510650499207) (lf 3195149) (lf 7674674278363839266836) (lf 110510650499207)) (node (lf 31338833174537) (lf 954870334661230632) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 6715389548831227346974) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 91269867290656) (lf 1810525) (lf 1810525))) (node (node (lf 96217938911371) (lf 3277113) (lf 134152230699040) (lf 96217938911371)) (node (lf 97318390243469) (lf 1008913531800387648) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 7822239234749645635624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1062957274601717828) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 1044931881714122790) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 6641602564839673528336) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 8265096203806836424750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 936845488643768328) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483200005) (lf 2007273) (lf 8781388847497343172622) (lf 2483200005)) (node (lf 1351843) (lf 117658684162134) (lf 1351843) (lf 1351843)) (node (lf 106115288703129) (lf 1008901984243941422) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430134471) (lf 666609718919331852) (lf 14430134471) (lf 14430134471))) (node (node (lf 7379454317793297612932) (lf 3326231) (lf 882787994900365334) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 1008913530458210348) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362543137) (lf 7084360459103108497438) (lf 4362543137) (lf 4362543137)) (node (lf 778327) (lf 747687708499165220) (lf 778327) (lf 778327))) (node (node (lf 44531361882121) (lf 3195205) (lf 1044943972181000224) (lf 44531361882121)) (node (lf 11142328850567594852390) (lf 1144026466477916236) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 9371729710346070769708) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615985504407) (lf 3277173) (lf 1107986675215024184) (lf 100615985504407)) (node (lf 134702322573477) (lf 7822230214356251344912) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407022094) (lf 8265042163909842763828) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 909417) (lf 639588115048153100) (lf 909417) (lf 909417)))) (node (node (node (lf 1543577607) (lf 140204310388959) (lf 675621310113693716) (lf 1543577607)) (node (lf 99517413499013) (lf 878300893987373086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 1144014371111813174) (lf 1564861) (lf 1564861)) (node (lf 1761481) (lf 738675560569667598) (lf 1761481) (lf 1761481))) (node (node (lf 3020038157) (lf 3260709) (lf 7674674279463350894614) (lf 3020038157)) (node (lf 8560118005452542083208) (lf 900818892459933748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 7896071241543333707806) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 828753601303609382) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 114910844559497) (lf 3539277) (lf 6789149506826970382372) (lf 114910844559497)) (node (lf 8781505959783715651750) (lf 1144037459110920259) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 7896071249239915102252) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462613) (lf 3506559) (lf 7674737348549831868472) (lf 101715094462613)) (node (lf 31339772796967) (lf 8265060158517142978576) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448785) (lf 9371900852629469298742) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 936825693675978764) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 7674584206371291693076) (lf 11208417415)) (node (lf 96218610196615) (lf 1144003926154002462) (lf 96218610196615) (lf 96218610196615)) (node (lf 499765) (lf 963886878691082324) (lf 499765) (lf 499765)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323))) (node (node (lf 918828891648401540) (lf 3408175) (lf 1107975676205760544) (lf 918828891648401540)) (node (lf 59926403964965) (lf 954870335600754742) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839069255) (lf 9371909846634584522782) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 130853696135278) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3490135) (lf 8781478931584518651940) (lf 12013723795)) (node (lf 797232803100295312) (lf 6346391609265000529936) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100344827939109294114897932) (lf 8264952088618760306734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1071931485487104008) (lf 16040960235) (lf 16040960235))) (node (node (lf 1279055281669701644) (lf 918823943845543952) (lf 8560226107782356140102) (lf 1279055281669701644)) (node (lf 105015777091751) (lf 954849992622374942) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 9371954905720602493000) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 7674674273965792755724) (lf 69826975260759) (lf 69826975260759)))))))
set_option maxRecDepth 524288 in
private def p41107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cee0658124a673090c178802ca66f2d8c1138b78a66b0f9413c5333894e131a998c3370f614cbe00f8714a65b0d443d8532b89aa01bc2825329935a26fa993c38f08e54afe0f292bea64b1194238832aa64709043b08714a64309e498fc7b5111d4c760c086410c094c6e04988db91b64c664e88890a62f1ed44d153159292273c4475313844e2df2988c01d004604924b8c9cd12e14c3e26d8545261b012c27c530b801e23644e78872a61308dc93a8252a60f134c2755305939e2522981d0ed22320a748805301844e2fca97fc68f0d36166297ec237049d3fce09e81431fe54bee5b1822516dd4be65bb8b6d035e2d8a97bc4d30e3a147c27552f58faa1a72979c3a70e3e00fc12852f1847201ac1f1827725df109c976c8e5139e246a975c7fb10a54ba60bc819aa5cf0874972c4b709661eca971c1c10da6088207fc6d5096e21a207dc0fb002603fa91dc4af247520be368882f10cd4b8624f811104214b7e25592dd902a219a10ec1f304394b6e25586cd10ce1d7424386af10aa1dfc26752d98d9a4b522bfc2ef06d60d8a2bdc57b0cf615fa96bc6b10fe2215a96ac4ab10d14b4e44388d0a5a308bc63444d18d662152267c85310aa1f4c0d1c7350e2906760ce80150345030e268845f099d0306061801101814afe03980c0a4bf015427a49a780460074369812490f3003c43c8876819b03342c280f88817020420548e3902a219c34887dc90fb0dac92f440b89ba193c3b1850e858312d4435412b8e6213ca045c733056e1de2044c24108020b04149400780be0184031805d025e022c044813d11c6269c81290c1222a441c02d834f048221f43a087650ec2450c003828d081604aa48fc71f049d04ae0958217037e21ac60487a71835001e02d92cb227e001c00082b1057243cc48f912490fb016c965913f0482001c00092bf05220a5489282b1081e43cc8a3871f0e8a21f24d3c13d025e017c030805d00b613744d38e85202a42ec85e834f0ece04ac28792810da612bc10e52bf84824b4293ec4dd24f9269e26e813d027e04bc030805d00b6269c95f9117204e442496a876725a64a0296ad2d5203e0d5488652d586a20d3c81549a791c604f409f8089011604bc030805d00b6001c00092bf222e409c884834f04821d9c96592810522452420082b10e86449c87a891f8e3e21f63b889a5134e21e443e88db123e093c21482fb09720e02969c12b039e143a968c2b908020a4a967c4b110c94b36323850ca59709043ad82bd05214b2640886e90ee14b1e1cb8472a58b137429987590a194b0e02a819e923b4aac48e52c1939e268a95ec2fb07014ad60bc81d6a52326b448f48e3827a017c030805d00b60f7447192bd202a42ec85e834f2501238e1ee813d027e0224045806100c6017402d8007000244f48129115220e0d3c1208295051a1be438187410ec21d6c1589143227e43cc38f88e30ee24a444d2887911b6093c17d8305256a450295fc05b254d4af695e8061027a016c09f9109254f137495352bd87ba04f409f805d00b64a0495e9117069e409a95ec76700b64aee298929ea573136c11f805700594ade1df83cd08e54ad62c6879ca56716342f952b1a5621dc2459c9d11165220644089c09cdf39bc34e52b1a5562692957c73f00ae13da956c98d12894aae4e888daa553107c60552a78c9214c428452a58a664a8e3ac929ea4fb1924298850c91c71d0c38e8007000249f43b880e31356093c442c88511c5034e0fb80d2868f0d341a38472a5431374284529f89ba142a94ec76706bd4a4e26e9292a517118c1b148cda516233294dc5b92533222446952978e721e7294ac77f0f5900263a28008a5271d9c2855291a2624a04882528f84820a52946c17903a14a2e4eb898e832b063c0ca802ca5130bbc1b1528789ba143a942c4dd25071d9c287528184821d9c14a49c58f160c22450c9c5114149fe24384cca4fb1d0c004496193ae25824a1c18b128622d64d688b492271ab42cc488d911a244a93dc9d1127d49e63b38292a4ef263c4bbc9d712ed49a6934897692cf22b44c848899112259a479c9d311e525fe4ca897e910f221c4bd5275928a263447052738d66167a938c90d139a2312004c00900021c74275926f8ee224fc4e889a4a4db07cc0fb8124a4d7221c48b83f2a4d3275c484526785de0d7a932c24921dd498e382870b0f59498637c86fb0f5926ce44489b2a4bf12142635225887e489292ec243048a11ca92dc2ef06614966246879b10ad495e14e90fea47b124491e5255911222ac0a348c3926a22b64e988c29117222c456525384aa122419552518242087a927c1810439242e4e9890aa49b137c270869c93f727f44fd802ca49717ec31c524987724912923c38f248b0bbc2448472a45319e4914524382222e22920c48906660cc412a8382a47f08bc5b8523d87120fca91dc1f3037e087291cc2d3070548de39d84f8933323643dac9cf11c91ece3d987030f6904a6094801b0255241e446890690eb21d44cc86f6a46b0d0c4ee8903936a240a47ec9d711f948ce0bc802ca46307cc10f522f926648b64eb88cca457277c46ac99511a927564eb89d4a45319ec2de5227887a489624184c6a447122419652219116232290fc0df040648760a388c313a622a290dc6bd092a083a90cc55b0b2d485e3c484710d39) (ReplayFast.packedGroup 6 0xb0ca1680bf008e20fca17d07f22f6464c1eb83ab188d50b686791871b7b45ec41c883f0cc607ac8ca919307ae41fc31983ab1b7950ae26d84f8a59b4f8404c83dd259a4652a14c6fb0f61509e231835c9337273c45b440da31a266c206542587c609e2a11c59509f5500e26d80512805503e37586e90dce18cc9d183e727ff253c9ff8810a7bb189431393dd2305266e422899b22f60a7ca079162a84320e441f91952326216c3e7880c9337266c9f84099847202624cdc99b27d6461aa0fc85b0ddd266e0318839232a503c8b183e527c223944e7888f1335507681c81311fd1506e0b781b4a83304f487a54178eb2137429b9390a82b0d3c96554138e0e1c240165411866e049a9e4c4d507da4e8c9f093c9129d503e8b692cb069e503681c940b826e43d2a04c023002a03d2a01c59509ed4f9e2c985890d394b3632581d69337266c04a480389ba1d5c29b92cc881b4634401840d28064f9c8c75403881a1c848c9884122f60a7ca01916286930d2418a80cf05f1103637686e710724654206916327e201841f2827911ca273c447899b012510363ad840d27d2461a405c86d10154f763939192881b018c3ad824110724654206918f0dd21b9c4cd809327ba2262a03c77f0f5a4fe640a8714881b1c8441f9192880f101c20684729007463440193f927cf4f9c9f854058a5a1de29f3c72d052e0a7c8b1916d04821d6c14887790a6e4f9c8c354019262272a9ffc98d13914fee1208292a7f34fe49fd4881910225129fcd3f927fe1d6414b824105260a442569400a80745b49ed87bb232150063ac84dd0a6e20fc422850d0c9210542308850a7ff1d6426e8297107645ec14f916304820a4c412850ea7fb203c04853f9a30e4fe43ad93fba2c60a7c9f853f9852e21148bd829f22c645b412093e705214fde065814f024d200e8c693eb10054cd621484bf21e902663a89334812f1dfc3ce4001812e000404c53f588060a4a401d18d230e200c9ef9162a7e71dfc3d853df80c6266c41c8845012646548bd889707ca263447593e0a56b077c95a480390064f7c8c653f1908a45ea9f7d3e725954f7e3ad8241230e018c4cd8839107e024c8ca919311321d3c3e793dd9262272c9ef880d07ba4f729efc85910b64a548c8531989b64f7a401d18d27d6200a409c8ad119d203e98c893e8ddf204c377880ea7db08e43a883ed04f14fae3ac93e989ba14dc2854803a31e46344019186a7cf4f6c1a793e5a32216d481c53df80aa4f7a9f0c2390ea609e2044c75b0111200e031899b0126226449889cb1006458c41c91950e9e4f841ee883f23261f3c406885b23224f6c8b653e19006458c3ad824127b9200e031899b012620e4401499b805e00dc01993e0900746543a9823909aa224444c889713a224c44c6899b12a223ac282827904ee200c19b86f70ef61df48c887550f614f8e36a8866a7c341fc8c1862509b61cc49efc54309f14c8611c83e32642025a9eec293057a45b29edc35125954f661a88290a7af07bc16880c0a7ab12dc36a821ca6bb08e49ae53d393521dc29e8c3e307564bbc9c353cf8022008439d93cd8c4613e29e5c62503350c4e191831308e50f26008801d0c4e0f240cf538184720f8c15081b1270209e29e4c98d11d54f1e3e2918ea78b0c9407c85610b2a460c01b84eaa787004400d871927854f0619293c0a787463c38e832523064f062ca80f8a77f1c643b846458e161eda320c6450c821a729ded30513454eee2da9190a77343d4097803320fe05e401b918309b64e9c0178ecf026e45b481c80cb005a091412193b908e608541a99352a7730c8c9b353b7a67640e2986c4dd0a5e4c329dac08325254ece3e9873b0e294ec6269806d0a2a18cc9d2d3a3274a06d29d7c73b0c464c3a91bc4db246d4eb602f81b5000602529d5c3ed270d4ea6288852b0ee21c748c153a7806a00c47f453a5a6fe25329d1c74f0c6614129d0d36d00c64e7e4d4939d812a4e6e4c68896a733079403980be88331d8c03b850c882f105c2338418a72f019410481b2a72b0194063800ea5e708dc979538784724e1a9c9c3370f654e46324850ca71f005400881d0a71b00440e9538b84720a7c13b9389a63e02529c3c74900d609e29c2c4dd0a0d4e0e11c816f07c609e40da938191d24dfe4d688ba85af0b5c2a780c087b701f428543d787b611841eb5279810649e29bec6470a0d4dee34481d98962219a0eac1d9003a07529bcc81f259d4dde9bb937921ee0a94894537985520aac87753779ef63dcc1538f6ca6eb3d547c083ad1ed94dce11f804f04c94dc6210842518a54dbe22f886891ef26d447b48fb927623ea9b6c7470ee14dae1738342a6d31cfc1365367819603d210fc46508be1b3c10f5365895e12cc14a536397f22fd420f8bf6a6c312b4208535f82f2074a9abc5d726ad4d76472810704ed4d6e4ab89d312c54d664368c04a6af041c3d29058a6ab12a4265424f846e00ec182824ea6a7032c0915351819603e28e7c86d18d547368e791d10f724732927c1f3249e1a729a7c765052915fe253857e85e3049c17880cb06654d361ba934b8896030a9a2c23126894d261ba84cc93c32784497c45d127624ba9a3c9db122f273448b53458446300a9a1c44b098d4b4611892d0a68308bc1118bf8a67f032c07b533d83ee03da2ffc5ff0fb9)) (q (ReplayFast.packedGroup 6 0x252415c89cf111e025460b803303da41fa45bd187107a0a52406c35126691ba611c8f8b00c6028c3a384d522da000404a802f006e00cc9d3918320fe1894a1189a5134627444e7893f11ca4d749e1827720720cdc9fb4295852a458c8bd8f8b00c61ba444b880d131a465447580988dd345ec14a91630dd2433c7c5806301461d1c9dc8001116e01e449e9039139e4d7245bcf8b00c613549dc8001012a00449e193a6901b08e405187471132225c498898d135623ac13b8337277e463c3d291910eba4fca374cf8b00c6028c3a384d5287e4c841f1943d005e000c9d3812f11ce23a44e889ad127e22ec9e181b1040e04149db4295a2f63e2c03180a30e8e135414a862d0a0a253c4a4898d139e26a44479451232a4db4a0788b6852b0a547c5916d28aa433c03f9447232a513c12080a30e8e26ac4e593e526da0a4414686e90ec20f749a7880ca8ab0a54a2891950c6634a433a8c16a8a3090414a8f8b00c613548b6876528a224c444c8001012a00bc01b8033274e460c83f8625284626944e8893f2786514e9f28290a8a31d9412080a30e8e26ac9f2829100f640e42da9191277e4fcc8c748b7a19e01fc9dc429581461da416f8f8b22da22dc03f8295289f24c444c93b8a89b04c404953b980c64ee2a23d3e526690a5603f824101461d1c4d589cb27ca4cd48ca936d277e1ba48c79447052a512e3b094498f7e4642a23c3dd050620349f9934f8f42464299ac07f0482103c9a748b781461da416f8f8b00c613548679447000202540178003006e00cc9d3918320fe4cd445b919527464ef4a1148b79f16090403184d522da1d9445b9423134a274449f93c3052a4f961a793c586a24f929e1c12f22da3e2c051801b27864f149e348b7825e0f7413e94231346273c45b81b1040e04140949038a847136c051874726da4efc38b9423231d511e7c590cf0146018c26a8899126225444d593a3232a4db438d9421906a464a964c9ab13964b229d6c899117e4eb29f8c24127e14ee600093b90129143e3b184dd0a1d4a0e02d80612506458aa0bc0810a11502e0518083279e458c9e89192a7eb01849fa824122c5143e041850e92f725ec4e68984a7eb018402f9163219e4fc62009278a7df01f494353dd8e364db244dc76527e903262de80c912c6274c44d53bb806602529c1c74527514cd6051851d09aa181c31293dd230600dc276918d901e0252051c0a3108a4632966c1e925994bb6288929e933b0204a0b464f89ba0204327850c923701ac9c1450ba5da10a213dc75909ba142a051c27b231a1d64051851109ba246c285c0770a15246e4ce916322f609ec7c593bb0102433c1f193ef232a0a7c030809911ca273c48d9334a7df20e48c653bb84f6028c28892a3231926768c6827b0eb213740518511133926fe26e899d8106142a13dd18d04f64fc23a7c7550ef109ee8c3874f137e3e2c0389039231a267413d49c385aa1de213dc74f137e3e2c03a916300e6433c1f191870ea608e4038903900b6028c288918d107220fc8ca91930c661f3c40889c7135a23a4a1e827b0b6a0a5c19b919128521de24dfc74f00b600440109187014614448c685172306211441c883f0e62217c27c917b232a464c83f83d70cda19541d589bf189a458c319807f219d26fe1d594308e9f4634422874e933b1d549dd474fa2f6461c0518511231a20e441f919523261d3c3e7940b1f1645b416a931920fe0eaca239183288a26ec4e789c3133a1d6c3aa916323220f94a10499d907e464c1d59187107246543a784d527de458c03783e5047220e48ca883f23261f3c3939445137e26ec4d689cf133a23a44e186f704f65084406877b066e464442c87aea7df4fbc8c3544780961cc4987866d017d511639386110fc9502e8c9919522f6028c8c680630a2e460c398885f20fe0eac8b6943122c61d6ca055431853e0f949778098a817028c288918d057a1de2452c9cf11494c660f592cd808e02fa42fc73110bd249603792cc90c31b34372485f8c4a4c62206c9d7124a1172051d18d081a028c422808322c608e403e903900ee3e2c04090cf00b645ec14f83e310be09d447289cf111e502c000485f810201dc04191631f1645ec14f805b00fa40e4867802128621d448ca83e30e9a464476783370f66207440f885f10c20884a2287770222323aa22c7590a0d50c614f940b26414ffe1f693fe8de72fec3798c36a7bf4f749879182814746342068845014536f63c387b090ef081c09446f389660862085c03302de042c04840a3a30e1bcc03980750146458c8bd90cf07c6153ca1840a380e6433c0518dbc8de7461c7c5917b27be45ec26a805b219e20e441f919523261d3c31983e727461f3c9ff41b38e5a025a085c88f139e22dc44c893112a222444e8887709aa14140d986f30216003a9efc07f00f2458c81c829f21ea04dc9ef54438e161ec29d2c63307ce4e92a20c6111a2550fe14f8095263e50f61f193e0a87707ac02380baa85b1ddc05d440d881a3e2c8c6942d287313743ac853b0a1550de1209278a86b2044a0088eca867209420b542d881a3e2c8c688450a9e461ca1681e522f6135441c883f232a464c3e79433017e0b548b65433805e012c023918320fe1c9c1d5861109da22043f2542d8a9e433c8bd9187285a458c1f18dbd2863315441c8416a85b) (q (ReplayFast.packedGroup 6 0x433c16d8073017605647f481f921e90f0e0518003230e14548c1804b0a2201d41e180be82db45ec83f80a3230e1d1c0018ed102da433c0f283c923061c744d5916305423b3c9b6804109aa26944d189d1139e24fc4a484eb09da141430686090d7e15544bdc68712f618e2767c2a10132272698b87709357000c0b690cf03ca01cc8c3880b22da26ac43bc877207126ae001807302a60d3c4a7c0b91243004c093487784824f942da82910ec24642405c3c300050f2600193af0a8a50ba0b6d17b20fe461c001816f10ee46540b6916300ea0f24405916c82db028c150816c9017461c3b2880a90ef13549d2480b8482514a377c9ad117606c21e4c3c9230d13e6120936504310f26001907f22f60a5c0b6916307870aec8b6416d81464f249e894212329042e83f81f91fd1000e0518f8b09f20a5c155917b0006018c9fa9186800745b40518f8b09f20a8c8b182970482000c041876705220d44a2440038146461c7c584f90546458c12082ab22f60a5c8b6800326ba433a001c0a3230e1d1c26a8f8b0a3a042c3168505129a26b445d8949139e223c4a589d1127e13e41519163079201ec1e190390122000c0b643c98146461c3a384d51f161474085862d0a0a25344d688bb09f20a8c8b18241052e45b41e480030ddd0f267c580a309f2461c3a384d50a3a042c3168505129a26b445d8949139e223c1519163052e45b4048812f281a18b4120834f051a0f7443b81b68787028c7c584f90546458c008807b278650720b6d39721e9042e0518f8b230e13e4151916304820aac8bd829722da4d7405190cf021641fc7c584f9055645ec0b681ed0792464c00e91870a3a1d1c26a82a322c60a5c8b68ecf1242189496183bb07860d1c4d58403232a4e8c31987cf129e263433789c910163212201c24108061d9414749ab83da31c4319927892433e2c05184f9055645ec867810b20fe07b48c3851d0ed2154463889210c6646520b6c16d219d226e120829305220fe41a3416d9f16028c27c82ab22f6042c83f81ed230e135428e82970546458c2839195274625344d688bb0c6609043b48c710aa2189402a889b051a0f740da816d0335226e8c380a31f1613e4151916327ca45b2085d1871136042c49091948217028c7c584f90546458c03d90390022147426a93a30c66252c08589d1026224fc9e18fe89243028c7c584f90546458c12082ab22f60a5c8b684030eca4f94147489b9f1605bc05191870a3a135427c82a322c60904155917b052e45b42839195274618cc4a689ad11761bbe0da83dd269d141e120889a89f33e2c05182950a22148c28e9183230e136c27c805b00c2017c8b190cf0ece4e4227ccf8b01460a54291918309b614748c3851122da1bbc490862500aa13e438086f90e6e1cec8c791930a0e18b43238649232a433c3a289ab0f9e20444e389ad11d24e1c8b187b90572020c9ec919092433e2c05182950a46460c28e91870a22248432484db282d24867c5907f00661bbc05182950a3a461c288916d219e05bc490862d0c8e46544d581b5117626b44749387276a458a490c0a31f160a5428e91870a46460c28892c9232a4bd403e80832072458c49093aaa5eb028c7c582950a3a461c28885232306136c28452c989b6272e3b1937c924323944e7888f011e4f1c098873728063fa2377cf8b01460a54291918309b61bbc312851100aa13e445ec737278d1bbe14a85111f16028c29191830a3a461c26d86ef0c92505a377d17b1f1641fc14a80a30a3a461c867816f259218b4323919507ce06d445f88bd126226344e589210dde21bc21452c9852a14440518f8b0a3a461c8bd907f0a46460c867940b09b61da428687630ece465420b82df07ce07c4606496f93a625ba941c2b927e1225e46184c08f074bd434e81810c09143e0419284852b45b47c580a3052a143c31686470c924654867889722f61e0c4d5c3dd07da458c15c9436912f0f9c3c1c78312624eb23c1c7452591143e14a916d1f16143c3c1806127ea0ae48b14783a66a0a5494190cf0102143c0f384dd0146226444b8783126226348b189ab11d608e43a4827907ba075c00a877127521c5c38d871d23264f348c153a78c224e0e26984eca5074cd428780a3112e2634475878322c64eac93cc83d23291e0e44c89311356143c14a84dd22da028c12080830ece0ae4286927908061e0a287c29509ba3e2c941917b0a1e4cd614a84dd1f16028c04a803700664e9c8c1907f0a56189492f8595278d143e14a84dd22da3e2c05188990a1e24c402d806100be01744d59163219e40e43b3834f0a1a4cd43c1450f852a13748b680a31132225c498898d135623ac2878081270646543a280992752458c3b3850ca707028c3b1864f27521d0c3a49191101a458a45bc23904f1143e44b898d11d6226449889ab052a137405190cf0dd2458c04187670a1e14343c1d38323291ba611c87492849143e28782959f16028c8c384d50e8e018c14a862d0a0a253c4a4898d139e26a4447936d0e361c748c991830c464edc9dc43498f060d2214ad187116e458c14a86e8a7733fa49d3941901254ede0289422852b461c14a80a3113224c44d593dd1086464a45bd187052a22dc867916d04820ae49aec40100fe4d3e9f2828c916f22dc8ca9187052a3e2c03184d522da4f249d1863322c6) (ReplayFast.packedGroup 6 0xa5c039800305aa3fac92f80b106e2056490d921f0b561ecc2e98c730d9a49f47e081f9201d486e950800322c2462490d87490f66491c366927924fb05e49af81d7095e48c293cd23d1fcd491e7f38677248e46042b7803d0e3a49bc97b525f80e6079405d5259a436487e2d585a9207d3fae16a80732542000c0f280bb06e2056490f87b324be1464289918524b23fac31281f92101497e00191890a3e460492392598cee13d4928c6cd0d5a1b92923cfe70c4a48f60fc907ca43f486c28c85ab2075486e81b85af231546568b782a122b9464e1a891918ec20a428c7c71d26d93b46634822518053b3e3b3850c93af1d642864109821221e23c1d24d0f05226e15c889a93a71d249c049d180c24e2a4e7c51d2741273614f9320938f120490f43c989a60f224e0c7491d9d13e60f984f893730184a18406989b601a24dac07b1da126b603889c093431d544e1499f89b64eca4cac06f2791263626a93a2931701bca1e491f846e247a4c4d2db25b1094e11b8252849b08dc1264251846e0942274c4d309d113be26984ee92e7107c91e4275847209d2282c4d50a0909de11c8276927712cc928485d9092217246bc93b11ad232e49d88ca915f24ec457492b932a24aa4b4c99512e525764ca8968926326544ae48839262220a491c93112452266498889890ff263443f495b936a256a4a9c9b512a523be4da88ee915726d44554177939a05da486c9cd121924a64e9892890f7274c43d495793a6255a496c9d7125924564eb8914930f26b44e3489f93a2227a439c9cf10e51f464dc87d08def268437b4985933e1bda343c98b0d0d260e4c286869303261c343492d93021a1a495c9890d0d24a64c1868688bb24b422e492792521172458c92b08b921ee493845c82ef22c40bb400f90f6003a439c873001d21fe43f800e9107220c00742d783de0b5a8c3c06f27c10f6e26e83daa30709049b24725847e4da2127c725049d45ee270931ca2db1b349b7516383e64b8a87ac6c725c1433e15392f2a0ff136c92f487d894e21f281cc081254d04ae26d812a9fd3020493e408b8eb6022a0c1c1f503050be612182f885230904148428f84820a3a2afc4df0abd20be116921a84db08fc136426b847e09aa133c23f04cd09a611f8268851b090414644f589b613d227dc4db09f5143626e850c873309141cc460589c21812132c23f04c9086e0f9821a844307cc110421983e6086227bc4db09ed13ce26d84f28c9f1d8c327408980fe02221a4c2430691202e03d94148a1312c4417416d81064a02085c4db255d028e359925880d3163c27b40038a12461c0b680692072000c051815322d9028e0518509230e05b4037880b22c5028e87a8fe90006028c03980b9008e01140854fe9800607940514f8b837200b2768c2bb02a602f2284ced109ba000c05180730c921422768c539000509e63a48239139209e219ac07504820aec1a78290865f0cbc231833481473e2c00180a300ea433c0368ed1230d3e2e00180a300ea05b4768c7670a724a7a4e0c2d102a602e2492c68708ba24944c446ef82a64f5a051d0cf22c601ac377851122c6000c035816d00ee028c472919081471efc05149ab804603d2377d0cf0dde26aa4a4c07711cb1d7c94f46ef800607bc0b68419232a14e447280770146252411c83ed13820a5c98c80bf018245b483f802f009601140a9816f23063fa487a903909a64e5410486ef10f527063a289c927552526001816d0a7201dc4a449ab8146000c0b68419232a1d1429c88e500ee45ec7678949a526458a20cc53909ba191c20c42938e8e0a4c960936c928b1cdca01493f895a491a464c8c908ba24964ca892c91db0e6c0cf48e58006028c38d871d23264ebc8c148bd80ea0afc2834877926223b2374c2a10dd10a4e11c84d511ca252413c850507ba18b40eb416d82da461c05182930a2a460c3128003117a4c3a276c55d0b3913ae1fc84728527000c0f5804709d6458c149917b128a433c0398179127e4e6432f8669256a10bc0cf42938526000c0f580a30e8e0a843b889a3139e239437490cf00e605e449244eb800601d40f5804722da0aec05c815310ed0f2601e80e309d50a4e00180a30e2e1c749ef416d8006028c8c384ed0a2a460c9d7919302da0a4c8b1907f0e8e26ac3f090cf02de49e43e7863307da0f224d5c93f02d925360a9812489db05b41499163230e13b4867894581461d1c26a883d108646548c987cf0c664ffc9d144eda30e41fc0b6893f129a464c00187e12306028c41e84ed23291f860258545273113b63e7871b09aa010430884ed128a26344e087e0929b210c0b6493f80060b448b648bb83ae008c0934293800605b415f8075230e028c0f782930a22145405f804b23050a4e0b6907f230e000c15f80750a0e465412080a309aa24fc867816f0c664e8c4a689ad117606d41ee8292927f000c15f80750482028c2008293a8960a4a45fc6d10581183625c842a8c13034409343c38eba1dfc38a416da2f641fc05191870e8e000c0b685110a2a460c9d7919307860794867816f0c124654306916310230a849e8460d8006012c8c3824100ea1d9440580bd052245b40a993c48c131f3c1f38633079306d44089401117d0f0e83f917b0006028c8c3851523064ebc8c983ab07ae012c28887690786458c15093d11816)))) (q (q (ReplayFast.packedGroup 6 0x315205bc0b7052e054c038827923e203140f780b8818b0cd48d980c5016e054c03880130092466414e92110a761534903920f0b52049c1aa9212866b09e48f880b7052e054c038834f03de253a13cc0b7052e054c0388f4304f24664024902f24220a848d98335069e1be4146826904d60e3c18e831108e612bc094502f8a9e031213cc2a70532484440591b2818b01c405b829702a602f40249199018209e4908880b23660a640624279854e03160f791f0816f054c038902f05aa0aec1689211236647c49b280b723fa09e4062851f0a2a483c903943b216a4a8481c862d26fb246c87440c584f202dc8fe902f058e466416a921126fa403401d871f05a247c40a980c50f96011c90790b5219e23849569307052715842f94279816e47f48178511015e031205bd02f058e466416a92110e3e4d9416891f1057646cc0a98071274a144405b852f240e4e2c037827913460f8c9af90e900460a4a9d4c9990dd14e9681782d123e20b54908807102a60aec8d993a1809602ec9d7943b03ca4e82817c15300e240bc8fe804b0a8a02f2817d02f008e01149d1d0b5272b4b8c80653698f96483a971c1f922ad22d645a88dea05f054c03880bd0a2203120c8c04b0a8e02f2062c15300e2031490882d50a9e02f2062c19109a6054c9be871d201a00f40f581ef03ca42d48f890e902de4da48d98417047201ac37488e724f621e498380c501b240bc9715369a6fa0aec4da93690a96483a9b2c7410e920cd48d9419182a601c405c80bb05aa0aec90891b326fa06443a4900d00464e2c4d289a324f64d7c81b92070a6a483a817c0710a9614e49079207206e4d7c49e4191a6fa403415d91b30e920644907903724f626949c5419182a64df480682bb05a20b1c8cc803b0e3e46cc8f88071032214d405b920700de40bc9b2829321d1064638f87490176064485a92b1219d06460ee90e900d60f8c0c8537da72a4df490753a1a1d242d44089214a05f1c74817539582be01c406593910f7e484a9c8c355024d4e2e163919927031c7c3b8537d80e24df29bfd36f23a94df68ea87c124264dbe1aa93f6a6d3170c271900d0b3615bc8ea8153173205048ab48ed80864e0c128860711d916863a482a304ed166e2cd868d0b414d963a9806f047213543da930526be461c28280c5035621ca9afc75300de1ed4a088276a6bb0d643b0928ea3230d648c8534f934a49ec2e592f6836305bc0d853358fd21c52990c8f711614c763b28290a5b719a40cd52afa4f64c1a80bc75527e505c60b8854f202d40d619b82fb06fd405e81a92af202d4b06357884e87f70fec0eb52b580d61ba2957c53902e149e649688c0a2c3129c26550cd8ebe4a1a83ec4b720831b54918503b8e3a1dc2817c9a326d907f64d2877083231c7413c417183fa05c403a81912582030405f804502ce40bc0c8c17100ea3b3c0fe8003032202fc022804725b506460b880751d9e0aec81d916a830706440c1503d8e361dc281bc03d255d05c60b8903102e240be81792b5206e000c90f89a10e5a1f2481e417182e240ee2d580028de71c9c9c14171a05e05c495a916a82e340bc95a927903fa05c400182d50b564334765916121e6304410486f2a05f40bc81ad03b0f96000a819c625285540be9619017800616ac3e591888de72fec379821904e212bc62a4dbb80961cc427b44f98d261b920fec1fd09f236ec0ac90309b7713e4961817124f207f40228dbb00ea4b0405e4dbba02e40bc8188003206e07ac80781ef206641f481d921f134220fc39883d7208236ec81a507d80da1ba440888e7208249ec9d790350082274e2e492f689f34b0c93c81fd008a05c400184f913a605642d5916a93a707bc00193170b564334879917922c204ec10483e317124c745e444f983de07ac00185ab219a462483e90f322f201940b7813b0412274c8b0807509f205648b552598952086227ccb8909f21d8492c531d895e086298bc2c300ea02f28cad19522cd36ee1d586110cda36ea97ac2bb00ea464a971c3e30542346c0588bc893831c744e041fda5c63f040f581fca5e719b4a1552e380064b0c0f592db8b564b6a970c6cf04354b6e7f3923d21e54b263149236a58701dc95052b580ee275a8c2c75b0ef1460636a8220a03b15740694feb9d961a72007d37f001d3b3643f88ea8cef15bc98345a58e5a1de20b8c07302e23fac023804b002a07940e981d7095e48c434886890d9e19dc41f862a82e33fac00a80730006461495a81e503a603040b885a5206e487c8c990308b4b16ac2d7918b232645aa0b8c12f040e011c022804b005e000c0b88fc103fb403c0fc901c82e316ac2d285ad23123b347f3918120fa458406384d3255e08e4033893d10e622940b98171022607f40fd8339067624928c2cfeb008a012c017801500e6000c14b80ab03ae0f7495a9185207640dc7e09035255e24f43da9187205e4b0615d9030a30b4ad400180731fd6012c02280ab230a029c2d58fe7026a2dc295ac0732541461695091852312147c8c052a78ebe14327f5c0031fd64a9a957c56f25ed4a9e03992a1203a16ac87951858a32144c8c252958eea20e441f92818fba1c5293ec4ad08253fae9cc807300063fac15d927c9fd701cc0018feb24fb49f42d59030a4fb4a848b552798b9e000a923c6cf2461486e3aa92949fd7) (q (ReplayFast.packedGroup 6 0x4e6c04a808f0a224e84a289206a743003c7de93a10a2e01448fe5451801e3ef43ac83db28024172a27c07927ed4af695e824ca89709bc8f890e91a37105c1f18d1aa893483ca23c7c32425050e0a19156a87f1cc48fe543d8e9a018409c9431867a503604993a7a63e09da1a9d21306a647549d392110022003c7de93b9281950be0078fbd284b04f48ab541d8a660f6aa0cc99d21d14ee6405905d0b6a4ee490353a7805e0044009800f1f7a0a8c15491b323aa466402b8053009e47f485a900d274e481c2d485b5241e41741a7940382ae049a9d3c71d001e3ef429182a92332475415591f1054646cc14b8f4328061d9c82e889b00ba04c418e83c10122099c448873d24f64b2e9d3921486a70a5c909800f1f7a3d0c965900d06a650748cc942524220a8c155851d236647c48ea9419240d5096a0e91990a22003c7de884523e20a7c04591b2a847481ca10c7590ef150760078fbd05520a94a0ad40b2421503ea0b889b0df209ac13483b906220d1c23983ff05190d4e0078fbd00620a5c7a18353240e503c82e805d02620244448889f282a484415182ab055246cc8f891d52332506604187671136505e18e83c104c950560078fbd0262031ca0a9199053646cc04193b98b5e4ee2a0ac759001e3ef401882970e6609a417d80e90ac250448fe856f241e14cc3bc54118a5a13daa07c00f1f7a500c90891d5101650368d9829f281721148f8540380fa0a5c0078fbd054646cc8ea834f27671d9c1484353852e003c7de8f430b52483c2da905d06a6484415182ab055246cc8f891d5233201ec1a7828d05220fe41ff86f9274b09ac13483c124730c442394353852e003c7de8f4323aa055c40591b305360a7c8cc91f10e6609ac134831d06220ee42398353098648e2965d213001e3ef47a193b323320aa414d82a5242246cc8ea91f110161d6c82e92cb06464e9444d5401826e455a9d0c00f1f7a144428d851727414b2e0078fbd2766466414d91b323aa0aa4908880b20ba0a948f8808921d2484c8ab813704124b2c1a68219280205742d7920ea803003c7de82a523e2475414b8b6316fe09245c1843f07094b2e40592cb20ba4e9604193a4a7670a5c0078fbd280647c49d991b305465002a01c297001e3ef41559401a3aa48449ffc31f27854ece14b8f4323aa4ecc18f826926e61be437d83b911360d1c00d828f05f20ffc2395315a62a02429d9c3c127654fd603a80bea7cb211490853e1907e48529efc041074e09429ecc54f00920b3c9cc53d180d60f8c45b53cd8e7a09aa007c00f23a94f26244925aa78f06ec99c53c5859e012403a88b8a7871ccc13453bf928e221412853b9a54a483a9dbc3a7219e247421553b3864e09929d6d39722ad4ea62c7920ea743483c8fe873100d122e63ad8733066b4fec148826b127e09a205bc73f04d5003e45c91b325ea484c05b905d001e4e9213cc73f04d1003e45c91b325ea484c15d8075001e40340228159017a14ec29a92110f82483a007c8b923660aeca1b83dd00ea09e485a80b720ba031c01c833502be14d476780bd018218b40258049038a47f48cc90e909a608dc032816f001e06d219ac0b720ba483c45c8334a6cb0c7c13452e3a5c642d245cc0b720ba22e429c854b1b0b40bc9034bc98092099245cc279216a4d9445c826f016e41749eb91f1274203040f2915721d2105c10483e3199e2f2410c84b3020e36129d0d3d723e222e413c90b5052e0b54163921123321d245e3d0cf0e3e4ac245cc0b720ba019c13c90b50a222f1c907815f27ae47c49d091fd008222e48cc872b05320e9c12888d90f6a4ea406082d524221d24374851504ee43a4903833d1fd21d7c90953a9917246649d091fd0e5614445e3920f02be4f5c8f8829904f242d402083a704a223644cd80b720ba019c0f2915721d208241f181b0917309e485a93a123fa01042698511178e483c0af93d723e202dc82e80670472012416380bd273201dc8749157240e05bc1f182090a2a06c490888b90e6621e413480c7063e40329d0c511178e483c13c90b527424664085858f27294e8613c90b50a222f1c907815f27ae47c49d792150756012c05b905d00ce00fc394829904a223643da93a124221cc4971806920194e869d086e900e643a29d2c5b5240d2f1e288826f04f242d405b905d274a4ea490893ad05ae03048f881e522ae43a420b813b097e08241f18bc724b22e129d6c27926ca42d29d4c5110a32147c90391fd00ee012c9d787e1017e485487481ef102247c29d2c51104f242d416a82d1242247c428c851f240e47f403b93a126cb05649ca503983f2403213cc0b720ba011c0f59039240e01dc29c943b017e057c0ac829705aa0aec16882c7241e403490891b323e24664033871f007609e428f91fd2592189490a83a925d209449d490e884f340e49038077008e07ac29c80bf05aa4844a1d815f241e1f0490992a70c9209e48745039816e417481c9364a717217c8fe536583d6011c9c591b326ca50ec06093d700e60a5c16a82c723e2105c87492112332262c38f88e72556031428c8515241e47f49648625242a13d41d4858f04a200ec806538b80ea0aec05c53658a96483c05b85ab20b940e60af902f8b56483a4a7c07728710cd68d992f50b5e484a13cc1a505760b4405880b52366105c8f880c587c6) (ReplayFast.packedGroup 6 0x42a9bec3a704994af68ea90b506461c5c0078fbd275a47c41fc91b3053e00cc82e808b0a225184908875529121de4448888f05924aac3da919926fa0e9c19b92bca8c3144438b871d0e3e1c6c8fe919928c24852191d0b5001e3ef49d691f107f246cc14f803320ba017419183f9236652149088749216a003c7de93ad23e20a7c019905d00ba223c9cd87b513521ba48749487139e481aa43c08b0ebe02049768770a90b521490791d5216a003c7de93ad23e20fe48d9829f00664174a448891111e4aac3da9487066e4df2a44c00f1f7a0174191d40106454df61fc91b3001e3ef414f905d00ba09dc13a875307c6481c874853326f95216a4291d4a83350649035485a75a47c41fc91b3001e3ef414f90b50066417402e8139011e223c3da8891255652149089487066e09d41f190e9274316ac9d0548787060e0416482fb25fa4662a42c00f1f7a42d401983f923664eb48f8829f20ba017409c808f273626a43a485250ee14eb69d690b4a90751f482e53ad801e3ef482e9401108a48448ea83f923661d240078fbd054600cc82e805d275a024c9cd89a9207647f4a40c7710e2e1c7c38d9199242a015ca31545f8e7e517aa3fc649250d4eb60078fbd0066017404585110a4a147490792070ebe3fa49c290e90c5a05bc047888f13364eb2a3ec00f28023ef2a3dc053124123b639588eca8f31b4c9185477802209aaa3ac7d7073151ce31481a0a8e301340d043358e7e015c19a4a8ba4f6003c7de8031259609ac02b91fd09a61c749c18189030e2a2c43c52cb8e2e1cfc39e92cb23f951b603f840127f5516e029873d079e09aaa14c9790c694f6e02884f4a06714ac81943f987f247524dfc73f00ae13ea1fcc3f9137d4e963c382f887f3022c1a887612852022c1a88761052e0a44008828f001e3ef47a193db24220aac15491f123320ffc1fc93a4a7b70a5c0078fbd01163d0c42291f1054a4664134826b063a0c441c78473205f12c43d949bf81160d443b0905d137e48449ed82bd0022020c03f828f240e50fca2d8895252251b43d887b30f0e12c4a0583dd083a10542148461071e12e4135837d07060ccc0ae902ea8db50a4045543f801e3ef42888517287e1de24dfc08b0ec241740078fbd28da516c288851d137e481aa2dc00f1f7a0174a26900d28e2466401a945aa8e3003c7de82b1063e013c134873f23fa51be01b8094a8db022c1a887611e8651b48cc82b105220a3c00887b30f6212c437d878704d209ac18e9326a8db022c1a887610e3e51a4903816d010651aa0bec17d0c0951ae04592870a121ecaa34d39b1352003c7de851d26d9519e9e9944d80620174a2654658c9214ac7675425a84a024aa31c2c5078e09aaa30c62328bf015ca15545d80be00c49cf463f8c8618fc34e48b5916a09429e9d39b27a5050e0a1920ea8b7500404954598a525142909c71d289d022e909808b0f7e4842045c08b23a9515e398853f28a1515602a92c8a8a30144034544fa7064c1c35394498bf650be2be895b1301508e33b91fc91730adc45c4921859a1ccc1e2826a884f00dc01991fd10be42d21a9c3a9084d0c8e007808f1f79022e1a99213001e3ef4a2a808b201a00c419182c905a60af48cc91f123661d34a11892120ba04c419e827711d64e6c047537d81024a8a490c511001e3ef4490920700fa275ca0e862d241e14848fe885f133a4df485a49218a22003c7de803128aa146c28b920f23fa055c398885f216a0e9ca17808f1122223c95587b504a209dc9e88729066e43a490a80790c462484a15542386460af48d9800f1f7a022c806803128aa5094a1154478e564c1aa11d2130e9a0d4c0078fbd0126223c3da9422a83b1d64a0e54318e9a00c409894308e9712fc8ab44278e520942191c4272332003c7de808b201a00c4a2a8353108a20fc8f8921507521ca412888df11c24a449cd874b10be0c8c8fe474ba3e2466490a83a907ae302c215867310e2345a33bc72b0ced109e0078fbd0116403421394470eb21d2aa23c7330ef2511c9078427001e3ef4045900d0a661d2e903942524261d2c0078fbd01164034018945506a6024c44785b50f6a417440591b328471e9413b53b98a7e1de2213c427063a1ccc28893b923fa134408547898ab61e229dcc511001e3ef428b9422884f1ccc90982690022109c9dc91b2a7ff0e3c20a44278e6609a402b940b24261d348fe808b201a51541a98323111e1ed49e8827721d20cdc19e905d084e483c2d493a1933a481a213c15706fd0c8e0078fbd0062025404785110a2e04c4903905d0eb20f6a045c00f1f7a513c045802f006a4ffc8cc408ba89e51541a99213001e3ef404591b30e9a0c8c44780950a224e84903875907b61de482e8733067a4664a2882768647484c3a6884523e2513ca24815d28aa0d4c3da93d104ee43a419b833d06fe417418f832300f20bc2045c84523e25124a27945506a6484c0078fbd0eb6202c82e9457012a225494885b5240e14cca1b808b0ef20f748cc872f084e0ea490a54578eb614449d0808b0ef2481c8cc87170e5e50dc90a83dd0752094448ec91d084d51560078fbd00c201748d9880b20b922d645a818aa8a71d3413b544fa4260af48d9874d001e3ef403082c923320b4c8f8835328a209dc9e88337067a43a4a27905ca8a3003c7de803511d6))) (q (ReplayFast.packedGroup 6 0x6c40078fbd0b260bb485a8033139d0fe600980cf256e09aa176c0c9036205cc0078fbd28b605e490a871b139e062e01b803123fa403406592b8819305cc03c807d240e003c7de83f9242214742c9808b07be46cc3a990e900c206c4064920f0c1e0f1485a8033012a223c3da827702de461c24c800f1f7a14740d88061078a42d401980950b4e224445983c7242a0e6c0c5860b05d9183e0078fbd02e601f490383f9242200440d8826b0e2e168e39f91fd006e273a176c00f1f7a14743a984d500c208e40d881730202022c3cf8f4507360f141e390b5242a00cc04a8891111e22cc43c87b5031609dc30782ed0b460d0c48386868193003c7de817300fa481c1fc92110a3a022c1ef91b30ea6135403c90e900c206c4080879f1e8a170c37488eb230e03240008891111e4c1428286310c5e06ac0d78d8523fa14f45cb81191925361693d8061047200dc38e887927064c1c2ac86a70b7a036644489808193022c0b983df236601f4903800f1f7a01840d8807921d20fe4908851d0dd223ac8c380c901b200dc29e91fc81b3170c0078fbd0a3a1d4c26a8061047206c47a280951122223c93d93050a0a18c40d5853d10f247f42ac871d289e036498340c9811605cc1ef91b300fa481c3a9800f1f7a01840d8807921d20fe4908851d0dd223ac13b91870b86135411c81010f3e361404a8891111e4c142828631035621e48ab855905da04f40644d85801e3ef401b803123fa403439f94508dd306c40078fbd2736025401b803123fa403439f853d28a1164e045817307be46cc3a990e9001e3ef403081b123e2105ca25898b07c627344758c0d273619c404a8d23006e17548fe853d241d0fe6045817307be46cc03e920700f243a400881b10e6609ac1cd884523e2262c1f192ee836305cc045829707be06c48d943df80f646420d8c00f1f7a0a7c151941482e7003c7de83f9236605cc0d8829b07be014c8cc4323a73626a40dbc7490ee106c62c9800f1f7a417402e832323fa00dca418093273626a40db81b1207648420d8c845036106de0d883f923661d249f241b18b26003c7de905d00ba0c8c8fe80372906024c44787b507f246cc0db83dd082e22dc8c381b0836f36140db86e9257a48c495e817302f2164c0078fbd20ba017419191fd006e520c049888f0f6a0fe48d9808b0daa1b4c0eb8081240e1d4c9c98276836f47c42c9800f1f7a417402e832323fa00dca418093111e266c3da83f9036e46ca6c2d1f10b26003c7de905d00ba0c8c8fe80372906024c44787b507f246cc04586e922ae361496490e907c6082413a8bf7066e40ba964cd850dd2022c97292bca05f12dc3d94d85811612b481746e9a3e2164c0078fbd20ba017419191fd006e520c049888f13361ed41fc91b31b0a06de874898b07c6273437492070e8248448ab8209036e14dc3169384a57b05cc0bc8593001e3ef482e805d064647f401b94830126223c98283f9236607440ea80810c5a481c3a985049b0b07840b94593a0ba003c7de94010116003c7de832323fa148c90887550a2e481c28893850c5a267487483f92366417402e8593111e266c8ab8209036e0f8ca054593864647f40078fbd006e417402e808e864705cc1fc91b3001e3ef482e805d1e8a0154191900d07be217c31292110b26466401a889f28fa024c2888525275241fa44fc71f006a1d2402e8891111e4aac3da891f04a2168445b838908fa0ce419d86eb881a23c4186459382e601543128323201a417439f89bf2066163c6c243df82e60fe48d9800f1f7a0a6c14f82a3233247c4490921086470c8c908817300aa0f7c96492150e360fe48d98749001e3ef4151905d00ba022c312942b0df21bec39f91990b26239c2d6d33104ed164e0078fbd00624aac1a9825123e20e6c2b2c1ed03390f7e1fc91b3001e3ef419192110e9241741518511289a223c3da805d116e4e6c4d4856507be47c22b8c705288515961fc91b30e92003c7de82a302e601541f190e90ee205e438f871b233248541e7947287bf0fe48d9800f1f7a417419192110e920a8ca2691d5273626a4a40432390be05ca0fdc0510b2613da0b9d05d001e3ef402e83f9236642d401993ad23e20a7c0b9812f011e042487491d5064648440fd93a1241d0c8e85a817323aa4da40fdc15d272906c63a49207133a4842084c88f13361ed4448823927a20f8c0b786f104ea04240d84173801e3ef482e940123aa42d40fd81730972003c7de93ad23e20fe48d9829f0066417402e808f112a4e6c94889a907be466419191fd08560e6c1d592150e7a099c16492110e92148c81d432380ae0c8c39243df912a4a441d3842a86470e6c21541fba16a003c7de93ad23e20fe48d9829f0066417402e82fb23aa51f4047889125564df48cc831f274505ce85a800f1f7a4eb48f883f923660a7c019905d00ba0c8c37386eb257a483c09c808f1122223c95587b504ee22dc8ea833706720cec1ef838105f605cc9be919882e7003c7de90b500660fe48d993ad23e20a7c82e805d0272023c448889f04723d1417d831f201a031c07488790aca15c40fd8173125e16b434352bd86461b9c85a800f1f7a4eb48f883f923660a7c019905d00ba475495e809513a2224419b889f25560e0c1c082fb26fa4664164831f2422403438e80c7026247f407485610a7a) (q (ReplayFast.packedGroup 6 0x4dfa10ac7710e9246cc1ac946b02d9050e908800f1f7a1d1c28e8215005e00dc019803123fa42d48068143062e07b41ad4143a422003c7de851d000e46640d889a92736050a1adc0072332003c7de92110a3a1d1c18b8625078a067218bc00723321cfc908800b036205cc045800f1e8640f490a83cf0c5209b418f819d05c201ec18b4327a73626a481e41438dd2050c000431781961cfc26d823f005a05ec0c6818f04da26fc193831701e611cc1ad8126879b01ec9ae4215800e46640058215042f46cc15891d4842b48440078fbd0a3a001c8cc82ed111e08543da800b0362262c10b91f0842b48443a3800f1f7a1474003919905da223c98285050c5a43a43da83cd2366168410a91f10016085e16291d4842b0cdc0d887b52366461c1ee817300f2003c005808b083a0b849b7900d0f6613f40ed8215042e219a27ec17925c50f360b98079001e3ef4908851d05da022c9ae8359079a42d427e8023038e04b227ec0072332003c7de92110a3a05cc03c84fd047e455c0fc900d009e032c093812d257200b40a881bf0aa228d21e6c007233206c40078fbd242214743a3939b135240f490a8053079e05e4a34871d28e647f2176c1b1001e02547de4007a42206c40b9810101161e7c0078fbd1e8a00d4176920700c61474003807b23660254064c71f006a224444792ab0f6a247c12885a108fa0b9c0644007a4220bb490383cd201a003c7de81b10a3a00d4003871f036251a21e6c17326fe022a176c247001605cc045800f0ebe01f494382ed201a032c9b782e305ba4d741ac863107fe04b4369821c860705cc03e808b0ebe4a1c1e683028c634d741ac81cf02590f360458173031606c40078fbd00be0f3404942ed81161d7c0b9807d25da003c7de803503620bb4305c8e12736001a181c64921d10bb6045817323aa1d7c03e92ed05da0c0c8d94007812a001c000430382e6022c03e935d06aa1d7ca3542eda422003c7de80350362247c17e83030e3e0944045817302021e7c7a28061019223ac9cd942481931d2403085a1116622da005c1b102e60404045879f001e3ef47a283df236601840059199006a0324176807d0c16024c448888f25561ed431891d527ee403437992110e921c7c48f85a1116e094418182fd11670e2424c85a28de7022c0b982ed0c6201f48ea93f7201a03240078fbd07be46cc03081b10016466401a860b0126224493d818b0a6614b4a11920e8c6303240078fbd011605cc1ef91b300c206c40059199006a182c049888f0f6a0bb40c583370b4214dc908460b811605cc176818b079b0f34298920e879b05cc03e808b001e3ef409f937f20190bb690382ed001e3ef40059199006a06c431888d925fa0bec305812f01160f340b946318c1604bc903808b02e60f7c8d98753001e3ef403081b10f6a09dc19b81290f66183e25b93e28c17481c176808b02e60f7c8d987530192003c7de800b233200d403081b102021e7c7a280931122223c95587b525fa09448c382770b4f11f41c4849905ce168e43d859391fe0d0a1e5d39b13524db2176c2ed0016466438f92110e56150c8fe42ed85da48441e5920f01161d540b983df236603240078fbd0016466401a806103621de438b873123fa175c04985c9255e22421e5c08b0eaa05cc3bc86fb24c20f2c3d8812f06b617dc1fcc6cd10cd0bb60d880c902e6002c8cc871f05da01e487487cb241e0f2c09785f326da158400591990e3e03240078fbd006a06c44d2945d24f64034983858f23f90bb69b4800b23321c7c0078fbd006a06c40b9808b079604bc17688d925fa0bec1e6d1d506aa0dfa176c12f001e3ef4045817307be46cc03081b10f6a4d7c2d080cf05d90f2e064817303622e5c0ab91d485db0cdc005808b02e60f7c8d981b1025e4d7c8ea80cb06fe0e0c2428332819305cc045800f1f7a14440c592070a3a0324908418b80fa2392064c08b0eaa50fa005c08b001e3ef4064800b0a222394903851d24221d54399877880170324045800b240e1d7c472865f250d002e0c5800b27c9062e0078fbd031642d4019800b24221ccc045817307be46cc3a980c91e8647c42c989d1066e0bb4011801502fe04b41358269042a122430542ed811605cc1ef91b30ea6003c7de8061031642d401981b1012a223c98285050c5a1ed48c383dd112249ec2c9800b242203240eb82ed23fa0efc9f042ed8e66015c17643bf8c221bca176c54325e5062e00592110e66022c3aa80c9001e3ef40b983df236601840d88053124209ac2c983bd079605e4176888f03160252176c179011605cc1ef91b30ea6003c7de806103623d0c3da9305230e09dc28283dd066e18b40ed82151b7a11ca005c00f1f7a06c4176800b216a014ca2d83c5242a09ac38d85a280170bb4045817307be46cc3a984d5001e3ef403081b100660254448888f260a141400583c7242a1c6c4e7400b8d7e003c7de803324f64b2c045817307be46cc03081b102021e7c7a2826b00ae013c8fe900d0e3a4e0c81b8a8b0bf6002c6c242ed811605cc1ef91b30ea603240078fbd00c206c47a191f10b260bb485a8033012a2744448888f27360cdc93d87b5260a26a496591870a0a0f74316903d242a169c38e91fd00ae09ac13483bf079a183c01183f9042a076a307c1731e8604b410a860ba2ae11cc18b90388b4f) (ReplayFast.packedGroup 6 0x2024676547d890610fc265546b80f60a32a34c2e70f1e039c186544b85ce09c419f4d2b85ce04441a149898956132a1fac98914da0fd4a0c8d2aa717129c1b984c69a5711346958d978956359e24384ca9a57113406183731a56365c4368d989a572a2c24f844d2896359c42487a305ce121c1ad84cb2716119c11384811a561fcc42883d507a6064c6dfc73904d134ae69588b11b7d359e1138d66a897089c6ff54198ce626228bfc249084245fa976c111123b0d0c48e85bca44b129c91246458e0a1912972c2e70dd54abe3ec8604a51b100403f928ca457120c2655207a68e2172676c1af10ba48ac1094ce999820d0a672c441099531c623e8389084209241d7944b061d262653683f525da4b9467280c3086a112c62a8c11093626248fe8c7099cf1ce41334989946a28cc4c44ce5a5ca121c9078c5509364bb41bd8c1106e628cc51a898918e3309461b8c7505ce09c411386c90f4631cc19f890313ba2174404865b18e1333e40f8866998323544824cb184920c24651c459076129b61fa8ca3090229b2649c2670e7a1ce442b4b8986de1332536cb89255e336424386b310a6324c5368cec992712aca114a6d94da21b46754a6d97124abc66c84870d66214c1fa8ca314de29b44c48ced192632c490382e70f4e483c32d87f3199e33a466089e18d822782649ccd9090e129ca0c4b89a55e33642438a6f14da339467389d9171233ac4c486af19da214c907865b199e33a436088091926129ca11c8430995324e65892070f4e21725c4d42319da339c47f92af19b2121c1fa8ca3241e333c24e8bfb089a030c26584a719620b9c1188b8906f6324c13887a3067d508e9578cd9090e508aa30c6b1090e42d2a2ec6a30f1e176ca21522586e64892a12c2e70619339e1fa8ca30f1e23cc45683f51946039c9578cd9090e5094a2e88530d62339c7de8bfb087e3302a2ec3f519464abc66c848711e6039ca12890b0fbe2fec20e835b087e11246678cc119260e2412483b0a84b132c25394250619512e48688f4a55f4abc4388ceaa88715542be542585ce32c2957c673255d1b2e36586e487eb509425c83f5256d50fe143936087eb50941fa8673046633aaa12c3f519b25094675823117f64e8c5c4542587ea50946768cd9090a1abc81c88551962481c3d1879b19ca1aac35788530fbe21243f9920f0cb61fc46608ccf19d2339c23f86c10bf620240c4885d13b222b44b78929040a15a430c46318bda18c2a12c3f519b21214a11c4ab2833132c2268bfaa82b0de4266540b887e030a9f0c6af091a1b34258885510ce21a43c993e081d703bc075802ca80b1cdca1543f5844a0fd49198c60a80312349fbc6af10a548ce3399232a7cb15542bb48d1922e23429f1c761051d4f863ae84cea75b0a6c8cf53a9919625d29d1c37925dd4e8625586cd099620dc43352f3889a132a1fad2f307ea030c1bc9395844e088c5ed539384aa0f4a1fac44d07e940e6242836b20714e2e1138dd4a6ff09c41f8536f8aaa16f29b4c19707a94d761f7820906894cc603d802ca5e719cc1fa52ef889a030a1fac3f506f24bb61118b7087eb0fd4972c22718e50fd624291b318ea088c5b887a1099a030c82e84a5186e315408883f4a5c701c409643f5883a128c220844b0cb6311c6088c71071209c40d7880907ea1bce1a2890312310b2e16586f2a5974a642de52c9894a4af621a84c6a56f3184957c22517f548ce11382251bd122c61c4827111624856481833e93c32124404838913c1483e252920ea4231294243920f886a132a903c4a1094632c28fec48720b936f62598dbca3f71d8c9c251f18d8e06bc27f929b04254756236832ca36712ac26651998d0215f28c8c4410185455e3f98852a1d324ac4ef500d81ce403285ac7f110a527864f0885ca0bb0dcc81cc4a7099940be1d1840ca01b13947de874b0af53ef623e86a701ce3d160c482049b7b04749234b6988920dec0614a8b86f64d2a490c75b051d2476483896a916715f43a5c95b118d1bce02480be8dd31cf413346318abe1a72314c435018513f63fe8414886709f41ae442b8e66099a213c08125410d6e25284330995085e45588d2842b2da40888b6283631cc4a02417386a60ea448e41438e5e1cc48fd408ba7be002e46d8000800f022c0b9800b000e085c0c5920702861d4c8d982bd23a9050e0a190e923aa003e0458173042e062c9038007001606c440582d3001e46cc8f8888f0f6a262a0a1c215084e0d6c0458173042e062c9038143000e002c0d881010f3e3d1403c800f1122223c95587b525fa094423e91d510160b4c9b791b323e240348c38277073a0bf41f085a2842b10ac85a8427042e1cac39491fd28aa4852007c00f06b60852007c42b216a022c0b982170316481c003800f1f7a145c9c5442b884e0d6c00381b1108a20fc8f89215074e0d4c46f92910e9610aa213c0070016466416491d486b7001c00784271f790c5e03c923286071d4c13b42ed925a25b430c4217800e1ddc005421585da050e003800f1f7a017c0319418800f002c0078fbd000e46640a18061042d050e0a1920701161d7c0b9807d25da003c7de8317201a00c410a939b06050856908835b23fa1c740a1920701161d7c0b9807d25da06c44d4821486b7050c9039211011605cc0c5852926d10c5e045817300fa))))) (q (q (q (ReplayFast.packedGroup 6 0x148c95d8ef7206e04fc9fe40099aca3bec193856500b200bc724800508e21194004851129ae38a429185250a3a3bcc77b8ef500ae16341958ec109e6536c12888e1273619ac053c7030f3900266b28efb064e392434d868f0012012c024804704b63bcc7608e751dee166481b856f128e22148678eef03de304c0578c6c8013359477d83270aca00bc7248e2900121c5c053840f1ddd1c5e32b80928acb1c7438f8ef300ae3b02207c40f107a3c12207d39b13521d143b840a7a73626a444892ab24f6029c779871d206e3bdc3b887430e8e3bfca648ef4814f015c02a8ec1219e39d2004c1f503e6018c030805f1dea3b74746876728ca3fa432481db081e3bcc77b8f050ade002202cc327005e005c00c8d651df63924002847108ca07dc0f987170df21cdc39c87351de60cac7608f031402029c71480590a46159430381952706251c44c888506a63bbc32b809300c2017c9464a9b80c6018402f8ef51dba4fc474645659df638a42918ec1153623841288353073615947774a9ba7364ab433b93071dee0384049806300be3bd47f48e8c814f3c0c7608ef308ca1a3c2378699008e39d431583d90c220eb46898d47014e037c5df4a019d823bcc78184650d1e11bc34c82a705523bbc71481ef008e39d431583d90c220eb4625432783ea07dc500802d0dfe53646b28efb000a537c77981f703ea280401684dd1dea145412d8e2928263924a718f03064e0a5c15582a905463bbc7608edd298e09aa193c4dd1dea145412d8e2900c61d1c01e8ea1027a0c9c0494a01800a5364a6f8ef32826359477d8e4908e2119411f832b1536144428a8ef529920f6c77f8a011cc12a6e77d823f1d82090476e829d04b60b7454a8a8501be039c4f685eb1535538e77d94df1de61c74724803d09ba3bd428a88431dde096c71494e18556273a12dc1f30a96096aa6fc7370a7a53762c684f6a9b718943118e75075a3c0aa6ccef71aca1f2c77d54d594f2089458d541383ea07dca09541b9cc216d477f52a3a5463bd2946ce8d251a3b72951cef70b5639826b2c4650d1e341641f8852940316d494f8ef491bb07d4235846f03e6074c0ed81e70825096e1fa8ea0800b280412d8ef300ae012c7608e29000a0aa41528efb0ae72114777400594023bf4724825b1de6015c7608305009638a4017824f11ba2384450939b1a0a3bec6b28ef70ae604fc29280e9000a024a335cfe907b619aa6b2cefb1c52359428e8ef529921ee477f4d659d82182c7144d0588ca1a3c41f88568cd73a347308131297d182e305824e84b7392477e8a0104b60c14760805329a9195e09e8ea084b71a3c34d84e30b3e392477e8575140211942388331254601240298e29283653647778c270cae351412d8d05055620fc77d46579cea19ac0c48d651ad2148c28b86571df6275c77a54d9a8361cf473a83c729723514166866b1df6148c6b2541b9cea138c34786991e0618aca0d52a38d1e1a6c271859f1c923bf4500802f08ca11c419894d700b253647148ec10aea1c8c77782a5049e341447082e3255a4c1c288851725463bd2a6cc1ed0aea309aa6bc04729ab39d40fc8ea0a9a738d402394d19d02533e0fc8eb2a99b07cca65c3f51d65532629888e4a98f10bc9fd54bf80be023aa5ec5110a4a062c793466b831235a43358c26a83718446b4538fa71e015c0258e24a71f38b40248ec8880310049c74ab79d92145c7654a578c5a0f7402f941a8c8f191c20a4a0188ca11c4198869b03ea1a3c0fb81f31dfa39245008ec1060a2adc2ce859f09b600b4120870914ae3b74a5e8297297e093c77a88d90ea601bc3da8277066e04b4a60c1111cc152f61208edd0e121c04542829d27723bea55bcec1060a07d40fb94c10ae615d477b8ef309b600b412087011dba13dc2a0853f1c520b7414d8a849403392477e846508e20cc434d81f50d1e07dc11f92b9298600b42cf8ef3052e13742ba8723007a3bd455b80df1402531c5939307016a251c71488992979531e28a85171df60b3c71454c383ea07dca6154c583ee07cc096926d066e04bca0654c384d208fc37f802ca98307d40fb8ab5156e00b2a5fd29f0a5e14b416e54bd80c6024a1f4c2e710920c3437588f113aa23f442e83e9067d4bae358848b25d552ee3b3833581060cd2a5cc3c704cd52de0738202a96b09f421b82e0a967171c35180e704061d2ca574937922e24daa58c7850d390736121824106b907260e481cd00590f3e1e7949ea95f1a8ca2141cf895e1b4c0e7821ca95b1adc35d8dfaa9571a9411894a2a95312bc0df821883831b4c0e0821a8b7316e4a53c88912f9529636981c10439265e25781cb04310c3e457899686170c3c229830aa947120406f8202a56f08c4919c227170d47de11889f69f6b47dc7da851723fd29b6509822d14891e064378c7487eb29b41fa92b68abf1e042af4a6d87ea48cc53654a188f25092a4fc73d04d9527613f82d8a93711641da45638d06158c30a5499896a0d9640e86d110cd0d861b2846906c122ce2aa88b2a92f17ec496549584fa105aa49c6cd292312d4434548f8d5e2182a46c7a7068550663578854a46b1e9c91a885ca72b1d9414743f594da0fd4a0c9394a9171e2ca405489894e0dfa9d0c4870d5e4e844295487890e0d6aa42c4a72907121c9795481890e2152676c6c90946) (ReplayFast.packedGroup 6 0x7d40fb92b9242e00b20a1c1f503ee050c68e8e3500ea02bc95c921789ba3c7c2898f289a3b050c0fa81f70a3614847948f1f01064ae20a1c14300f6020c54ec6f11cd927fe027869b0d1e07dc07e82790b2d0f7e1048eb28287003c72c804f047e07d40fb802d09ba3ca40a182738b5639b20a1c00f1cb207dc02785c30d1e1a6c0fa92b90b2e08fc01684dd1e524cf40f9814d1d660fd42a883df01bb16a479f400f81aa003c736814301ba27fc7734143828609cc71a85c30d361a3c06a859d0a2214840858f1e81bb09cc71a826f01ba0a7ca888f11028651eca6840dd828608fc1398e35027e003c73685c30d361a3c06a859d03ea07dc68e8f3901ba001495c82c91e3e15bc54e802d00a6534206ec03100c2024c44793050f6a224413782390d361a3c06a859d03e601f403c8f291d2a540c26a8753230e141416681af0356325406e88789a3b09cc71a813f00620184049889124f6050c2e1869b0d1e03542ce90371e3e042c33489be828709cc71a8031027e003c70a8ed502863ce429282a91a3a3b9c03087c10192024a68ec00f1cda03544ffc07b000a200e1a7950a82873b544ff8f1f1a3a1cc426d82731c6a170c34d868f01aa167434a846f0d32144428d814309ee04ac79492170022005c3ac88030c464a0268ec1f30a86532a4ffc2731c6a00c409f800f1cda148433b8efd128e202c44c8ee700c2253614d809284e7003c73680d503ee07cc038894d000902be0fa81f729d9003e2e1869b0d1e03542ce81f503ee031c09a800f1c6a09cc77385af0b563cfc79484dd0ebe01dc68e929f1e3e14ec01e856f1e7240dc4a088a101d20bec057802d047e27fc76a9519016a0a7450c40af809254540574d1d80ee012c5cc852f0e0213da139c00f1c6a035403a800525ea09ca3a8c1f91d01003e06a800f0ea2002404186f08ea309cc68e8f11001e00c406a81f502861d4414b82b1057a513476a8f3911221c7c93d92ab04a219dc1a990cf07363c7c7a08e8100aa51ca953c75b01064fa268ec00f04e60ae43a8c35127661bc62d58f28801f3b9c007829f2a22211478842738b5e3cfa007c0d50b5e3cfc0a1944d263e003a0a1c5c30d361a3c2ce85110a3614942908f291e723c7c39894110256004432a92a6801f031c09a805d1dce16bc79f947f1d2a08e401885c30d361a3c06a859d08d611bca268891111e4e6c93d92ab2a3626a42d58f291dfa1d7c13988b7270e1bc43a88f3910f2003c0b7883b1d023c4420881431daa0b240d88d1d0ade3c7a0a1c5c30d361a3c06a859d0cee0d4c78f814300aa5042139c5c30d361a3c06a859d07c609cc1f68f11001e20ec79c90371e3e547c9c08ed4aa3f14ac085551d8a361494794899d1e7151fe2d78f3f0b563ca4040875f28fd4e9e9d3944caa3708e445287b504ee09d408986f1034e21ca338c6710cba4e12a8cc0a50166545ea09929eaa2b0a7476a55138d920842a88cee705463ce2a5ec51b2979543e13c8ed4aa1b089c66d550b83ee07cc03d812caa0b34941128c98a56f07cca8281f3256d542677d851d1de939967378e6494db07d40fb81f307ea02a4059802d03e629b451653b381064ecaa83c8f7127139be2d785ab1e55399e76b82a91e75399634d86950d1e1a647338e6f0b523992a78ce6b29e23cbaa82c233044a2e3a9e5c1f5279553064218852972b53045ca55039dce3a547948f111e621d4c28d89ccaa0338bc28c8fe929be38c2a7fc75f27e553f67f48e32a9f7082471154e78efe1d84235846f0e5a539c9918819082953e675080091c9204f40998e2900e23982a7bc1f313d608944fc54f58ce617da95bd2b717a953ce37f87010059537676b85b51cbd150639b804b0a82537273fc1f91cfd3c6628c851f1e3153c62d58f26a9870124a6154ef8eb61692412c43b038a209420a4b9983ea07dc26d804b00592e4e2898f1c815f02bc0548b9901ce2e4aa76c23f009200b2274c1f503ee4a7495c94d887bf0adc1ef4187a4f621e40c384e8a9d71fa43ee54e78482539aa74c8451c55539e396846f0d321dfc38a884110761f72a72c7e910a5538e0fa8053078a07b40cc4bbf8a7a2efaa6dcf090a2e3c1aa6cc031006e393aa6bcd61044e3282a63cea90a2e3aaa9f8c5eb24d94c56232846f0856530c02983d4a5771194237875b056e10aca6193fb0fe6014c21783d49333266413b529d806a00c472252938a22145c4728f26879f014c1e7528d88ca1a3c81dc83510a53fa671785151c593d1e238846b03ee07cc096929d07b5351e448808e9a274e6c4d4903a94031cdc5004c4b8a7a16345dfc62309e52a6e43387ac9403163404b47458e8a1d843ae8eec8e8b3d1c3b28ee88e2f018c282466b83ea014c0cd46578efe4c8a207c1f30803285c1128a30864f0a74760406d8e6e537202cc77f10d100266b28efb1c9207cc193800900b23bd43a3840f1c52012c0248ef31d821454153829d04b63bbc76e8ef703de22f481b84011e0a24f4746930500da18cc282440f852e00bc155851d0546018c7778edd0a0e3c1432b81e71d423a3409e840e8caf018c01781f30cae1004746840fa62a263202cc009064e00bc6b28efb1c92103c02c8e28881f00241938d651df6012429c8ec1053a4a4c76e4059852e07d40fb82a905560a8c7608eef1dba4ae454d87671de6)) (q (ReplayFast.packedGroup 6 0x3c79882d71c6a189c378815f1df91bc60d282cf1dce02bc78f800f1e6211ac23781f30286030472c8eb3041207e474081e91e2210441f18b848c4f02bc78f800f1e620f7e09781431cb204cc75942d7815e3c7c0078f3105ae04bc09881431cb10b5e16781a5000a04040438085015e3c7c16b951103631d640d842d783e60b5c1ef8b7c85af3bf40578f1f001e3cc4232868f02ba3acc72c81f91d02515442b42cfa99a02bc78f8005010601d47948e350a3a3ce4398875b0ef20af477e42738f6a09da057c1f3299600140088021015e38d42918517006e3ce4794931f01023b9c74a82731daa0a6c422883f1e223d041f1817284e71d6477e80dd8e660b243bc40af89c60014008800f1e621a6c23884650d1e01c403a807700e639b479485151e7202bc16793c301ba167c198815f0be503766dd8efc815f3a540078f311d660824773847108ca11ac23781f703e63b540578e5902b60b5c07a8f1108220cb414c83e305aa323a057ceb303ea119423781f91d0207ac0cd81990c4e21141e9400581ba3ce41398e59000a3c7c05794cd0a46534a057c6f124da001478f86f104e6396406e8f3908e207d423281f7299a14542918f291c6a1374472802d015e0ccc73682411dce11c42358f3f06ce0cf44f7875181be2ab2002c9fb1c6a09cc00286f10ea202f41688f1103ee07d426d802d04823b9c06e8f39275e50ec92f8f411d02204474a49fb8de227ec940d26d1cd927ee0fb81f509b61d4401682411dce1bc41398e5901ba3ce4238846b020204c44fd851d1e52239479f8367067a27ba449c8a11125266646d90ce8ea301547408273299e3962378c273000a396406e8f39001e3cc40f9815f1c6a3acc1fa851d0a463ca478f951700aa1d42297c73b177d09ce06e8f39001e3cc423881f508ca07dc0f9827302b6057471a8eb307ea148c78f92b900a2163c98d427381ba3ce40078f3103e6050c78f8273008a38d429194ca84e7037479c800f1e6209cc79488e51e7e1d0c26e81431e3e1c740fa81f7282603d498f802d07b60bec773823f1cda3b54033833d00860a744cc427381ba3ce40f982732995050e028814284e7003c798851d0a2a38d478f80450287163c99e40dd801e3cc40f992a502863ca471a86f104e60a5c0078f31028638d49528f2900c607cc72c8005057a3b9c3a9852f24da39b406e813124864e9a297c273000a0af4773800f1e624a9479481f302ae3acc06e83f484e7003c79881431c6a4a9479481f703e609cc002852f1e3e1cc49dc87551e7e16d47368157024914be0f9852e84e7003c79881431c6a4a94a2b8f1f03e614bc79440dd801e3cc40028e6d250238d406e815f04e6030433985f8a50301bc72c81f503ee13a428b81311e3e211495c8a9c9e8704f47594a9d9daa0a6c788808f1122223c95587b506a602647a0889f906a3d0a378d4571e3e14be28b94ca84e71a6c23881f508ca11ac34781f70b3e4ae439893b906661d543ad836706fd050e34d868f01ba050c002815f0322167c2f9414382b6011405e40dd88e211940fb82cf05aa0024196815b008a03d2007c0dd1cda1bc4953800f1cb201440a1852f00ee545a0a1c00f1cb24a9c02884db01ba39b40a18ed51c2a38d401a813900ba2a74940931f1dce09cc788938701262244447889f25561ed479c835301323d044198f42a70f09cc78892a709b6003c72c8051153a4c7c7738e3525020374736805d0272050c76a80350a4a547479c8e950e6240cc7408109011d09ce71a82730a4a211479c4273a54e136c0078e5900a22a7498f8ee71c6a4a0413980dd1cda017409c81431daa00d470a8093287a227c79f8f390ebe0b4c0d84a9d81ba2a72139c0dd0286003c72c85c308e21194196816904e54c7e0fa81f70482020c01652a781ba39b437881431daa3c7c39580430b861a3c34d859701ba39b40078e5903ee4a9c097931f1c6a148402e9281012627fc44882fb24f64aac07e938304a201340c48e80a63f11c423281f7008a056498dc32d01f94a060a192811da94a9e2e1868f0d36165c78f80dd1cda050c76a800f1cb209cc99e82fb008a38d409c852100ba27fc940c29b05523b9c9538f3893ff1cac021931b25f903760a18ed5001e39642e1869b0d1e07dc0f98efd029e09cc17d80dd00fa27fc0918f1f0b2e0cdc1aa834f00861cac99e8f3f1dce01143a68e35053601844ccc99925f9037677e800f1cb2053c0f980dd1a3b0d5409440dd81ba3ca24ffc00f1cb201442e18efd029e09cc0fb81f300fa048ca09835506d23cfc0d887c11e7109ce34d868f03ee03ec07a80510b2d050e0078e590b861a6c0fa868f03ee013c0a192b913fd050e0a18f291a3a09ca6ddc04f03ee0c7c0ac80f49a3b003c72c804f03ee3bf40a7831f01e927fe2cb89cd01f9050e040807d00ee38d402d800f1cb2170c0a189ff139b0c7c77e41439cda04e474a8d1d02863b9c6dd8f390e92273478882c51df936ee1648efc9a3b050c773800f1cb2013c2888d1d00b636ec71a851b0a4a1484a8e8f291e723c7c74a807d10be4f3c7368e81027200cc9408297059a52fc0848f10a5031ccc232846f242f21141ea826a9b773474288800f1cb2013c232846f00ee3ca428c85131e723c7c1678733278636ec42f93cf04d603cc16b83d49a3b003c72c804f047e) (q (ReplayFast.packedGroup 6 0x202c3bc8e630a9a14ec7378f0a859f0f7c0fb81f3059e398c03888e502490b3e1ef829701361c5c70a8f0f1dbe36ec23881f508d607dc08082cf00e60c9c4f483251c9a04cc72c83671e260cf44f889ef03f200b40238e789cb31cb472c49e988ca11ac207c4cb07090c9e0af8f0b13d20c9c20749e982be3c2c1b69017081d0b3e1ef829701361c5c70a8f0f0e5a0b3c0af89e91cb3153c4d049e99e16103e2d78f12864f05640af872d134206cc2a392fe859f36ec1ef8e8f041211bc23584110202026c0fb82cf02663934022832501e90b3e04d83df052e1c5c70a8f0f0e5a3b7c238846b03e62e144f489eb04e20fb45c08f1706ce1d5ca03409b87be3bbc19382cf01360f7c237846b081e01d42088071002236ec23284c71cb239840f982091cda53e409d8a9d1ded39b65c3842317090b3e193807700ea01c41ef8e6d059e39847778ef50b6a3ba41508f3a859f0c9c03b80711cda0f7c16786279cc63c242da8f12859f1a54207832700ee1a6414b82cf0a9a16943ab86511b7607cc1fa80710c4e3982736c77f059e36ec23581f3064e01c4238807506ba01dc20786950d321ec404e87550ca239b42a583f49cdb0c9c0388e61059e150403b83df0c4e29b67878f090a2a3c1a313c32700ee01d42078dbb03e63bd472c84ff04123002167c46b064e01c4238807506ba01dc00882970c4e03040b388b5059e3bdc80b8e64916b1ce419482688c4f36ec23583df08ca131c19381f32682027c31343279b7611ac1ef8465098e0a5c0048045064e02fc05c85110cde19765368ed51cd90c9e0048045064e504c14b88b503ea07dc32e802d04820b3c74ac54f0ef119766dd846b07be119426381f309ba2e4ca7b80b307ea3bd427f8e951d66197476ac225044e2c7a759c225162d3a560f98e6d0cba29da5c9c1f31725103e6dd846b07be1194263829703ea07dc0398009008a22d474a82cf048200b40f2840e9d2b01cc0048045052e07942a780be9d0306245784e6d83e636fe535823314f936ee6df82971b761d6c2a785a49b773a7c1ef8ea5052e0a646dd4e59852e3a2c14c8e8d0e2e3a2271aced305323b9270ace15054e0a8475f4e159d8a0a7476f4dbf87be0a5c7528eb1054e36ee74e87171d412e4e111822f14d52ab611892b6953b164499e49fb83e628241118a78939b49b4472c14d02a6002245ac3292985227e5c98f268e2f012400746f1a6824bea338c72d2841189e33792b6880707cc9a2933687bf210c1e5c4650d1e214a193c1f503ee53ca16bc4650d1e1e7439a8852859f3bec1938edc813b1d743d84069801201c403b92a2801f0c846df4005801e3cc400282cf05ae3ca403180691e3e027476a8043000a14440078f310a923ce41548095013a3b54002800f1e62152479c82a905ae3ca40348f1f0e5614441e542d7800a003c2988f3084e7055c936409d800a003c7988273013a014c74080491c6a00bc0348f1f000a144403183df077e3d0416b888f260a100c4c6889e880702740348f1f000a003c79885491e721c7428880491c6a1d1c16b888f260a1c5c316939b135200440fa81f31d2a074c0f38f1105561dc216bc00505ae02740248e3500c600bc288809087bf001416b809d009238d4031802f0a224ff216bc09d009238d4008804f1cb204bc0989280813b00140078f31013a152479c409d800a003c798809d059f152c71a409d800a003c798809d04e714c4794409d8ed2027414b951105563bf478894e31d0209cc79f85b5100639b2166c73d28c509ce0348f1f23261d841a8807f051e100c74a83dd000e05bc9d8409d8e8e01a478f871d000a144404e94670e8e003c7988e6d04e6055c77e427380c601a478f8037000a1444139888f1e86024a139c06303e61ed4936812900f60cdc13b8ee6813b018c0348f1f006e0014288800f1e6207dc0f98e59013a39b40a880f727e2158403d930702523b9c49e80af866e09ca04ece5900d23c7c0028511001e38540fb809d025e273407a409d80c600dc0498891111e16cc2d8927b260a513c38b4069800a003c29e8f30800b003c7988005002202bc78f94cd059e3b9c0348e6d00fa01c403c8f291c6a3a5428e8f3928ae1cc442f93cf1cb250ac7408f41013a00c4303816f1daa0a6c0a1c729075a22d2034c2cf1dce53340578f1f000a016c008800f1e6201a474a8073010238d4794851d1e72515c9e78e59006204c404e88451539027642f873128ae1194237921708e2119423782c9059a0cc41ea872480d302bc78f80050022003c79882d7013a38d401a80311daa396439f8068813b0b5c0578f1f000a00440078f3108e211940a1809d02b6057c72c83310076543a0a1c00505ae189c0578f1f0022003c79881430de23964050803915590b5e0578f1f001e3cc41ef82d7052e069408082cf1dce02bc78f800500b6003c79888e5028639640638eb31b76028471a808513f6223ca8d833d1e7e1d7c33885f69b77003c79880af1e3e050c72c81f91d02001400893ca93f7001402d808e91cb0b5c16780af1e3e0014008800f1e6202744fd88e4955b4f2c74049fba8ae01a40ae873f05b92396002805b05ae0a5c04e8e351d66023c447899b059e069408080851dce02bc78f80111cb2058406383712a360cf479f875f270a1ec431686fb272e05bc8198e8085af) (ReplayFast.packedGroup 6 0x11c4041835d00b6026c00283cb29fe02a477f8ef31dba398477d8e490a4650c2054c52901510f2e77d87cb1ded02a62c6810a81370014054840301360a5c283840f00121ce400884e904d60f1c1e545079df60aa4760409b813638a2274cefb05563bba201c403013638a43ad88451dba0a7c777440388060a5c207800900221cb4135884508ca11bc41f83d50b4a19a433a866a881f013c45a4403813638a476082a50ae50c9e3ad919306a2008403f94e7051d0b3e2d78e3083db1e846f040a98152001209dc325015b164407d40a981360a5c232846f027602a439c800f0642014c13383d5107e07b440180ac83db19747198e27054238aa056c0ad01520a5c00780110276026c8c982cf03da100c1938f0b05563cba201cf1305563cea193c5af1cd60aac73142cf86424aea054c13b015a026c14b8327100602a47188e1d1c560b3c71994ef0a6e16ac71740a9815a0a5c04d813b064e200c0548b931cc63c2ca7785370b563c22054c0ad052e026c09d832710061a6c34a868f0d320a94054800329de14dc7f589e9243d0c9e1938e251c4e0a64715413b815a026c20188450275100e14b89a082770a5c09d8803081e464c0f68e6714da16bc201440f8276020c2078e311c5e16ac70e440f94da227c2d5840380060aa479743df825a058a0f6ce311c3a16bc71b413b93de1c5c71940ad83da152432380ad013602a41ef8b92815b02b40f685eb0a6215243238157052e119434787390642025c4728627055604ea0f6cb990c8e02b40ae829703da1ce4007832100a6100c422883f2629100e14b8267073607dc0fa92b909d2100c7548eb11ce20a8c15585231d3e3a9428394b91d763ae43e783bf11025112201c1f307ea1dbc73f8e5683db2e6432380ad02ae0a5c20189ef03da464c733840f1cd64ed42da889e8807191c14b84029733191c14b8011001e537c5cc8dbb080721142014dbb83e627bc0f6808307ea227c28b851d1e392e6632380ad052e004400781570a9214c44f7889f13d2399c2da8a6d9cd60aa472f49e98ec20d449f9489f9e4e0aa47654647815a055c04d8e1d1aca38cc44f85310bd638bc4f48e25053a389c53683510c8d29b604d8e2f0b6a38dc3b093f293d3026c39c8321012e191a44fc09b1aca38cc711840f83e61dbc1fa40ad813602b471180ad052e103c39c800f0642014c13383850882119423783d5107e3a941558eb08cbb19744f4440f815a0a5c0f688450a92100ea778327864e0a9414f8ebe864f3b7c14d8ec483db3a741548eb0815b026c14b846503e6103c2a48531113e29b4193801100f601fc54e800f156e02a45c981ed0552397c0568e8906a24f8c104838306b62d8a0f6cab703e639ac7498e5704122d8c0f68e7e864f29b444f840f0a62152414b83272326100c05682a902752e4e78782a91d8902a615580a8956f04dc09e8e3c94db227c2078549052e27bc201c321070a268420149ef93de3b9414d8ed293df0a8c1548ebe93d33c3c1518ede93430c8439c84650d1e2396a5c8852913f103c2a4809b052e38cc44f8e2705420a747158e25001e538c0278e1f03f2386a44fc40f01360a5c0fa889f00222a7470d81f91c3e19d496d489f8a6238bc19391930cb33874323c5b51c6d103e20786470cb11c5e713829d1c4919660f983f5052e19c404d876f1c65191e20792b303e60fd43b781f307ea0a5c338847108d63c749da8ee505363b4c007832100220dfc949926d06cd103e0f983f50136103c32c87172566191ca6d82a9108a3c9c28b8f1c8e2f07cc1fa840f013638ac42292b329f9196604d82970e72003c190805704ce0e1432c94e929f9196622094da881f0a5c232846b083a1964190840e8cbb0aac14f8ee48cb3026c1678d650151191e55b8e24859f0a9c1558e24815338cc1528ed281370a5c0f98dbb01361c5c16780a907ea19641208075173253bc32387670cb9191e14b809b0e2e0f7c32c8075015236ec0f983f529de09045cc82cf27f6191c32ec65d02be53d4060465d8cba0a9c78c80028cbb227c797464780ea11ac23786468cb336ec05482cf052e026c38b83df0d2a11ac70a8e350e5a26842d2875710d619647748eed1d7e1194235846f107e132c1e98eeb097e216c1d48db88cb311ac34a829701361c5c16783df1c2a38d439680a9134216943ab886b08de104c6dd846505323b5c76d83e5099612fc42d8dd281530b3c14b809b0e2e0f7c0548e150a9e38d2054c53901360b3c14b87171b760f7c054440388ca11ac265432783ee07cc1a78122827739ac79385b51e7502b634d86950d1e1a64a6e8fea81534bd403a8241052e07cc2a7854b10060c9c0548403015a4d143308171054e39ac09d8f2e8807152c2a7865902e20a9ca7840ad83ea07dc32e802d015a100a32ec1f313d6089c506432780ea144419388e50cba4ada472c075048207d40fb81f326822e4c056802c864f152c2a7865902e239941538f2e859f026c6dd83df052e07cc16792f51e260c9c4f783f50a723c2447285a91e1523960f9832713de0fd44f485391e124bd4789815f11ca0e0a4f7c07504822e64235846f14da50dc323d2850c92191a4f4c53901524bd47898f0913d223961a788e493d301d497a8f1303ee07cc09188e58b6a398a054c07508ca4e2c054941305210c9e97a872d0eb6)))) (q (q (ReplayFast.packedGroup 6 0x244a2840307ea3aac75785ab139a3972201cf191e4a145478d43c584b60f121e5d243175d0f1603892a284b702a400285411dea3bcc28a825a8153359477d4069852a15142a58069013f0044022800880d302a4034809f078a0022034c00503ee01a419480f4815301a428883c51d823bcc02180a8878b05349514295800238a2142c3bf075a4efa11bc75300de1ed42d641b580861cac97e41a983ea07dc5438a890059054615b840e8227008499740af8d2a11ac96e40a9813600140fb80f701ea158417d83291d821cac983927525f90266042939d11c100066b2800081171cac04540858e564f7a017c18916d5002e46c899b036900060028085000214444a2850680033bec0428087013600140fb811309ba002c000802f006e00d4019931f015e08dc07e809906520a52000c0850226002c00080051de63bdc04cc73728b100060058085013600140fb80010022016c77b8591153a03f409782fb06520262000c0010016044c042800502a202a47718061035102a6238846b29fe02a41ae41a98e92026c002847108d653fca62835c82a30004005811309ba0214043809b08e211ac1af8edd1dee3bfc0308151009e0b742988f47080634320a8c0050b22026c0fa81f7153a00b407e812f047e0bec04cc9ff1d8100060898001025e020c9368e61026e3a82000c0850226137498f804d1cea026c08980850e3a0004448927b25564e0c26e931f009e1c74760818904a1002e04d800b0aca02140278ec100a23bcc04c801102a2013473a808b1dde0004448927b077e210c781415183e604bc09c933b1cc1002e04280990016054408984dd263e026c1e2828482a300140fb812f01ea054493a81a8850b0a1404943c5800a224493d81a8850b018476e400b8132021404d81f701fa4cf417d812f050a002c48f4285800a07dc07e83291d8102660428099000908de7648e7b0e72103c194826d078a0b82089c085013600140fb8ef500c6044c04c809311224e6c93d92ab135205440d480fd0aca4db20d4c5610b22165477b92f71de5054604d800505f60ca448f8ec0813307dc04c411380c600140fb812f022600bc01b80f70b2a3bca089c12f013600140fb811301ee2a7407a85610b2a3bdc17d83291de64bdc7608947110a247a089c12f0e8e384c06a809b00a2013c2b28ef31d82044c07d82fb123e23644709305255a141498385550d7e172c9094113800a16442eb8ef6815f16442ca8f1a813300bc04c40a982a249b204cc037006a3bcc7608595065203f2042c009010a01ec76e8085013202a4a848efb015e00c472440af8012016ca7c809b0126223c3da85a10f4a002402d809b0e9253e4049888f0f6a22dc982889108e211ac03d835f00f204040088087000a07cc7958e971c2e135428286bf0c5e06ac094816b0b86537c6c28f20813302a4a848085000a1dfc004807900f602a402d94f9013602bc04c8e511dc23a440188093111e1ed42d093ab066e02747964099813653e4004805b0152021403d8079000a1dfc08980af00223924002877f0202026c01880931122223c9cd87b5260a26a40d48e8b0b420cdc04e8e9b27ba026474c88431d1d06a63a385050d7e13542e180050efe1e7c04d898d0c5e3b742d09187066e06ac04e8e191b0a537c79140af9e4e395c7728e9300621d4c4ca80931e7a223c057809c822700143bf8009010a01e403d80a9013606a414281131e4e3b947498995013a3cf2089c0a9010a06a4a7c809b046e026c054808503520a14002877f001201e403d809d02263b8474893ab1e59044e004808500f201ec02d94f90136044c0188093111e4c14746898d1e090a16004807b00b60cdc1e58f271dc20a142d043cb8012016ca7c83cb1cae3b94018875328190f2e004805b050a168476e4285a9f208de475939b000106a6a5e8f2f0a3a3c92089ce571c82391c72d851d132902160548ef5022602a4004805b002253e404d8efb0a3a02140d480310126223c9cd930513523984004807f0b5616d4746805b000a1ce400f898d046e0a1413787450136001478d8f331e6e1dfc4cf93dd1e690a1613787450022008400294df1e423c8c3bf87ad102a4c8a11bc09b231d06a63a3851d013600147088e3d00022244447927b260a14142d885b30b56394ca6f94d92426393a042c0090022001404294d9006238f42d594df1ca50216730851d0e8e002402d94f90136024c44793050a0a18b43da846b08e20d740438085000a07cc2da8eff1dba1dfc8c383dd013a0754782809903ce3bba0b2c71d260d044e054800908e211aca848ef502ca0cdc1ae828700fe09fc77d84d529f2002402d809b253a024c44788a5260a1d1c28282371cbe391474480c7022606a40d78a9110e508dea7c800900b6026c049888f260a1d1c28284d5114a224411b8e611c923a3406388790352044a0b2c00902ca021c16e828501520f2c9f9800482cb02a40b283cba8363bd20b2c0870152059494e93250012016ca7c809b000a1dfc50095091df63bcc049871d112249ec98387b10ac21be404b4165a9f2026c0f98165172a2df2054c3cb0012020c054846b00fa11c41ae801101360014a7f806d09d23b72036c52900d913a677f929d0012016ca7c84e911d64e6c04985079df6148c77944e98e9a09dc201c33d1cc102a6235800900fa) (q (ReplayFast.packedGroup 6 0xf4c33584729caf09c48cd4e5384e2108c8cd4e5188da118c1e94e4f823e00b2726c21d249e075a724c3930fb9391e01994e09c8b0f4c1ea805304d1390655d8abf0e2938f61c987eb11c538ee24484b51c6a0f14237823f07a522fe40e88be9c7304148114e37960a108c5544e358912491492e83930e2938ce87a849f19d120b64ad8a9a905320b44144e3186be389c1b14e2fa292000c14e91089c5b12542488cd49c57013c9e14e29809e4d9a70fc4931c3d38662238e18951312545444e2780f64fea712c2712201388608290269c3f12446c44e1d827e3f6270dc4b52511386645d8e109c2f040c1084e15881e3802709cd0f21ea3262708c129204236ee0838105197136162078d2e9acb08749188079024d343691784c0994712241dc923891771b5425b860f043a48c440e80791175312e01181d6977f01c41b34baf9ee22e548804b998bae37c42fa80e1222e0c947ef4b9580ea0a325c9c2ef09120004924832a956f04143638210955b183c04e80fe953b1eac38a482990521c5254dc5cb28852a463d483c4951304141084a878f3e03fa536c4930922369c49f8de293ff013c9b249ef835e1b0c10749cf81ea4d9c17a8432939b50cc70749cb8e2a2684144841293930e3c47449a19032208c38a499f926223e24cac25505c504260358108931b126c8f849878566503a2b1c67b0ac5251e24094b28c1700ec305493d8952505249dc6b72495044e394811291db171ca5748eb806652fa474c4892725239601f937c91bb055c9c84677807619da1fdc17f07f5212e02893c08fa3212c3e848b7890219a22d0c48b0b4104ee0ae813a916b1b6455648a58086511a44fc2bd29dd0c0e0378302877f01041df488580aa40ca440c2c5282d21ae0409464900713744e547fb8952491a3f3c1f3127509e602b82788ec7121ca0c474581063b3a392c0570e490f0e25592d50786219a38bc4a929491a6665183068cd31aaca5b465d8d56225ca5b46598916065c3fd83d48c8f09f49b041d98d9a0762317c4790981189e35494a2881f1aac20745b9903e10522d9c211042e0522219c4ad086516c62aa86a70d0d16b60df84af082116863f988508ae7121c2b2c4a925e514ce1af836301964cc2294c489088a09548ea93928a0f040c46088c7115a48b447e88ab126a082c0a384c10f860f8c1a245058bbe051a274c79b09a1103e070820288071b1c4338863091e1e7c9658210878b206c9fc4367896e4602193c075057602f216bc049058e003a14ac7350cad0a1635f85fb0b7218da13dc0350e3e273a139d27b255623b212dc54704f508de021872b270507f67a890490546410a0f6d03120860a6c7a8412d956e390c0988e5c82270eb412840a98e6e312a002c0a91c66026c002811303da38bc09680112a0207f49b689a5134608dc3da8e310f8216ac71b8e1d0ec21d7403c8e271c764eac71041fd815238cc00281130e061be4000871d0e3e38b47128321052a1e72096c1ed1c5e044c38186f9015238cc0029413025a096c0fe85111fd2145402a858d271e387c3ce84f3177e0c9c3038e3911be0eb499487e683fb02a471981132826096c0968741013608dc0fe425b8e3a1c7c9c7423782261c0c37c80a91c66001493d92ab050a0c9c3ce412d9c6207b4717800103ee07cc2d485ab1c6e38741aa812c83db044c0f6875f1c6e11ac34a876310d638ec3b38e2708e211bc03e80811c3a0d9c710841b067a0fb43d08d8a83db044c3b1876703da044c3af8e3708d61d8c71d8767015238cc000846f1c42106c12d8e1d04e608da12dce2707da38dc238846b03e6040419e836704b508de3e08e308227044c11b8e36850b16341e2423781521efc71941ed8c922372089c1ed015238cc089823705ae14a414242d7815238cc716871d046e044c28880a91c66000404d800529fe0cdc1a883551c4e38743a48067139209da11bc1130a2200143bf80a91c66000404d8e2f13d24fcc7138355046e38742d588d9127a38c41938a0105ae0f1671685610b22059401e8e1a864f02a471980010136001417d83250642386c712803b123d0b3e17d891e822700143bf81130f5a20748fd4113800a0b3c39b8112859f38bc002877f015238cc000809b1c5a3fa438e936d134608dc4f48e26822700140548e3302260a562c682858f9638c2089c4650d1e42d427940a9815211943478112815302a43aa81ed800a1dfc34a846b153502a641c82951c6e0a1471380a91c5e000434a846b08de1a640fb81f31c7621ac2d48e3102ae049403c8e21083619441f6863303d90a5671b80a91c5e16d470e4285815238bc0028001057a200c1938658822720cc42940a9800a000405482bd100653bc1938e1d0a660b3c71b40a9800a11c42358113283a14cc14280a906cd0a160008005022614cc33882d31c56389ca0e8e1d00ce026ca7f8e370e9a0cf413b88e9130e0a14040864f258a38ec31683e5283d0a167138113283a387400294ff1c6e0cf400085330ce20b4c715846b08de07cc710841107c6096ea7d8cac81531d64396877f01521eb2089c759000a1cb471881131c3a16bc71b877f0f5a14dc054411380fa4faa057c2251be102a63ac929f015e044a04fc44905b101a639580430509000614a800100ee14e404f95168003000471480a900d200140f9825b078a) (ReplayFast.packedGroup 6 0x3a84051841d025e10bc4378e1914d9094e17d831b06523cac87691130e52010c12988df26521f8c3e7883d224119ae22380a284bf097c8b793ad1f41097e79682a305524572051ceff04be389413d866b025e1fcc0518ee89d4b11ec2078c7a8cd719ac77e8c688cd71fcc1778489071e12b41e9866b06424b5a5ccc6751bd109ee3f980a31dfe09ec244812f17322142712c25f1dfe3c6a3abc29d2205097e244825f0eae24fc34780010f161fcc42b47578eae3bfc13d87f3014637c409785df0bea445a3abc7571dfa44423abceff18d1131e3318df88633070ca1f425f9dfe122471284c722223a8413d8a490eae49741c787f31d5e3a941e983d50632268412f92d725d2105218cc48908e60c641e94eeb8c1e03fc36a875d1dd5389677f846708d644443ab8e250ff24bac24487f30b420f4c1ea8793047e097c0cd92e9005600744d088471172105a712ceff22221d5c257812f04f6364c67081031d191d5e3ab827b1df91d5e6928d931ba21d5c7124eff88823bfa796cf87053a3e3a795c4fb137e01441954f298e0e1c343d64f27803200ac0cd4f2582623f6a3fcc4890ff21e5c4284eff8186122426584671df712243f985a106420f4a3f5c32510a1180e30188170fd63922748c5151f612efe1c78410975f01cc5df47d3843a01e49184529a202408419e911c898f14a424484c71b262c7c0978d2522223a843ab838f08e61f4c20a8765052201ec4cb9021020633823e9d1110eae0e3c03f82910eb6446415382ab21da3dc412f93c71dfd1d5e137828f175e1d6c15591188a5312242638d9316362c7c748825505b20b6c2948dd1071e104c20888e907a21d5c77d80730fa61cbc023802d0e2a07dc75745298912131c6c985291d213c8e02280ba8a53095416d812f0eee37a42f291112202445c1f285f9224220cc2948e510b22494a748c489098e2c7c0978d251c4a444475091011ba20a7c1c784111ee201cc77f81bb1d213c863b2807b05213c7e78f82a5053e43aa78fcf6f05323db278ecf1d05420a7c7bd4f1da2160aac7b742f1a7e60bc278dc12f07053bfe24480731dfe02e278cc2a721d53bfe12f8efe9e2f1e7c4344f138c0a52c2788c07303ad1bce379937e9d2312242398e9103264ce2787d3e3272a2192785c01503ad3c2603a93fa9e0f06141ec4659896a1962782c81f0c1d3c0e34a88669dff011c1e84efd98ba108c60c48bf896a1b543f3821d2462075c1aa88be9df70e440bc83d09dcb03fc820879f02020d0a73dc1a5041d33a63d18ce89cc3122c8ab4e3b9952189c67c450783d64dda13dc86f0a0e38ec13d482d8f16214213dc7f304f635ec06f848b0b42214c3c5869f0d663b3c704882d118d38ee283827b0fe6028c704847b081e231c4ad80e125d61684706878b0bbe15ec71ac4e50cea37fa13dc48b0fe6111c09784b50b42214c34486b32922219c3d485f51c6a01640d9879d0e7219d40f5880326ee175c001913d229209ec7bc4e35825e1fcc24588530d661a24a4885f5096a219c40e87a90f561a7c2d092eb088e39fc3cb8efb1c762d345ab8b3d08f6175c2fd80e1081e155435f8e5524f119663d587a91c69141e2238507071e1fcc245865907aa0f4c0c28a891b4e383423d86a90402231c47b85a110a61e2c3598e0901c252846bd832906423f62544c81f26f6214a283ce1f0fe6122c5448de31b4e141c6bd80df0b42214c3c58e7b1d9d395e3c5830c8a0f11ec24587f3088e028c70480e1081e231c45688ab126a13042118d3910a60954474868907ae119c2ef8507028e340408081e104412a2624587f3025e168442986b315120e0472b81b3223219d42fc87cb222d395e22387f30916168442986890d6601640c9812f10d2447423383d30f7e1f0c88c91171cc217e202cc3d707aa1ce423380590f392a263f9848b10a61acc34f868f0d121684223812f1cfe1e5c3c98e57030a3b9477d847b040223049168a889df70ca407b83d3004a009c23383c510cd3b960c280ff0c1e12dc820875d102a49740808715167a11ec77282009caf16843c987970fe6122c429868907ae0f5411f82550642119c43383c5272a2b545828e371cae2aa23fac7f504ba0f5a77ac5d71de93bde2ef8e049deb2adc0828e8e9de71ef40a34eef8c5e541ca504eed8136390c0708d2e9dd749342674ee790262ada536c47b1c1229b47734ee98bea175c8934ee7912e103a6eecd570c4e3772767c6b30d623b3a772c5df1dc7038490e4ee18bae051a76fd19b124246e276ec1051f7d3b6e23483329cbf397c2604a89825e04a46dd8a8901c23efa76bc27d0b593b4e23d84c09d9f11ec70a840f0c4e35b2765c47b081d3b26687810319313b160f3821c9d7f13942bd4eb9926648b455b4e6b99521b1c7354eb38bae445a757c2f308e53a9624482610fea0f4a70bc6c91c2d3a7e0de8f8a9d3701c405e4e9989fe44f274bc4b71d2704048204e91891211cc1e8825f26713a3e92a88d29d1b04a48104e8b893e0842744c1f507224912727c1211c9d39fe12f819307ad39eea508e7991ee231a73ac40f1b3939c691880cb1ac939be03f82909cdb1b5491d4a8999e61b1c5448cf29cd72a246544e678bf616c2732c0270249398e2498495197107260e4821c9cc31ddc9e14e5f9266396e91690f49cb31e9465c466b87aa))) (q (ReplayFast.packedGroup 6 0xb9c33e8593119e1e7c72c92d50d6a08426b3c1451b7629b43d28592828b05146b38d610146352c685812f070230b44378d7b1dde3bce22791109ddf3c149be4ecf8f4a16f273bc461082938963f8884e8b270b9c33e8592828b39dc6b3812f0702028c06f8e251a2e36dc6bf849305ce051420e907d1dde18bc0808933127223f44558ef3068505160518d7f1b6e03fc3cf8e9705ce124c06f8481014605141a186271d9e23fc6e388f30fe20c34772c78b109d389673b8d67025e0e047128d0f1b263b9483e81012642387c21b8c3ea643037c2409321127222ac7704ee59b263b94888532189823b9620f8f051b1119f606f88ad074219f4a514e259cee359c772414585ce037c24088c1118e23f445588f7028e0514183830d0f7a021c1238e2506810e7e06f8481294607fc33e839e9dcb3b9424984991e0a3742772c0ff0f3e0b9c06f8ee5294619f41d088ff1d2e0d0a772c2e7096e230447e8ee49cef359c0518e77212336dc790c86f1b9939de6b389ab1cee4eb417380df083a3c84a51867d07424e9c49a862f089e3492790d3ad05ce107446088ad11fa24d43178f211bf926ae4d58e779b26392e4378da69357037c097838105ce4eb49dc86b3274e39dc4d58e4b264a3fc273bc6270cda4eaa1cfc3a7073e4c8418349ab81be11f4051812f118e22b447b8935061a0c1c3c5884f0fe226ac73b8189074e18bc6fa4e77a12239dc99249ab809a26aca3853b9a75a0b9c06f847d025e03ec7258ff1264a103c6f893b190de3822992c47d26494eb624984a11bf94eae706886f1be94e9e9428c68a74b06246404d679ace121c25484cd273b04bc225837e8cd3509473c86689acf12a46b35397871223243345393921a249a77ecefd1b1212746d3467985ce037c240830d07d223e433c922129454e463c5878f09a236729c7c78b0f1e13446e143a1890222b447983a110f5273e13e843905c201144e743a183fe0e841834ecd892a3bd2037c06f1d9a0c0a9c5c77705c14e1e219846d0c8d4df66ab841f1ac14d9620f8de2a6a70e54323534186aa0e0299ec66d1be94cde1ab80ce93c312643d189e0a64b2304463840d11ee4c92998c049293d4cbe209826f067d4c9622c839d060d4c8e3368d72972752a40df8b930b594c7e2518ab6a6373c1469c4e13a45a384a96ec73925b94c56143835ca5ff0e5423952fb865a013c97bc73304d54bce40f937906b2104a96ec04904d50d16409921686830d1422b8340926f24dc4b951bba3761f148dc4937926e130296dc47f0d52062410052c59fe24dcc8b349ef893627ba95dc1b9073102de02b80b68c8b19141cc48d1918a24341d743f3835e1b0c1f988d1041d4ade62e8421189d4a9e9538daf084a3742953c421084636da938d27107654a8e198832d009e4f3294fc6c9041d44a6012801701ed1d5e3ab9128a4f3013c02683d09dd304bc77440a3a4f2028c0978e610d663d4494ec5f50bae3f7a949c0df1ac14a264378de2a50b21bc644528199c2072c6e85279825e028c7c880faa4eb129c92ac48b19c938ee0e58e3aa49711e41844a9d8f522a72924c47906193b5e2218ed6a4873e7c3e58fa0a47300440cd522f87aa014c1e940f98036004407c52299e7a214290fc027003203d290bc4a32a2540ce8198146a4271e845b04eb99d7213028f8c12f01f63d447ed51d58bae052a8c7c5df01c6052a8c0c49109814126399872f07ad40ce45389c712c248a27f5c24304820d7a1f7c8d107dd073609281cc9e830f447a082689fd3202442e41cb820a175c7478fd0838f072c0e3802c9f2b3e5403f835c9daf0e3c76b4fd189362ada7d8c04d009e0f5a7cac36306ba1d849fd4f918d6639827b6cf7b1ede0a747b64f8b8022049a7c2c0fb1fb23d4606f80e11ad9033e06793a49e8f1acc26887911dd52ebe5d780ba9e8709c48444b3d96722cf40164e11825e3842667c4b1199d3d061e8873d07a922be457814a9e7f0b9c7764ce9820633a470b4f3d87a61ce47224f3b8d8a48d279cca9b1ad93cde498857c9e6b39e41864f338eea0b7a798c07903a13cbe35f896112ee16f434186389e5b4d4c00893669e431284083948c9e3703847e84f178ada229277fc4a129193bf624c84a11bc53bb63d28e329d4b127c91688fd04220d0c35a8f169ca336ec77049dfa442277a712c26f05b13866153919e97273c8420a4a6d893e128468048df81be35ea45fcf911f0a0a9c7ca47e3918e23dc1854729894219ae9168e16878f3c747b99103054644a218dc1f10cc6076a13dc5cb0635028e97583c70f261e5c3f9827b0146111412a88e907ae09141c983911e4e066c38a80470ee60b7c3b28846878f1fcc13d80a30912215c358844504aa122447483d71ca20e44199804d03350eee46388ab0637041c0a3425385de0da419640a39dfe04bc051841d04a616843c5879b064a0e0c776844718d20c6c1dd9245096a1ca218dc0a31dfe094c2d0879b0642111c3f9848907b20e44634847b063624d44568ea4863704bc77f8253014616841c1878b0f360c94776893f083a111c63484c110de38b445f8a6c84a70c6c33580a3083a3bfc1e3878b0f36000463482530e5321bc53642538fe6447c3cd87970f1612241cd84b517264bac12943c786360bbc0518489065a0f1c428431b9dfe19ac2d0879b18d2) (q (ReplayFast.packedGroup 6 0x13a4239925d05660adc92d832b21223bcc70a88c113aa17d42eb817a856f13a472c812f023e028c8488e15118e256c77342b38e2200ac1cc417b84ae1e5c3c9849d09660da417782b324ce0d743cf8e4f1f0a05ec7ed866310de37e2159c281056e0acc38a87e913bd3b9e0f984b305de11cc274812f01aa3b9c3c58ff10732008c00a80f69fe31fa4429869f1fd321bc54d8df09fb74e948374ef390de3742773c4e904a6214412b94751d93008c07b49df8fb6211a08fc4b303e60da4177827d087210cc933811f09d211cc92e839513be095c73acf291c9d277e19589df05b13616229804f19d3129c24283692685114e02780a31de6114c68b8ec91a72326423f921714db233c4568f2d1b09114e779804f0146114c6d38dcd1a0211fc0818f2d1c1203848194453809e3bcc0518a6d199235fc24f8e17119e22b4051848d09d2370c2078453111529b60278ef314da32e42518ee708fe123473a92db0f364b5c6cf4a6d891a29b46748e17119e22b42748e591c2933a69a68ce89f8b1f7c1da4e1588fe4b6c70a4f858d823fa2785c8ad25b53bce4e7804f1de6369c7968f0b1c113cb624684e89187230c96d4f0b9bfa3b3623d8ecc9de7273c779886f1b253bce027848d09d2273c4378eee9ccf1b047334eef814636dc6f8847f1d9b03841ddc3bb081d3a4e11f824105b5273e4e78d0f009e028c68b847f090a13a46978d8501c20eee2ef83ba9cb31ac485a4e3b88b20e1c99745cb8aaa172c2de4b898f421e946d34a91831249c24efc04501ed273e0278375095212149a14145890a1332027c145009e342c4e780a3171235846a589df1cd6233c45692db1ae619b461649df81462e246b08d4b08fe2aec55f8eef01fe183c3d48f051aae12442608935115a103c0908d6c939f013c4e78d7b10de35824e7c04f028a2e24685462f8922125c6f1404f9cb2013c06f862f19323b34692462f809e037c72c8d250146345c0a284b3139e348c248841f0c5e24e445585d710de051c7498d38939f013c72c8d2510de4c6a2c8c12f1f09161621c84128243398c1e2404f809e037c09780fb139d013e0278e5913be048406f85851c5a3f1488f841f1de63f6a2c2c0df250104864ef804f1cb205140f986b301be028c0978e630b0a048422785910daa03fc307924d0f561ea440a8715004a005c5768b0101ea107c7f845918242113c06f80a325121644992841f222116460978dcd083e175c7f891b70bee16443bb91ba824312cc06f812f274e3f6483e86d506ca4d9c0908f0b0439161673186b3163e2c6c2eb85851e5a37f407f8a910c1d161625980df274e3f6488b86d506ca16143f38e4c93bf013c72c89df01be4a047168fc5223e107c3178935115a38ec3368fdaa23f028c0e58cc89fb7107c3178933245a3f446014fc59dea33524efc145009e3964259937d014604bc9d394a5089e277c6f18dcd1bfa107c2eb91270cea17da4efc66d13bd398e3598e629e5b19b433189df90de37446fc8df5093a202436087a10c4e277c42e4e39825e03ec7ec404f825e013c07d80df139f04bc94e41c58bea3f7a027c1451cb20714027464783123f12027c12f095a037c05184391fb2487c4e78773009e36dc57683a110de11842318dcd25e610ca027c12f01be10e405191110c8e3f6471c93ab20ce0eac1d3911f009e43b271cd3911fb51cf616d933105c1191e39e9320838b037c72c80a3266a07146db8ecd199107167969335028a39640e241ff820a33820e2c0df090238e47ed81c5119e22b4479862703fe0e9c336830719f2115c77a41c5887212b413e81c526f2207c3d58413048a11841d08b1f14fa12ec55b41c59bfa2d845ae8d010976191c0d281c5041e4ee63618e0e9fb710e4256827d191214249bc881f0f565254209817f03a609142308021074138e621c812f01463f6c71c93ab20d206243368cf91d9a37d29d5c04d01ea008c33681a09c7332249bc83551c72300a796ce59266a05149c8886f19c22c7c58d84a30d92191c0d2820f119e22b4313933c8c8f10e47968646a72321bc6345335828a4cd4990537d81fe0d5483e53219e0a2d845ae8c89087209f49905335828a396439e532590de36da772c7df1dc91cf621c873d04fa21bc58d8c69264306fc2d68f2da92a1184746c82307411cf64378b1e809f1cf4027826c9cb33a340a284870cfa326406f84811cb2115c08285d7138e051c34f88a92902395e4798e569cb305142438e8d0cfa396464c4e8d9d1a05125c4c4a7090e2e22746c4870ae6306433ec4a71711051633e8d3d028a32a40819321025e3cb41c08e8ca643028c6a5847f1ea235b4819c40f0bbe4872796c4870146352c359885321ea233c45692db0fe235ca728c48710a519f6728867d028a32e46c98ea5892a3962731c7950fde213a728c67d028a0e7e0978381073d0e8635984d110a61e443ca9334873f04bc75182e70146037c7ec8f2d2042040c6648ce11cc60e8449a862f264a0e7a2c9c10301be0b9c1d088a90b261f0c0a34ce99a0221bc670467d81be12042438145014619f46648d7f02060b9c4458dcd09563a949c788f12849222e24f8ce88cfb19f40a280df0902121c819845727220c3447c888b1ca140ce65c8e5981be3bd26b3c4a31de919f60a28d671b76037c33e849f1cb2175c819467d9b76) (ReplayFast.packedGroup 6 0x13a624e8f8487633bbc6c9420b820616ca0a4c39f0292121472c92ef014606749d2906682930e7c1b5848509d2013c4458e591a6a11342b9820b0a0a052423f8e150e52230446388c511fa26cc486850708420a9414f82ab07623622283c4e91cb21ca43358a910a0e1f7c3f58fca8a0f061472c84e9009e11fc70a8a91118a1f7c4868851075e0c94190829b0a0e24847f74505890a0d6c69a420b9c2a19ac46088c7245a22ac0a585df0416367470b8cf287631e8c250833f0682116409c83b507621f3210bc2170a0919ae70a80e11182082c6ce866b19e51ca670a81890e512a4670a8a910e5323046cf872919f1371e2508e169a6b121472c836b009e028c0ce93a5068a317461f87a304e241cc9f1906495474a642e5439f90de0e7a4e6d489099520b63748ce710a1101e12490ec87631f7c416439f873e028c1d89091080e028c6d78d4b01be447c47ac573189d101e0518487009e352c9c780df1cb2371c31388c711ee0c2c4558407054a4752203c4350146352c243938f0902037c72c8dc70c4e231c47b830d08ae0b9418589b311562304916804f01362bb4578812f11ea06944e680fb1b86463c2ef82a905361f347f7885b080e400a47ac0a3189e15cc94f8cc88763013c44580a315460ec49538d611ba209246348389267a11fc0c488d10c4d0ec602784871cb20ec46ab8d730712108435492db1522231c3ef895b10a2214c3c586b31ea23ce21d8c47d009e09242438e59014604bc06f86790f160c2c47a88f9121a48841018ddd0d3e0e2421088530fbe0ec2551c04f1116028c0979211070a35849498e390492398c13390ec939b121c21a8e8d074226ae14484168cf3121c268885101f61ba47f687c90b2717d4001439f825e222c1bf80a3073e42446bf8d4b090e18a43d184a1271e19e46d7439f911604bc1bf804f109226ac1cf84870c52396477e89cd089a2a8c2108d571b12164c66a4aa3890e013c05191f109a21acc673885322ce1f7c1248aa2939b396402780a3256e06748888591139a1acc6738d3510a50e7e6b0839f1b2526ae445812f06fe013c42489ab1dfa386c6b08d931ba211fc732c7a305ce22c270dc04f014604bc25484870ae6132472c92b7033a27346738d3510a61acc7a880fb1f923f941d68ffa9a6b1f7c5518249274a41ea551cd571ae629b61c48a90939b04bc26888511ea203ec4208ff70f8a3fd24d5c4af139a35844d5843b18d1273624392bc91170a5c027458588ee0eca1f8c1a512e50f3e6bf841f1b110eee27291d887470b9c23e887a839b0f3c16f414988b20e2466a888b1b11047e25284310995035e479887b07460c22037c44b0995013e4e681cd1a4a01bc64c849508f6013c5368ab680df07341dd811f0bae2734692847b1546028c68b8aa7096a0cdc07f860f1e0a0d943cf87fd1a4634d42488389083e1afc49b84c1034a06ac499893906ce258448a88ab020216fc1f88149028e00c406b806e84ff04bc2fa8eb2839b0eec027811f24e212d40978369039a161413f8ea110ce1a241778e651c3640ce24694e49dcf107c6864ea185de12d41b48e65102a386a13fc4b510ca205413f41cd804a007c0e64e6581463a849034e1b86d22a743ba812f22321f2c819427f825e161425a836905de028c70d949124ce1a5413f812500460e64893458586d212d4177827d08663b9c40f84390b0a105c12280791cca0da425a82ef04fa10cc21c8585082e11841cb8079153a4cec12c832aa4e30eec027811f014612d40f9927101fe1ea4307836905de3c14903907d078a0d6412c8775107a0b6a938c48d24b9481e1599127891a11ca85ac27d086e16b2819d117223217d43e2879922353fc6135832e8777013c24683ba926f107c49b4fdb8f7e4462548c47f15224b6a1ddc12f07763f6c6dd81290bae17d48134d8582063972674c025003e048a1ddc04f139a028c6748d7f1b6e11ec27489df0776370a674c11f1b0a3c147ed8e1f08fe396470a88c7115a22ac49a84c1083e376c0708ce89fb713a40274453896e07cc92e845310a93baea3a8e13804600740934d85809e273423f8d85081e13a46f84d85809e27346c988c7115613a46f880e104f533a674b8504939f4b6c99e49cd809e40e408f84ab009e121405184e9139e273468b8d2f08fe1aac07082031c2623024e6c4852691114e3c98eea868b1214907417b890a0dd40bd420b9b3a127c679417b89564d0a08fc04f08a6047c69c8ce91bfa028c6e68345118248b40bd8de30c5e107c4e6417b9bfa0da45ae8b6105de09f4219843902f60404680849504150d1624680a31b9a11fc96d840f1c1a0d1470449cd8146373423f889682f707cc24682ef096611cc1b4843302f60e5419582571c9d082e108820b0d8606944e64ce9823e114c0278ce91a71047e08f84531b0a40e40274d8590de34923cdd2a310a10d163cd92d6823f013c2298d85023e0d12779c39708250d161a2844f27210d161b482ef0146424424684e91cb20d1408084331de63ba420f81fe868b21bc67083451c293b9e1b4827d095a499a1fbc49d240e0fda73ac0e11c09277e0708dc2823f013c246811e856f50b416c411f88a6361408f804e82f707cc259925d05de11cc1b4827d087210cc1ca92671cea095c02282d8823f04bc08f84b303e60da417780a31cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc6db42b3a6fa0e020e4c0cf025e028c0278297070a0acc1a585911cc6099c876804f01464a9c0e48d611cd611ec7168d0c8697013c06780a305664a9c0978297070a02b430780ff0eba0d2c0278297014616448888e631076099c981434b896e389c82043158dd2339c42742b3862a033c097804f052e0e1415985910146398c21d826721da30b41248db71d4a332218ac12f019e0acc0278297070a44442c880a3015a398c9bc826721da384415282a70f563dc474a911885673c1405641a383e649747a340cf815a12ac06781a329064d120d1c0ad0956121c0d184cc8393013c1248314834702b425581a3290630b20d1c0ad025e013c14b837f0392028c243882d019e12ac18a82491d3a4974282886510ce0d2c3d587a90d1211cca40885305661f5c0d14505890e028c0278297105a033c0e483150492141406f8fd68a0b02b424384ab0146013c14b882d1d3a4974097921f01f61344090c79102410c560518daf01be447a0e4c0ad0956121c2668435015a04bc027829706fe028c243882d019e12ac0e492cf10ce4dec3d583510f520d5434a948110a6104c92e87350fae390454e8a7d243e2bc406f8249020a3f020e4c81f0159033e05684ab090e04bc0f9860f01fe1b546cb907d099a08740679337062a11cc0e4814982fe0fca067c149019d10161178d2487fb08bc6b043f38fb60e621f4c66d19f10ec61c4835789360fca18ad37d06fd05261fe840508e60d5c1b340cf87fa101423980cf06cd02b60568149044608bc6808c890ae637f2145c66d1c1902b643780ac84bb12744048f85268e4dfa0e6c1c3087640cc4d087150516105a056c25d015a3cb46f885df091a21240a492d10cf2038435581cd1ba2127418a84b3294a1b143d085551bf23e144ec8957125215f42fd878b25ae37d218ac25d029202b496886791b261e8c2468f2d1be2038435581cd1ba212742ef8e591bea0ec41998db70b421e2c18a89d912ae15ec2728b98866711fc19943b1893a23044ea83159f0a131a0e6d4a92476040434486b510aa1e2c3d08a9b26b6172a056c25d1ac2052409792d10cf24a4c2408315096652943d085d71bf202b46e8849d1f0a276445681cd091636dc99e83338d523d120e6c25d029219e49688315096652946fc812f25261e842eb80ad1ba212747c289d912ae22b46b08481066639646fa86a9040a3fa40c486b322ae36da056cd61295202b4230848b216a36dc1c28d25049210ec2d683591ff238a48b940ada4761a246b08b1b163e215442981cd076234943f98db719ce09247f280ad00050ec60df84371dae09f4a4a88330e790736a5481bf070a0d3c21b8699082e393c41980ab039a07c218ac25d1ac2120494981490cf24b440978d9307024eb417383151ba20ec4199845f294a37e424581ff1b6d0ec617387a307d2509436088f11bf223f40e0810129190cce3c5878f09a237c218acd930f464eb40df94a9039e48ec0808df90d6a52343d9890521ae175c91a895d0c6616fa12ec149090e0c541ad825d20723bf4322903907621e8c243835b0cd63cb4097844d2906030c23383751df61414283827108420ccc2f283250e5204cc1a0890313ba3e143318e748e533fbc9f190008bcb47bc9f191aa86671134a41846701863bec1ba8469090e396481c8f2d06b61e2c42883330e521f142f24729851a2e5403f81f08bcb20fc8d44333a8b60ccca38804d1d9109760a483150c8a521424387e30fd60d6c335849d109204bc1d887a305ce222c283843f28fa030c233837f0fc61fac09787290fe6214c1e986750d6609741fa85f91ea203ec3ce85e50efe401a445c2e7071211f42d181330dd51ca63f184d10b423d4439485068fd71e2c3c784d1044633ca3f1c223195119162b9831582921fac81c87e3090e4d1461f81f309521e8c26683751832222c62e827108823964627819d274a237c47a831508e6210c42986890fa60874146817f0c8a423a47ad08d27c642ca46fc4a9090e1e2c3e2948110a21a2442087d3051a422a445c8df02911fae0a487e3090e4d1461684a9099a1fac1b78c191116237c62e84411cb2313c416819d274a09246388133201e1e841aa908491bf10d43f1488b8f161e3c2688c7a8fd705242439345095213349ce87e3890e132c25493448e5311f41c486ea8d3306ec9a94679845e088c670466b84463352283c223199114161118c988763088c65c41ff85ce27820e4c43d2455052e36981c88293028c44581491b9a34e40a58d0103fe37f423b8495084a3ae21cfc6551c1907fe0a4814b1a02028c6e6847f03fe3cb470485df081e038446388ab020a051a0ffc88b0292028c2438dcd1a7235ec12488df025e396433c8e0d0f161f8c313414b814605246e6888b1a7207fc6fe8477073e3cb470485df081e038446388ab029602346ff8675191107fe0a481fe873f028c0a48dcd111634e46bd8249025e237c0ff8dfd070a1094644839f0c5e10ec962439f91be028c6e68d7b08fa3b4c32e89351c1223cc48586b306163b9434c42178fbe213a0ffc573191105260518149073e424479681ff014633246e189df042e40e46bf42178946385c081821683ff028c47a414990de05241cf8f2d1be2177c2468e591bea11fc20780e1118e232c455814718d204041d881ff109212cc8b18e671bf1) (ReplayFast.packedGroup 6 0xdc391938289df1cac27748db91b60d4a7c4c12f0be53e1603880ba9c570b24715494d806a2532715c31f1c55270e2a689c29ee71d4c9954f7187ba3c221ddc5d907753d46877910305363dca7a7c4ff23ad3d2e6de87b09187230c2604f4785323e4a7a2c1890fad13be98484ee97b317842f38bd89e73007491c4f3392ce1b7a792c48710a1052e254814a9e3b204c1074f0f871e10b49b441218fea04843074efd896a219277dc75927091e263c887888fef1e543fb88569ddb04447764eef88fe0802774c4a3042539c673885230a3a4702772c28f051a1be4a3b42b3891a0aca419c49b10651a6621b8698822700fc089493d890a24f2238c47100021e2c232833081930a8c064418789a6061a458c499116114ce7f5853280cb0194a8d4cb188fa32c276bc77325291976240865c9b0712746c14ed3844e285a040c64901013b2635d86bd193538561198e149d7319d4331850c9a9f22dc6a74eb39f3e0a6c8ce4ea58d761af435b8cfe9d43470c7cf8517238d3a7635d86bd17213a560c281f09d17040c745408181021432746c01b002203d273acfa30a2a3e92738d1c50a2e4722735d1db0a2e4782733cfa11f3614547ce4e65a4623906233845f07a5389e11f8e269c733ec499f4e2f89064cca0c1c601030538b6a2f831f0b3538a623d82029c4f090c1964e258f16000270ec2312625312ea35931d27fd0c4e11386d9268a2d8a0a0cc4b06263fcc0a08f4a9c3708fc12082de9c2308fc7084e1793de2c4a1c8c0f10059060e1c881828eaf1d5c8774c918466324270ac22714cd32461138c909c23090416c4e09846654326eec22704662fe26ddc73709e534366868dbb1fbe04c47bc4dbb826a04e47a44d6580ee012405e4d35919a083a686d0271f7e04fc7a748bf9a1a359469a829d055222fa6b2cd0d05560a8445f4d359f120a8c8af4d0d9a1a34d414c82a5117d34d68d4829b1f5134368be9165053e3e32638c6d904664b445b74c4ba22e38747b84a919522466c8cf82ab1f1d2a465488fa105423e62548c2a3053e46e24efc7050c09262603c807b177d24de1188233246523d66c889ef1b05237e3a6891a91771adc31a488b8036312a282c43b01621dcc282483ba5b6204c4f748338d8606bc10941a3896e068a3fac6b11c4919a6073878f0cd11fae255848528290f360f983cd04411f8e24e847d109239923edc7a328951f5e124907a8e5b1a3ca45809a8e53062446892da8de71e8c3648389093a21241d182e713b2233c47f885d041e0fb419f466b8f4a412a322c389074517960e18287082d141e3968735108d141614182e0813300dc04c4409a0521efc815440580f2074a1f9d20d0f7e48221e6c0cf08e50d2e9538d231a2e107c69242f1888a1fd213fc4b71e0a0d940eb41499c260fca067c409029102b62488936809f02b409780cf009e09fc968867907fa15ec178834b080a1b5491d80ff20fa0f3430784b7043a1f4c40a8507002635942828a9c8a0f06e43ae8e9f1c9e141c99c80cb27e61bec9208ff08a0b098c0f2883904bd0d2e178804f04fe15ec1fe867925a202b436a923b01fe41f41e684b70c1e033c097844f102a179416c82e104b21ddc54e85f70bae39c4189cff31f3d0bc613f812f009e19e4056937d0706033c189860f01fe1d7436a84b70fa641f4244825505e10c4e13f812f009e19e4056937d07064b4422783fd096e1b5410e81b9247603fc83e83cd0c1e07cc067834b02920c4c282831d0bca0b7c3bb88330bee175c00186450752402409e8fb88c8b3ffc09e8fa68bcb02b4027827f0cf24b442d6c6d5096e079410e457b845e2c6a282c44f096e07cc92e8eaf08e6141c1e2831101563cca1fec22f163d09fe02780cf015a12ac24284cb207213341ba841d086a11342208c4f18ba30fc9a28c1907121264138860f01fe41f43fe879f02021bca027c04f019e3cb413f41e380263e2a0a2c4ab0289072600980110249013e097804f052e07241c180ad096a14144338689019e078c18e832110a9078e097804f052e07241c180ad096a1414432835110ce1a240f180cf091a3cb4429884107f9106e1228029003e074c20d4505907a078a1fec12f0bea175c71741e3815a04bc027829703920e0c25a80a3019e0ff4432835106aa1ea43d581e3015a183c1b280a30826105c1228397072a141414b857b063e16b478e87330e2a006413545ada0463c947b9457b9e3e440c877829b1ee6141603981e503a50ff6056804f0392028c067881f03c74a9c7968ee88393013c14b80cf015a04bc255836b06ca078c0e48435089a3c3c0ea883d1b7604a480a901f205a0fb462e42b38f2e1fbc42841e3815a033c1b5812f1e0a072422688ba839302b406784851311033e06781c90a0a101409780ad0cf20acc83e80ff25a21b5491d83cd096e087430783fd1076078c223825f26e6099c2bd8e630be90ff606781c90a0a101409780ad0cf20acc96886d5247612dc07f83fd0b5a122c2d081a30efe4a5a2d6c405254e339c21591ba87fb19e483e80ff25a21b5491d83cd096e08741fe85ad09161fcc2d083d7034607740d9825e8b5b0d2c95385918492459a2bdcff32485141e727809c8a0b04bc05680cf039219e4159907d01fe4b4436a923b079a12dc10e860f25a204bc41c844f05c219d4055925e8697)) (q (ReplayFast.packedGroup 6 0x9fc10e4ad992b6264a562c4ff0b6d18aea638e2289c300ac00c84db09c21104421883d033218aa554c4b706c9292687a8ac48c5718ac3448f8e941b0ff487a48cd8d4a08c44e343fd919a1b7a148c24920c5082e4368ad8832f127c105405980b20a4458f40599492065c57887f307fa01645df84470cea2cc425f84dd09b6428c8f291dd03d6145c7d643fd80b212e40cb8af107fa2834554848b0fbe1c1c4378b6120fa03fc428811d27e52aa625c8dbf00b1065e25c80591b7e0ff45068a4907360eec554805907fa28346df8197160b1c343838ad5a0fa3d4c07f4aa9883a109420f8e80832f2efc0cb8f292426428253ed2db2752185a262ce751cd63ea225dc2e7022238ca21ec5c92885065e0158019032d0166015801900b2065e21e83bb088e4bac0cd405985222c7c4378b6100b20eec3f9848b032e2a2458243bb805600640d0866d0331065e1488b1f009e283402c81970056008400c84db004e4bac7308b4d1e4e1acc59e86750be20eec598419787ba1c3437f84dd0056008400c84db004e107c71b8a4915e202c40cb85a11cc219d43598b3120062cf43ce85d906ee3a8202cc291163e21bc5b084c509762c1471b841f15e21fcc24585a11cc20f5c34486b304aa016225dc291163e21bc5b084c50976292438687071e0a207c967937b199e29f43368e610d6a1ec45a68af125b610944608aa9245a39eca4a48bd90264b6a262cbbf20d110f621e8447149110f621e844f149110f642286ff003209ac21e8bbf09ba136c45e90a7215613140278b31141a145c2898f6502be42ba45ecaa90ede2cc4262c675149110f65548bbf0e0e137483d9093108a42543b7829d05522cc48448f5b117a51b484c90610c66197c5ab4291977e1c1c0158021003210f47a88ad51f461314226844b086a066455482911e862c1255fd393075d13167d184c51ea22b5421e8af108fe2efc38687070dfe2afa7d1c6ff0e0e1c3406184871ea22b5421e8af108fe2efc55fc02b0032013c3d88a0d0f4a0dec1bc8aa904d62afc12482e71db24214458819906b62c127a8cf51087a2bc45df86ff0056006481c80c3157e09b4226844b03321f5c5544f5186e642d221ecf51155210f4241839b204629227a8ca4908820a5c241839b0dfe51f481180c308ce0de4722c7f31c893d3e2418f50977f2efc524443d86f610f40614f41896e5292740cb05155206fc625c0b103e12efe740843b0cda2d348468ffb1e8206140108dbf031212bca5481bf15e22efc08e81f10162312a740c66d169a3a0433a8b31211a3fec7a08b1f09ba136c2238f4f03ca07e47ea8e7521b63ff47d191d70a3647640ae9066a1b719b45a686751662198c5ab84dd0c2213fc8f2883f23c13f568468f41097e2c7a7a7c447160a3fec7a08b1f030a1c1c01081f1016238dc9fd8185211a07c433a8b310cc62d5c7fd84dd09b607e47ea8f4f0cda2d3433a8b310cc62d5c26e861109fe47948d2883507da479a7eac4dd09b6436c86e8fd50a26056c86f51038fe6431e24583d48b730e3c25885b89ceb39d428e852323ad42368888ffb1e822c7c26e86630cea19b45ab8b31169a440c0f290c71d2213fc892913d02be4232863c4dd09b620fc41c90c70c2242fc89886332275440e33a8b310cc62d5c26e84db220613fc89851038cea2cc43368b4d0c22440c3f98e80a2231c1c37f80210032136c0f786750cda10ec4218845088e113c5988b4d27f6440c554826b0c223e6c89a510389ba136c7c0910322893fee7a0866d169a062450683fd1ff5431e26e84db218e44e48a285150c66454c41c915aa207145c89c5023941a2bc47fd843f0446408a7a0d0b5030a00643368b4d03122bc4241843f16d251f4061846706f23d0286bc4a928f942d60278a0ca0474d5453e4f5189523392222c44504aa0f5a106c1010419172e2e5896111813c7e78f8f509f8708c436f4f53823a1ec276ec1251db93d3635784df09c2408a09bcf531e9a04dc7e14f53827a04cc7a949b792ba26da811c1f3204542ce010801901762a2c05f5091895251e2285c3e30a15423e21f8e2e94b727c40828a5aa11b12fc88a5067a22612fc8da504186b2049a811c6cf0d39403e25994a4a01321b45274b2590e22c92277c04309dd2c964368b24a00700ac00c81a11cc21acc2f84b4381c22d0a800c4b324613a4626e84db1d2244c428c91349d23144c28f913e847b148c748423b847608f443d4fff890613327fdca0d01462bc22d8c5d513d513ae46585b087ff0ffc27540a78df2029a7fcc131011d3fde02e81390a4a024a738c05f006a0a9404a49438c220efc1d589429ccf39c4733403d8e4600f27f4c5ab20593b560b7930a99233244a824dbf9daa36fa728c6af1ca1359629a815f1ac900f601e8fe89feb49dc36f497b8aaa1a9c4bd4ff380c64eea7f8c12f0cde15842fa4fef8a9607ac4dec15f018126ee9688c7116f100364dd89bd10ea228400680e89fdb053c9a8460d8c1a0e027f5c031027e024a7f4c575260d3f5e336945e9f97148ca374fc1a77a3e8233cc9370cf22e3c1128bd49da337747684fb98c92109a15ac07500920ad405e4fb1833651f40d04fa18e3a14549b64f9d8592003a7cdcf6d05520a8c8754f99845e103a79fc1111e7d3e4e24586af22ad3e3e25588669f1b1b3c254821c9f17) (q (ReplayFast.packedGroup 6 0x20ba0adc5cf14ed0026010862b0dca056c0af8008932716c402c866f146921963668862841b083459245b1841a0064592420b8b62138441741458b52453a04cc2a50131006600c820b06f20514105801914360164436837925de293a383c633222915fe76293548417082c270857f1422165e36a92d48aff286c0138021024a082c27080190afe27ac02c85d313e21e9482c8f2d0be9082e1058a1b0b2e0162105c5730032082c1b587068417286c02c820d0416286c02c8993041a286c02c8a0510ca21b45414865943601642f38019093e040c10888d31156051c4368f2d16850cf68879159067a40b2383c019090a4b242708707094e0bbc33e8e308033286c02c80190b2f083480443fb87f611ca1ddd19514860a6470c431b939a030a015c4872685006633a802b0032286c2fb402b96d20064977815f0dfe00ac010848706b61134a41857308ce0c6c72283ba87e712ac432401987e619d400c43f387e6165c4fa4a11943601644368a108b2f286c02c820d07e6165c5128a5f14360164769802b0042053c92c90912422075a52fca1b00b2138452787a10ba647424fec14d0b6120be52f914b0b6a409a2d8c4e114be16a42d5902a8b2f286c02c85d307e627d41f98a2509c2137489e914b0b6a409c0a791168033006455983f3144a286c02c85b1090e34142cb89fd105e13848a587bf2291165e26d84df0b2e1e2c06a8a1b00b21a94240882f0406231c47b942523fa2b2a417c3f50ae628d22d8c6b307e5006638386ff003220bc2d88a8b0ef116c653285b0905f27d41f9401987e627d454583f3144a053438386ff00321de49cc8a65105d289626f84db0b3228942cd482f8cf6286c02c84e109ba4964417876f241647fc2da905694cb286c2e6805887e729ac38686ff0f3a299427083f314ca29ac3e284e10f76482a535c70d0dfe1e7441f8f2494cb286c2e9805894371abc383802100321d8c2438e510ce619bc859920f107e210c0618a65001e4fec45f8a1a94cb29943b180c30e1a1bfc1ba837b13ea1e72532ce51090e1b84926846b2845297e27084dd227a40942d791428c5718ac9264a5b81e6166252ac8431ca127ae52d8111020e27aa524ceb300050026004924c9487466c14e91b8947b12fc8db45638ac624b2518c231128d28ae08e9000944b1c3437f86b30f39285e08288cc940f09b416f482f844e2952270cf29105e1abc270482f9e52281c02c86cd105d281e1068f288c57137426d862a8cd312043344a058d761af454149f98f1e251a4fac4df09b6487c4f3c6b30b31264e1138b2689c30164106c4e1041a12dc36a802b00422bc24a9c11d20f91c4621c94948cf73a4426e84db226644f428a914889c3083427088711461138633d84ab0e220dcc7ff867b0e220dcc06184ab041a00ac010836503a6264c76984e1142e290c5158a3d10762892388c4ab24aa19ec10684ab06ca00ac01081d313261c3438387b110d21a543888399090e1c3401384cd08e60de417c467b8ba621c452486bd041a254c01580210cf627e4255836503a6281c4c989f513de48b44c786df0d425184502467b8db2279c2fa85d310e22924082867b1e5a2334558467b8db2279c2fb8027004204942e98a49041a254c01584ab06ca074c4c98a4314561af44f781af0cf5264e255881f086a105423089928cf7234c9168889131e1b7c2a4867b20361efc2de49e79492009c010812513ce04142e9820d12a6409a4f3c20d13cd29261068a1693271c34383881f26f210d4964932d082d254e50b822b13cd0d6679992da841b0d6410686750cc6149c36c84dd0ba617c489e887114d62c5a417d24d08d6119481d886686b30d6458286d9105d08361ac8b050db20834417cdbf0a4f12aca41420d86b22c142e9866d0d4a198c35c86df132222b41068b4725b63e44575420d8d4a1ae436f8991115a263c4bb922d0e1a1c1c52f89ef041a1ec49bc8a48841b1a9435c86df131e48b44bb8991115a297c4f78a650876207c36f899312a62644456898f12ee48b41ac86750cda149c59484ff041a16e491281a5105e2c42106cae508fe3bbc10180d514de02c4a4a8371034a08340b04a6f95ca2ca438386ff09ba00643bc826b153e1dbc8f083a72311149e21d881f0cea1c1c37f84dd003217ec96d8a6f15c213fc31b81a5292a1de4547826b0ede46248f082a50a4d29be21d83590cea16e491281a5105e18dc535c4ff161529963368aff25b63e4456d4a5f8d720d6433a866d14ea29bc27f85fb25b618dc45d8a5f034a111c2dc8a65244a21c45354b27846227aa4fec5e70bc227f258fc5db17b116c626e84db163d0d662d88b2d164e009c010907d024e12dc36a8ec50cea1b642fb821d03ca0d6258fcb1f1f6a145454cc51d1f5d0d662e98b3101fe4df41ac8a9105c22a62598c4ff163d2cb641c860e964f16c425b86d50cea1b642fb8663140e2cb42e9821d03ca08c453bc4dd09b644f489985171ef116c633a86d90bee198c0108027024a16c45038a770ba608ac71045b1804e008409286b90cea1b642fb85b1044e174c33a866d16622ca44fe86a10bf6041436f8e69138e263c559892d1e5a15545934b3189ba3a622d8c6750db217dc26e89eb0b6229bc27f823122792c7e26e84db23e608f48ff4a658e0e13740108a6507ce0fb494791a495e3) (ReplayFast.packedGroup 6 0xea485b49b987ca26e40c48639833e2bb4113823314ba15cc56e43e587ca2a3431c844f13730624510463987ca2a343808241002e08fc16f877728562b8c5758639225a18448914639833e09041d38a2115da2b7c0f886a90bc2198c0d28ae70d6e17ec36f898f12ee18e441489b90a2e4412575d0fd0c2243c2546c241047e2a3478f823f048221145754a8d83122a321f2c19f048208fc831906520ea2bfc1f28a19154a2a341d4906910e228fa1f2c23f0482419457f8f5520c600d483a8b11083a05cc16f83e5107241da588c19f20d2113c2258a4510e228b2585c84521152c16422908095ff418c14d8f5495c708fc7ba8f5526ea3e043088ae28c631c3c384863095e319bc2f9463190ce18c44314aeb9f363db4885829b21ed2b9624a8229156d2b86120824524f928fe227844d152528e615b8a1894670414770435790120d5a15bc241002e007c11f82b71d251c4e3ef83b28c6312d43d8419f8e12007c01487130ce6199432d866f0c0a143451c8ae1146628fc51080170052067c357818909fe39f431885cf215118c638780250dc218c2570c66f0ce628cc33980290cca2ac43378017003e02ec51c87090cb61434380942b033e08fc51089e303122b6c570851720d604f47e64ae1a0da04f47e74adb9ec23d7c7ab85151eca211441f8f5d07523d9a565c8451ec92ace45f8a8c947319943398a38950b1b1c5424ab1802e009407a8f2d22512a7e27f87a721592a7670b8af6951f4b6c5874a858aaa50ba541c37b145929f606f8a848763107c1d84a778d364b3a536c41f14d929d62e4936e84af11dc21284c0815702ac12b82d88caf1d649f7436386c6195c1ae40f78036004407b434989521b3c3e98f8d0ff607cc243876324fe132c1a483fa94df1b3c3f24a6b8966491a2e5c5cb081d299635f85d114bf13fc2df4a539cb62302527c2f70f11290e259811d043128d6253836f244d0f2e1e58866905720ac4138278944b3c4400a925e9437037c79a94aa824b0bbc0924a1185de137c1b6812586ba496c092832a940b1b347c740098d9e491c004821c90d31b343578867079621a24fec6a9031229f24fac5210c5527c636687b293d70f9c1f191a2939b43641f290d09397013c50449a190a61a24347886724ba0f12191c71d00c20a8c1918fca932701ec820498981960134004495989161fcc91448a3891a40cc15988550f2609e21e5c75d10aa1dfc1e541d9903e076244ec07d254121ce8a7902d02723e0a414c5fb0d6e18da3f2c6ad0bda1b923bec1bb038603b2390c6bd1a6a1b7a18bc76106a20ffc147400980120c5a090c0090241052e004814a839b00240e641c78012071a38cc0091d3d0e8600483a08e2b002454e46f58012393a32cc0090cb11a6e00488288a67002429943c580120f1232bc0090cad0a5600482948d2f00244e54603801226821e1c00907850656004819481d70024075458780124f822aec0091dad133e004933887970024267427980121c52016c0090059060e2908f16816f1d2403082a5006a025438f93d280cb0c947f6403180c203242d8400d821615742c085890d26158413c82fb28be02dc312800d00621f840c192b900b601d403b8071220e44f47ee906d2182086c8128239007205bc063813501d22274032887306723bb45294031801a042c2c0858700623f5c1e5945f021615742c08589016e3ee40c192b900fa058c6868b64879744f48a087c7227d0036085855d0b02161c2c4856128be181c13c82fb016e0e6c3118625001a1f840c192b900b601d403b8071220e44f47ee9141228a41b4860902504721c8401c816f018e04d4074889d114621cc99486f50fc90036004945f0c4a188c085855b0aba16042c385890d361a4c34b85610c0e09e417d80b70736015c39f823f00620f2c40194bb1f7239240c1871525721d043af807d1a1a180c7bd8f491efa3d547c08f831ede3dfc38c80390f9e0032301c6030546454481485af2291180e88691090b5e407a1e5d13d1fba3ddc89f82ab027e0a8c2929115224a441c4c38ca300f601fc1a6821b204a058c1e540318012517c311810b0ab616042c385890d2e1584303827905f602dc1cd873f047e180c41c913d1fba45047bb9145228e3924018813f0e421f3c38a87410eaa1d6c8a19107001b1df411c800d0fc9180e004810b0ab602dc39f823f0eb21c54301938482ab055474d48b980a622e24a6c2b1297524fe1638d64905f01dc3368eb90df24c32407d4050b3a13d2386d23f18c11bfe02584f48cf70da41b680bc858701d416193188c5719dc4078fea8b6301844a644e182b24f5a26ec3a31269136e16889bc8803011c03981dd01750f4600484ad05de0e3c49f8e8903ee11c493c802d13124c521c8c46d08c60f42106c02729ae0894654420b84920c2a076c00901da0e42092c0090e72195a057c0152719016670480af19e5009e11382331941002600484da80430474a54401992e22562004c673003200241068058801300640048f4d080100260048021004e3d3410586e10249082e357800909c21374010924d1d563ad493685b51cb90496092820a89bf0bbc1b683628013002426dc5b100b1056e3698a2a80133d340048019080100264c9870d0dfe1abc00486e10cf620fca00884f0f3a264c27084df09b616640ad814d13fa)))) (q (q (ReplayFast.packedGroup 6 0x123c25a84b1158e2bdc0cd8b0f0482005c0148add034211fc5478389031223049108e7320ca48b422e833904210ec6533868f08d61a542328e6106ca333c3db8e5915ba2c4c57b883b161d090e3878701048609142438d970956268423988371e05079e0cf886d000a1c3c3848701048208fc50c848723fa2b7c545920f15ae1ebc53f8aab160e1cb4138822724ba443488087bf0f86130c88591091e3e15343bc419f817200143878709048209140cf8b1b090e47f4545920f15a22a94580872d04e249742558b5d0f5e1e8c8d0837909862aec4ac87e315d9048e387870915a902e6002870f0e1221c4437819f16ba2b5425c870f0e12090453c80b906ca1edc5a9847b0246122c57681a91602207c9bc87b115c210ec20d41a9892a3b9c4f7412386ca2d4c387870124ba268434a87f3199e219c5768b0101eb1ff41d840b994f212e4122823f08be12c472c8b0116921edc23d86a901722d4c4f7883b119e2bb445687f31e0e080205cc6d10c35001600280f5000a067c5048005002e007c014886d141e51846cb84ab1406112c220844d1f6202e40f340f593ee067c4388a08813f107c1c48584804b495c8874005825e005c0128243013e048c259824503e611cc24680f507ca00140cf81a9143e4df47ec88711425048e1f28871000a299c0cf81a9025e007c0128ab114263b7204fc3e5033e00140d4809f0246179c5098a20824721c41f2409f825e00140cf81a90e1e1c2400f8025013e049c3d88f2d025e005c012838101ea14a204fc3e5000a067c0d485e707b2048c83e848d0202233404f43d987ca001450c419b8fe60f4c1ec844703350f96097819f139506a62bd812f046a47da096c41f0cb9027e3228abb156a2abc2ee921d1d950016243819f025e0014253925d013e08c44fd409f800a04b404f836f025e005c01280f5090e129c92e8e430e5a29f2096c4a706d60f92002c19f025e272c56f8005095604b44368a7e825b2b7c00284ab025a08c40978ce91192040c46788ad29562ac47df80e110da2cfc7968ac0825b21b456b4005890e4974347812f15be33a400b801f1562520439684cd099604b43c5800505a206a470e8d8514a127ce07089f294432b1c4f98a66943f28640274a1d820e233250cc87110da2c82207c47f081d284e06f80e1155e3cb458647518bbe3b8c765419f9f26067a294c2411fb214a43a849f3919227b60818e8e93d704443d285c920b1273623d86ab040126e620d843b0825191606f80e1156918c606a83328c37207431844498f4a44aa15bc83d106a0f5a0f6c5fb13f907763d2891c824707cc09141d1907a183a091c4b724b9027e8c8809e81fb03f409189cd21a5048e1f689eb233503f68df89eb21b1027e30d84a9013e4bbc509409f8c36129c25284ab0952090400f823f004a03f45798ac1160e2b5c0e881ed1556027c22489b90246283c0819031208641141f19019074e077480841ed848208fc138824922b9074630d84ab149503f630d92ef143200a430d84a5003e12a497781d1094e0094322812301fa005c51082b7017228740f689ed0206287a0f6c241047e09c40f6915d020609244f942b788960ada50fc2412086413450f8271106e28e2510d2ef0c3612945134a1fa086413c1f690188c8b186c32292ef1433129c50f49b98162027a322c9b9109219124f1c7a71383044467646458c36129424789e325de289c3228a1c9373186c252848f033e23fc4368a8b15762c043ed8aa491931af41158e8a81fb067c3ef861b094e1294255848f08be518442986b301fa2aec5ae8b0115a22bb45a48b3910920e24173847d11923ef207ec7df002e009430d845f10a61acc07e802928c2068425384a5095612a424789b913822bcc5838ad7167e2d3c23e838905ce3ef40738189118238fc20649c18052005c0d089c113c74bbc51049c1909211f44e08a7114e6298452c8fbd07120b9c46449c188fa21244e08acf15fa2cd411382e7272d270623e8849047e27045618afb05ce3ef40738189118240bc7e349c193822b340c480e71f9127061c4847d10920b9c20688c10c7126e69778a1c8c73089c96d461b8486091424384730d1e522c000409f848208fc04f43e5848609142428e271c4a11ca0f3c19f048208fc0f387df07ca18e430d8663107e386c45f8aa5154217ec4fe8227046629442b98a928c370f940cf82410d5206244dc89e325b641a48328f55118a25c403087df107e20d430d907120ee148c4e049e3948a286411882331c222a0c4f149b9848208fc41f88be8c73210c0f343e5908620fc120823f1c362aca0f3c19f07ca26e40f386391441079e52e81e7148a08cc516844b147e28620f3c44d03ce1ede70a94d483cf079c3db8a3f848208fc51f8f571eb20a745654a3f848208fc51f907905462c1251fc29b05522c2a3dbc233147d079e2268b1b045e282433a8b2f0e1e1c2400f81e7107a3ae43318a430c1e2d4c3db8ad1153e2d7252ec7090e02005c00f823f14ba29140f88eb90cea50ac5978adb151a2c6c1128a79037e2c0420f909b0a2e4272546c663003e07c40148a8c94bb089c1198a5d142628b456fc1f30952121c92e4a5d803e00a40f8866314ba2a362b9948703b529763318241047e385458981bf15ee297470d88bf1525297611f8839165a2c844049087214a) (q (ReplayFast.packedGroup 6 0xc6018884322b500c6890800d221e0ae4019915520ee044c46c899b0062016c7c1804b06b9016e28882b90a3a451c94194370e8a295c8644031a0ee044c95589a500664e048aa400d8066455483b8239001a43fc14e806d00b63e0c0308031002600440288fe31086456c08988d911c21ed49cd82770b62513419b812f024e40b2018c239001a43fc0199155053a01b402d8f8300c23af40188fe30152456c39d8623285614ac29e9147229e16a42d580c91fd502a60199155053a1c7c05490768063003487f803322aa0a74036871f20ee00c48ad80a9a562044a018c03322aa1cec31184fb2856163c295914f228e00c47f4405ba0ee00fc890804b0a8a4ebc16886ef03de1f8405f84e1152e456c81690c900b63f8c08980c71da901b600690ff224200cc8aa80391f06012c168835c807314440199155053a09bc89080610a3a14948a3914f0072004c008805129923f8c03688d90f6a09dc19b9403067901b683b8113049e456c05480068073448475d806d000e00e417d83051fc651442c7815d0df24f6c07c80cd0c4218fc286403980da001c0199155053a41dc01f8ebb123e23643da8277066e186c3af87b1270a1bec3218454801b4484019915520ee3aec02b873f058a27fc1348fe305f600e4166851128be042c310856106ba3e0c151851d228e003431f889d205a3ee409880c7219223ac44980e886bb14440f780bf137a01dc8a78519228d0b3602b9121058a00cc8aa82cd05463e0c2a286ef03de02fc4de902d06ab01dc03c42cda242015c39f82c5001e001c4ff8fe3059a456c019915520ee0d547c1854503de26f409c43558e36018401c939f0ee10cd63a48743221e456404182b923250b4e3e5914e8593054c12dcfe9229d09361538bc683634ed488741398f8e453a084c62328bd00d69da91468067448401a902d20ee06c48a780331f06096c1264033a0ee00d40d8914f205a00cc084824d1d761d64422912f053e0a94887833521fd04262a19077006a40b40d8914f0066021c2d59147108a2674338883f225e07c48ad85a108a500ce09c803300ba0a5c16982bd225e443c047810921922674126c5ab228d06c62a1902d28ae21147f1912f00720d547c181b1052e0b2415e90ff074e09320d8c73103610d562a1873105aa4c3c33689bc849b443c816805d28ae3f8c7fc8891111e4aac3da824d04a2093c17d86e7000e09dc500833c83631d3c0d8915903f716d48a341918b6a456203cd1470b56453a01ac07900f6443c01a90ff22420044164800f000e150c1ae819080f301e487f80570a864484164800f06ba001c0c8c7bb22b101e683b8079221e04fe405912080f344840c88f83053601e48a3852d13ae062ca0e862d22b2453c3a687bd000e19c4169912f123619248644079a24206447c1829b0e623aec03c914f02ae515c29f8fe3027e001c12788d90f6a0c0c19b85f7024e1b840098454827f14fc0ab92b280f344840c88f83053604fc28d812f029e16c42d48fe3112245649558355202e093c0034035a24206447c1829b006a1cc400880792192150c42f93cf285641dc8ad860702de050a09fd121006245540c88f83053604fc169912f03f6144428d914713ae062c42f86490c5a456483b88df219107ee0189155224206447c1813f05a644bc14d803500c20254448888f25561ed41a9915b09ee41dca2a852d228e4d7c18180cb03f513de0189155224204fc169912f03223e0c01a80610536025444a929111224aac1d388e504a20bec37389d1066e183209fc03122aa150c09f41fb866e16a47f191590c16405c003413f8062455489081911f060a6c2dc87311d762e5c54a813f1fc6014406581fb285613dc01685890c021a744d389d7228e4d7c46c885f0c4641dc089915a8b73144428d91470316275c4ce885f108a456431690c920ee237c897419180e2054c16a8190806344840188fe30196053c42585b88063040475e872d1f06149409f87c100611cb6890807102a615140259121017a0b4489793af24be50ec8ad90c9102241da387c845225d01a60348709907e456a380d02d00f616a49f591468d2f0aac7c146458c8a44ba34ac5390a9605148a34645854e43fc16b80070c3b4bd430dc7b922b116e63e380068af70a9c87f45358c5602647f1898920ed14a640c83970829130e35481890c2d117600892a088ab13dca15858b0b02187434e44538756302a20dc0150022075a1f2c04927e90d763aa80dc83eb07d40758470850f12b4177835d050e12341f280eb03ea4bfa1f2c48d095a0bbc23892c714210f66256846d072e0d8a1e5c5d5143908f628f823c8587153c16143b1885e16e219cc6b30fed0bf623d8f98848b1b2477441cd8a6a252206bc47d01ad007e00f81cc84871f4c72640c980c2032211fc4551c7507fe2568696830f01040c341e788fa07fa0edc3211c59068624c87da815b11dc056419f89423cea045c2a50115066e246845282471b44415886681731b4424384ab00530f2c96a401789560d92002c19f0db202e40028241048a079c0918243002e117c23a848d09160d945578add0f6e1a94014881f137100a65898a67003e00a411f8af703b62a7424d8389035e233c74390b9115a21ec17e8202802f02e40cf86d9000a048c12183b114ce1af400b8029048a08fc72c925d0f6e) (ReplayFast.packedGroup 6 0x3e0c02690ff009201748a380770eb23ae405f405d808a3e0c02690ff00921ccc288800b2276144c8a7874f02aa0322026c845225e14440228f83006a443c005913b048e0a64890804d228e144c8a7883f137a3fbc8ad83d70cda41dc1d49440809b002c89d8043006a443c14c80451f0601dc4ce9319107e432483b915b02de18440a140458e1e00d48878061001644ec01b829f008a4e240264045808a43fc005913b0a22145c8a38759016d013601a910f053e0184005913b006e4634026914700ba2674864405d808a43fc01a910f053e0184005913b07c64f4413a874d066e456480b8007007a3f8c7159120809b00d4887829f00c2002c89d8037009a254444c8094809b00d4887829f06060cdc4c58f73009a001c80b87a522b1013635f800b227600dc75e87231f164c1c2fd897a808b00d4887829f00c2002c89d80371d7a1cac022809920ee0174448888f24f64aac3da9305114a08dc0da825106a61a9c17d839d074a01348a78081283a451c18191871ee60b9c1f085fb0d7e15544924081a2b61cbc17d800b227622942b08237260a1ed401a910f22421cac11c84d31d7a40b40328097000e00f417f878d1fc6057407c92a5228e1d4c1818f7310ea0cec2fd892f0fa101968879159067a514a026c00b227622942b08035221e448403080370c56060c7f18007009a06cc0329159287a40b202ec035221e0184005913b008a0a7ca37405791c24ab414988a4808b00d4887829f001644ec01b8517228e2674864883f07c605cc8ad4035806a0af489040358eb6002c89d803520ee01147c1805721fe4484405902d00ba21148978099054a144428b8779228e1cbc824808322b63ae42294057a242015c0228f83101638ac81681311fc5015e02b80451f06002c89d803520ee01043ad9121101640b402e808111224aac422912f010a43fc2a480dc810b0a9404240818122023c28880dd21fe2114152912e80af448401a9077001644ec0228f83229e14840408057225e022c87f8041101638ac8168fe300ba031c2b78091112249ec98386ed030d020609f887280af01147c180892192017c005913b0a4200d483b80410122224493d83bf01010116005913b006a41dc020875b1d764f1478490ff008a3f8c09f902d018e015c8a7856f026a448497a9159015203a41828007113e14ec0fd40a9914225043de8677000e144444f4057801644ec2a685a5000e15d418291210a9a002c89d89bd138610ec397912f22b60e9c30884ee808b011402b814d0a9e4c5a02bd02d00ea015ca1c914680af44842da92f522b100d601a82c31f0500d6054914f001644ec75d8087006e148401a90c900be015c87f88b928b601ec8ad88730e4e0244448927b260e15b42b7800702a23f8a02bc035219202a48a7870f001644ec3958521006e0a94738889124f64aac0c1930725fa001c2b082fb036645642d7800b227600dc39592fd05f6148498385610306001c0d9870122b100d601a862d0eb601fc02b9287228d015e75d807f117243fc044912f0eb639bc02b8179001644ec054914f0a4200dc043824100c627d429a8fe310e60134049889103c209ca054c549015103260c8902c81530b0c7c180350c5a1d6c005913b0e8a451c28b883f22b602a486480c9001644ec01b870f1ce20a9446d40a98eb620fc8ad82c31f06002c89d80350c5a1d148a385170b4a3aec044807f1cde44bc45c805721fe0ea42d08d10810321048ad4035908a04fc816808105863e0c897875b006a4ecc8a380a9054a032687f80b781ba4482054c00b2276145c6948663182100d601a912106a20642040c0810a6e451a040c13f0a92096a02bcebb054a43fc890805327864bdc1a683bd248900ce8a78fe9228d00c616a91208017002c018885f22a900c602b800b00aa189483f800d9cc650aa005c03322aa4484006912f0152002c14b82ab054e0a847c190ff221e012c9d783e50e7e517c134826b00ea0c7433d8f0f1729002e01891470152002c8648081001a44bc890803322aa41dc05b915b1c8e20447c1910f00964bd4193915902be051205bc0a90062451c006912f0066455483b93af0c463e0ca2f851d1fe6266487f40a98066455402bc53d05a5002e006912f0066455404080570af6002a040c03322aa1c7c38d90ff0212456a005c031228e0034897803322aa41dc02b90ff219e23849cd800b22b64ebc7c1851d1fe5002e006912f0066455483b805721fe433c95589a50062451c00591211c8e40f47c185190096497c0af914e80af00c48a3800d225e4484019915520ee391c7c182c70fc100c6006912f224200cc8aa90771d7614ac01890ff129a517c887862322b6204401fcfb9219100c6295800d225e4484019915520ee00fc15380311f06012c9d7915b00ae4324408910f02e61d9c15d8f7080af497c040815f0ebe453c01cc7c122b100c6005800d225e00cc8aa8031221e00e405b40318a564ed2005c00d225e4484019915520ee3aec3a387490e86451c88791590a562534435874525ea0d4487f90c90c5a3e0c0b690cf00be05bc1ee800a801b44840199155001a1d1c19a9146801b448475d800d221e0ae401890ff00ae1cfc440894d130e09a48a3807b062240b4036c317032100c6890800d221e0ae402d8f8300664554154803080b7012c2a281ef27e9))) (q (ReplayFast.packedGroup 6 0x19cc32d8a23145200dc520415182a215840b2817381fe183c3ae816f1b7a3d2c9f980ff0f0a1c2c25b93d50c1e1b3c0f986af2962213c927864b0c3e18120b7c66f0be6523a0b6c45d09e9059643781558ce629320a8c6731429052e0888130828b12d404741438fbe27f209fc10912f218da09cc96f0c2904d635786e48263135426b86c72536084205cc36d0171049e3ef8e508247122c3f98a88824301ac110411381c227b4745410b871e431a084c4d709b224a207cc791008903b63578843107a214c22f83f881d70da421940e98d9e020410e40dd8b1a36ea066c6bb0d7a33ea064c1bf295207c408a811900b900a625584870d6600a2063c44128c20672062c4b506da499a05ecc47031231ba018c3a725e1001600280308173001414340b7800a07d2014c005005102a600280b8813300140914097800a29da04ac0050ef9024e002882a812300144514009800a0022047c00510d1022e00283d0811300140764085800a0482041c0050295020600281c680f7001438c4079800a0e82036c0050e2901ae00286f480d3001434d4067800a0f12032c00503fd018e002860280c300141e1405d800a065202bc00501d501360028586808f00142ae4045800a09e2016c0050059010e03593ec807f0624148403d82220b9c77f4039888e256201bc477035100d62599126806709641294031890e0e82012c6b310ad006e9f1939510c5002e170804905b5001e005913b0062455400385110a2a147c2919147229e3e0c00d9121276a24fc012401b80624554005913b000e148c7c1851f229e14548a3801b21fe24fc890401b803644bc0038511001644ec01891550a3e453c28a9147007a148c7c1807722424ed40af910f287641dc86788d90f6a4f4401f401b80624554005913b000e148c7c1851f229e14440f784db2241001e018915505a6002c89d80070062455438e8033228e1d1c937801b1f0600cc8a38063000e002c89d80370072024c0189155006a3fc40b240398062455401991470e8e002c89d80071a2500ce2988034803700d401980310f964552003c01b000e010c01c8f828087010c88782970062455475d82ab05524484897804521fd00e600d8007006a00e434a9158808700c48aa82a3053a010c7c14039806245548908039221e0a8c14e8f8305ae43fa01cd121052e00c48aa8ebb0072011497a90ff05523e0a00dc01b224100ce2a5914e803700d401891550036443c151829d05423e0c87f912f009207bc29c854b135a00ca00dc03122aa006c87f82a90c3a3e0a00dc2970062455400d91930c3500e60189155225e191434b401b852e00c48aa8ebb0036004403d8075010640b47c19147055644bc4408039062201b201cc88104ca09a41dc86f90df60d1c14782f907fd00d601a8f8300723aec14b803122aa4484155912f0546443c15490ff008a1f1400340458e720c840078267002600441e083b911360d1c38182f907fe0a3201cc045008e451c005913b006a3e0c01b803122aa26a49cd804d0072453a026c04d1fc600c48aa800b227600d47c18037134a49ec0b28561224205742f9404d80624554005913b006a3e0c01b89a524f605942b089a92736011c8a39037289a453c81683db0ece443c0308f890125011e005913b006a3e0c01b803122aa018c7d089a5135249ec9cd816501261584097934f008d00e67fb902d031600e2022c00b227600c48aa871d26da1dc48a3803d806245543a481b0806b44840189155006a443c01e9147008a43fc15d874700ea4c6483b804d049a44ba026c035221e0aec01e914703de1bbc4de825a808b0ad402489b5008900f60d880358062455401a90ff22420b5c003803d228e24fc09c403d8062455401e9121054244bc9eb86ef008b057c12d403d807a001c01a8043a1fe0b5c890403d806a43fc024803122aa002c89d87c72242453c163893f02be05548a38b97017a40b4021927b007a3f8c18f8e8c8087239c0838302806b00c48aa829d006a26940224035806a451c890800b2276010c0189155053a49ec9558165123e158417d804d13461ed402b8007014e01748a790371fc6056407d405d84de07341ed902d00ce019202bc03122aa0a74005913b00864aac48f927b0f1e0592026c03122aa0116005913b0e3a06da01ac00b227600c48aa829d1f82448401a815f059100d67b9862d00624554890829d001644ec01a82d1225e010c02288e724f605944e98561008f17cc8a74045806245548c392b507ba4324020c1e5144900d6890800b2276010c0189155053a021c75e8035229e057c5cb80411ee601144738303066e0dfc02b82ce808b1afc021871d24f64aac0b28237123e155435385fb079222bc343404180860a744a58951255621dc48f9035060500d6890803122aa0a742eb8b9702a63fa2018c0451f0600c4890805d20ee011c01a81e9135a40b402092cd137a0d52020d121008a3e0c02e9077008e00d40f489ad205a153429d8078806b010487f8035221e44bc14c80451f06017483b8047009a00c42a793991a36432202ec035221e010487f804d001644ec422912f053201a2020c845008a3e0c9ec90c900ba41dc0b7800b22760104026912f12861c2202ec0451f064f64864854f009a00d4887947b03d644bc20b80c4809b0134018c04500623e0a026c511008a) (q (ReplayFast.packedGroup 6 0x3a4065924683eb08cc5e941cd895649fa0dbc4a724fd06a636381b6811f12340474127824e06463398b76824f2fa40d4819117d612ac093848d039a2ed41b584cc839b2fa409386b91e5a2f740db8b8d038f15cc5bb41b78f4a06c608890f5253229d2093cbe9174a06a45f481b1176a27e45ee86b31cc2049c5e041b183222fac3348bdd00523cfc5c641a990e22f4a0c8c86d17d1061e35d85c70aaa43d408887a7259505e600a860482e71b3c25484870afe0d220a5c7f90cb204c63ae93f30b41049e243847f28c2520433e885317c61e2c5ce87df03124b6c12488c7118a23dc486949b061104262208e2e80d304040e04061891a3cb42798dbb0e76214200cc069003221b4030401980d200641198227021229a42938a14821301a400c8233044e061c11886dd0c1e12dc07f93d520fa1ff43cf810903222c52084cf4f019e07cc243857308e6279449e933680c301a400c8233044e049c591401980c2006403486a5090e518408488c5115a232c4b8899102622d440a58b410d6639844298af50fbe06c20a5c0690bb6052a098c0690d4a136426b88490d761a1a084c06128c20064034813100c2006403486a509a6135c96d810915ea1684730878b0d662d042ed857712ae26440a5c0690d4a1b7c35e8127950215cc526410990da01a2030c01902f201a44368b22803305e400c801706ca061c24784b50352052c564401980d205e409384ab02e651845a281091cc2168422087f31c7a1a2435980610e722cdc15983d70bb62ae40c280e7003105ce0bc8172832b0dcc977417380d2174c093819500d21a940db86df0ffa263c0b983f2827f0a5420b4127824e065403486a5162a29a40d4813f0dbe2be44c7937902e725840b94127832a183c3fe8127162a06dc0d4c5d300d1049e09381a8836f01a435284d909aa3fd445d41a98ae629020cac6b900d1061e00b8aa914d1060e1cb94ea82f321c40344109968a0424574415580ce219a084c06925b606244628971030d028e4108817008901a608480a3163a01a40d440a38212028ca308b4a8147042452386a90212060c0aa88c125b62bbc0518a0b089a51f40618b6908ce0de401c4155821201a45af815502f1060e08481830ae629ea0c1c1090d5201a45af884909b2135c364892b120a06da0bcca7b032a1c5c5aa4069821201a458e84ab2906291a034c109039a29ec24a818316aa1b0c0bc8069169607d4581812315de4b6c46088ad245a24d410781e9038d07d6084818316aa073453d86c302f204fa0e6c179021207d459d80ff0f3e183c2e481cc83eb04247828b0301fe183c0bc806916961acc7318e6100ce2bbc3bf821714d90736084818316aa1afc0348b4b0d52136426a84d70b6e258c4948ead08164f520bcc10903062d540e68225034a29ec36a84b72462040435f84d909aa135c30780ff0ffa1e7c0bc863c80d30424a308e590fea2c74246804f141601a41128a7b010a03fc4a98097814e4fca034c10928c22c7472c848d157a117c3f8846111c61ac47308aef0fea060c5aa809714f6125401b8b03103e4de479f8ad300d201b459d8507083a197204bc10928c22c7472c848d157a1ac47308aef010a3c1459d8b03092204b2034c6b110a6213c23087950f2201a404b85ff00d907a611290f483072074368810910ce117c25584b5163a2b4c0f481090c1e29ec42986b3167608942e4818283d304240f48b4b103a1b4443384ab163a183c53d82250a122c0c3ef8a6d0fe62bba0f4c81d0da2219c22f8e5883c3267ca1241cd821208949ea8a7a838f2b4c25a81a5092a0894084836516aa06bc581881f07621c445778257154d06de0848223148e282c977837306f22b4c55e81b58f4a127c69541b189a613640c4861882ab136426b884902a906a64378b5e8317111c1eb418789a61364350861482e71e7c26a84d70ba616da0b2d4a902320454016413f89b213540b941198232265a098c86d16a100a636a8028821710bc085412781fe1e7c30787fd09b2135426b86bf0c6a25f44448e970b81006626984d909ae0062084c1270cb604c408493a116b1049e0848165149a04c4084813f02ca1b0c09381af290e2c22093c1870d5204c426984d909aa18dc4bc896f024e184a09fc109027e04c40c5813f0262061c26a84d70ff606a47c6418b95024b640d88a048213212409f818709aa135c35486c50212258c0c5413f827e1aa40c3413f8cde173c0b28b330cb619bc59586c1027d05969d08130827f19cc4248131036a059409f84a5086a483c3fe81a51ced06d64248165101228a20d8c79f0ffa06420d4c1a502020a12098c1310ce628ba0cac4d909ae2124360892c8323136426a84d70d7e16dca53863482cb136426a816483171e842db41878ce6199451d40198d4e15e400c86148307127c0a5413f89b2135409f4179a94e1702098c673026105ce0d789ef02a34b4c31b41318262054451b85ed0d5a21844378a4c826319cc4f2886f0bae19cc0b981830d9a333c0bc813104522852098c491026228520bcca63045205e20b9c673149a0764367866f09a6135425b907d27aa03fc30787d3031605cc35686e50c96090c445858111ba47020c1c18304522a020c1ca8102f31254098c10502610596084942882ab1b24496415190de05540a882250d5e1b340a88e61199e) (ReplayFast.packedGroup 6 0x9d21e2c66917510f0e3d087a518810f0600b8186877f19a461442538baa094a1cbc22b072d0afe117875081d312bc07440c7889a031a096c02f0259060e40c8182838f120c0e340eb85de03aa02dc2bf00b5007e159801e877b120450d408b8912022a1dcc6a51f850a9e15393b6876317545b943ad8b8e17346f241878ba621c461a8871030d0d4e35c86de864722dc6b1430f90da338a0c3c26b06462fe4631830f030e31aa187c6d117f220741a9426b90e209aa13dc6df061e09ea1d4c8b7183909ee071827a874f21b46ca43a590da37da191c23306450d3602b92528647473c5548ddc854b21b46f942538b8e2f3a03fc523064500be1a69039074a0d34017871700fe094c79682a4805f00bca30834c805f0d3400b807f090a094c36c8f2d0bea174c152832709523d3c01784cb018e41ba152c2ab10da0a921d2c01706990e4696d8b82855721b45dc42a5972206a45f0429b90da0e82146c4cf065502f61c8925281471d64170407f869a40e41a6865f05664d3414691850db20d34331934d051a4ecc32f8f2d00fe2c7c2fc80c10caa01841598017047a028c060819d06ba02f4857909f05563d8a146c65f1e5a0d3436c8663090a01fc0618b1f0bf24d340608017051a20fc428832100060a6c1ae40a38b421fcc3c980a3108d0a3632f834d0cc601fc9a680c1002e094c1e3835c80ff198c32f86d9069a4d3406086551e5a005c2428253086a1104a608843018e0a94422868b0d1221442fc8b1f074a0e9c9d9807f05190e9e58f86d90bf203041ae8a4906523e7c0468c6d017a3c6a1d2c321229a45248378f7900060eb41548c0a854b205c15243a1820a041c65d4399a5f60cc2152c821106e0e6214dc2a51f4e0a6c8d342a5854a3d1a14cc75705320a8478c4299a1ee0a648854399856a2142041c1e309521b4c0f9821d0106034432043978d7a0ff4464430398822fcc1818c3886bb21b460d43558d4a0d621a6c34d1e5a094c4388bcf10da2f5c5549499170e06a45d643538aaa0444201434d9e5a175436c85f510e20d34436866318d50d361298aa929320d260949027068f04140838cae85831fcc1ea922f25d1024e36887930f2e196404982c080ff01fc328433d90da33d219dccdd25b632fa19acdf725b636e201ac2ef00690c9e4368be6863f00bc5ba431d8d7229d218dc6590a6508f67da823d153247ca18bc4970942360a090c4b302410286221836904aa0284a4e42d58d420b5217fc395224d0bf635086a319dd0b563518e0284a71b6412986790462005c11382cd90da2e42162c43f24aa1fcc2d092ef0642390215cc01726b109d62e38be084d721b45548c6a84a708c41298c711e8208cc12dc86d17ad094e38b8017046207fe4368b7a832303840e5412d81ee40e409381ff04a63a940c88f2d0db209ac15c81130259094e0ff80f70ae607d20ffc1270db23cb413585f504a63c140ff425381ee049c81c82750252409a0ffc0f70956121c0f982d30daa183c07f92df05f204c43c3822082f3530418d412d90da369207bc0f7025a049c339822f18cd0556803885b2015051e3c88062825b0b340968179028e3cb4129812705aa037c4378ef519fd051e0bc82cd024e04b407b8f2d0d9a3e4c73181d908f6175c0ff825b0982051c72c87f508be1e440aa425b83fe096c06f8ef5198e107c669425b9a92107c6aa4147926624d449c922d115a22ac16280df0c4e096c0a342c5956e329a0bcc0f7059a05e416242d590de35e20bcc12d01ee183c07f875d0d5e066c36781f31cc619bc04282d5102a019c9f9855b296205e4302940924e50b3607b867318cd04b607b82ff025a0b164378673190d04b607b831d01ee049c17f82cd0d5e0b3c0ec8f9308f60b143398c4d18b604b461542c588ae12446aa82fd1cf20b12166c317059a21bc7668da4862f0c5c18ec67318f10c5e18b82750ea10c5e3578673033630f43348c2a8623123472c4303820a1b1c98f87a115450bfe0938def01ee1aac07086af1f2636d420788c712b62a6c3c5878f10aa12346af42f98566019a143c0671df903de093804f024e08c411b8871024e0a1c2ea86a501ee357c4e389f9020a37bc16a8cde81ef049c1698f2d19be37bc2fa810501c23f7c07b9026850f21c46c882870796357a143cd91050e3cb407f860f1bde1e7c0988db50d72041c23f85ca85ab03fc3078e6305910b4e15980ff0592183a167c2b3012240cc036881b1df90b364378e068593205403642c581c61e3c18642c38f4a4daa15ec7d90302181215cc86d1c0d0ad63cb8793008908de4388236854710e43f989c8850f364466f82871e5a37ba14fc6b9020e0a763d28a74852712142b2429188fe080a143c22b0bba27ca07bc0f7267509e6272857884ef1f7c30c41038bbe040a128c36b211d0936126825084eb04140838cb684e7038406f8d6a84d7179c77b426990da34da12dc10519ed094e24b849519fd07fe24a81fe82f305e4a1540198032220a128c0191309093e00c86f6849b006443f4241803221e211cc8c7115628ca081c103028e229c454922d12ae4664745423790da37ea110ceaf079a384c1cc421790da35e20ffc49119a507d64368c86838f12ac672419190da33fa093c12716ee19cc5f481f5038e06420fdc38f172506465c681270322089c5f440cb895e))))) (q (q (q (ReplayFast.packedGroup 6 0x66e96d8425112d052e52992da8263124c20f838909ba0b4a07ac8f31389000607a8c7b0002121c0278b790262417461f4131809e2de42438131095224f47a7802b241e49fc6168c4f183220b43d28c5d0f1e092413890f921d627a487d41318352300a081c0ff0c1e07cc0a5400181ea0004056c04f16f1000607a8c69000221bc64489530c1e03fc78293d50ffa04c462e81a5015a313a000c0f518d231ec6018103185a0c4464081a9187e21bc64484b500020b3c2018c850d12313c667883b18b9040e07a84db18f503d607a819b20724e8415f8f9328c2040c61c8c7d16e6312463b92db118248b46e383a917f9040ea308f93057e066c81c87630f164e84243920f0cb605cc1df8103057e3e4ca308487241e196c0b983bf033640e49d0812906061e8c1e8c1070f6640aa1dfc1d5033a0c7c97c905e8207301435580e102050afe0cd90391ca24e841bc80c30f6621047ed911c851f1abca60419b8ec6394439a879d0efe029c9d08f9328c2066c0ce828f187231f46248c770f460624839428f9f2651840ce93a1051e03ec26f82bf183a30bc60f8c290f4606247e9428f9f2651840ce84871516483c14782bf183a307c61484e1031241920cdd4611f2639443b18735090e19f48fe8267033a03ec0cd8c27189231dc6098b7303120f420cdd1fd01f63e4ca30819b09be067460f86471851066e8fe84df03361d8a1d4c65b02e5066e3c5853c81eb066c07a83a91846318c3348c34875303d41d48c2718723e4c624886f18fa076462b841f05a624d445692db18ee39643fa809722d90ea607a8f930752307460f849308ee0fc40ec8c21083e130449a88ad25b619941df43f190de30ba1d4c0f5057f19a43c784d9075103d607a8c6309b6308a07ac2bf01ea21bc0b78c7c81eb3e4c6248dbd17fa21bc63e81d9293212d41fc8c5701ea31e215fcf930a76137c437853f16ce307c6178533057e076425a83f91182040461084ef0ffa24541f883668a7f137c3c7853d8b921aac45988b68a7721bc6de8f9309b62fc460f8c2f03b2526461080371855136e3c786ab09b514ce3558e2889b3231c35580e709b1066e7c994010fe2066c3ef8c7718c614cc6244535883e397a299ca6d18ae0764298c86f18f9143644e850c8a432fe41b4c86f18090bfe17784ad05fd066e0cd83690cde123472c86af10aa214c39a84f30a2214b427287b30a061e9489b4369833619bc299848d1cb21abc42a88530e6a13cca60883f0a620c841b480c126ee1482299c2ef0d5e123472c885510a61cd41b68f2b0cde14c6288852d09ca444a296cc6510de320a154c0031f6e0aa4905452b98ca06246224521983621bc60745118f023182286c75f276a0d82281cc3509ef21bc620419b891a1abc42987df0336051402684f689f70a543b2886489ef3e4c72c84f709f606a45fc8bff14da2fda280c1a917f113ee0d48bf489ef30d46198c3114da30ea277cb6717e2072c61044df81c2137a270cc2104e2301a26fc0e716cd040e620810316f5136e45b80e7118e13664ad843c89af199463244d590e237ba015c37b0055122624486de89a7179c5d8424d8a02140c12644cf8ba61c8224bcbcb01be3542169c47909261302067c2d3096e03fc30793d5026202740678eae89133cbc4c7447381fe183c3ae86d5090e12a40f98f0508060be416993f305e63abc7928eeb079911c649e83fa87ab0f5445b445590da3782229c483241d10d62ee8396886713fc66c442f8b8e2832205c3c70b410fee36a84b70fa64f5483e81f3090e165c6cb933707f5100e24487f30b420acc3c989a085eb0bd40c3410b8fe6042a1fec5690c290f8608e8f95148502a643880a9045a0f84a4c82a487c308b400b83e084d70924184422d845a0ff413543ff90e2473a1fec0a9045a1b4c515802f002e0ae4436878f14622dea15cc86d185d04961b684df00ae12349318124845b08b415c887117f10ae615c822d81520ff411683ff10da526463543ff815247f418943fd8152526405486d907fa00bc4368b7b185e17744388c6b094e121c92a867d105a314460d82490b250ff635e80a910da21c42ed8c6b094e0dcca308fff19060d54628435f81f6071218dc86d10e2358a187c87104b50bde4368ba884c309f416f4187895a4c9a077c86d1ba502d60d9879d05ee0d7a04cc43906e209f405a938a812713949f2408b90e20c3a019c42f0115000625a86d129221ea404c8867104e1eac177836d091a000415a80330f35000624684b506da0bbc74480930d1e0004238878b01de488c42b853304c21fb40364093896a0db417780932792488c07782610635035e48588f301ae32c2054c187002e02a21f2c499289502a64368c7d015209ea1f1c2e7093e15543d292ec815302a40c383db21220404436823116f61ae43d28a7512c622b47a78655127a31446418fbd185d0f6e43683c1844e3012054c187002e02a216ac967077102a6054827b90da3102054c18704f61a7c054827b030e518443682d484f7061c00b886d18fa21b41e083db04f600bc61743db90da0f0401783c484f7177435c827a87830f041ed83e190da31f21edc187002e21b40c381a9180a19a449e8c2e87ab171c79943d181be09247e343c9890a0de496443c788ce3cf2131c057056a0cc419782f3099e098c02242758bba) (q (ReplayFast.packedGroup 6 0x1ad442a8793052a405c00f8413082e0e5433a81e500ae17c40b58377064222fc6878c99192206c20fec6c702220a720f0c00103c209546bd8953195208340fe42558d5617242aa878f01ce136c2be822512aa257c47d924908b60954680900f1c1e03f414542558f1e17242aa857d12be23ec924845b12aa254ca4c8cfd01fa0fa20b0c0b106e205820f0c5c90aaa09546d38d7b08f21e3c35580e703c215f212ac5c90aaa095436a8f4120fa48ec0808e1f0d560efc69e8d770f4a1afc14e891d1112116c4c085fb1ae61fd404b80fe877f11ec355907d02023d04073878f087a25544af896111f650946d186bf150e29d212ac3bf1952083412a43bf88f61aac073878f09b610f4112895f197223eca12439f8bb23afa120c2411a8d064e227837c831b06340c9802c82ab38340aa82f98cc6383a12bc2571a710b3e16786892922219c3d482f886d30c440d48da31b12367c4f7883b119e35fc4568403088e2734233818522050d36050834c855310dc9c341fda93211ec24a82a9096a061c26d8d771aae27bc467922d115a24cc4e68185006e13046a584231cc238f4685868903f90cae03694908553136c12ac1a91a7907f6a4882f100d9061e667881f26f210ec34886890f561ea40c180450fde141c4274173a6ca373205ec377017905be96d839e817b095422180bc82ab11ec4f7883b119e48b46e688ad12661fcc4e68185088a0efc69c41458d161e4c15a884d05f21f72056c47b006e107c4618cf8814f039c6b0404d9b6e0b94245818680030004056804d011e196c05340c7820e04145f940a782e6029c5b9822317f9029ea3087630f1605cc72893a1090e0da43f9920f033a029c81c815502de172409487b30f420aa493f80c308d2107422588410732031c0a280d506564b747728137042a07f2154c7631ca205cc1ba832107321b84337883f01820aa20aacbff04462dd2053c173090e483c72887e927420da43b18735014e1e7407d84df10621dfc0b785c90dc205521cccb6504462fba1b4cb7b044630120a2c8490d4e17ec0a28a8517e505163d385fb0d4e21245428144811f02b432d808e851f13948fc408f809a02b40478379090a0a3c061414597e62fdc5fa850d17dd031e626854318fd023e047804d015a00040b98a8b0cde21641fa80c718f2304c27f87a10ede47f43b187b3014e16949c29204818f121c8fe876328c2483c7c9878b0f42031c6158bf1183a270461040c78bb221240a2836918022ffc0638bf486d31b241f141459862403461d408f809a02b4000808f090a1fac1bc8c870cde0f248c8893d20722a2c26683f503aa317c6028c41183611a40d7876f04e2435486894ef0731023e02680ad02e60134056808f274231f2047d3a1180a321c61786c323fa17241f18c40809b02b400084d7009a0514631808f0a6105be357852c828b0514056800109ae0134355808f18d621242aa94011f260c443ef865b188a319463385fb01fa25b42614145800202b40a2816f10de14420a2c4d7015a00040268dbd028a13dc0268dbd0f661e9443784bf0cca50047c98c8310860674628818921410516056808f896e023a07ec6bf292d013602686f0812721bc5bd404d81fa318c5fc86af091a1aac0268c6b10921b244298f930cb60c443ef8c4518ce31942aa85fb130625c4261404d8d5612343578bf9009a523c0a28c530b8617bc42a8c3507ea1e2c08885550f4a1b1c4c685bd18ce258c32989570126319207ec0fd044a0da207ec48d0d5e0134a47814510a617bc42a852f07ea13ac25f865b012240cca608835107e075427d886501fa53fc0af84c489d708945fb44d7815a135c27586af0d9e14b657886e48a2308bc5bd44eb9b7a152c6de8511184613ac63588491f26196c3328c4518ce3194063c6c1018d077608086bf0aaa17240ee45119b7a1b3c35784eb1f261b94332866f0b8621bc2968511185e31443c7900c89af000426b8c63044a2ff226bc00109ae1bc213cc6a70aaa171413c44d7815a000429e88490a9a308c5fc86c91f26196c6228c67018e135a2a6c86f0a7b14f42ae8bf1180a2fcc3c7948f0a9a524c2e185ef09161e7c1fa8bf50d56039c806843d17fe2554329896104fe30022aec225184631ac61a878f291e1534a4985c30bde122c3cf83f5188a1aac073900d087a31944aa865312c209fc633454d828a13aa29ec3370a7a152e63184eb0a6114f62a5854d0a7a21bc611454d90de2fe22a5c54b185e14cc602454b866e13ae36684eb08be45b4433875d106a4fcc96044eb8d5e215442980a7106a4fcc432427f8d7e15542e28ac4818f3ef42fd84ea815b02b413f853f207209fc29f8c3f0f4a0de40e687b30186031ca3084411902313c2a1c189212d14fe056853f23fa09fa29fcc2d187e31ec3c786ab0902039ca1288f9126210f229ec6c90b920f8a299c5c90d8e0f8a13fcc69250a14cc000848d1da207cc36a84b727aa1f4c13f860f02fe3abc17c453398d24a140568533000214ee4a98ed08a6731a49428c69187e124c6168c7b0a66300c173907d020215542e487a51552247435f8c848a6700041038ed08a1b0e2412e4083810605ca277c4ad04fa10e40318ef289bb137421192a889bb30342128c4289b3124c1dfc42309810d5e40981e8860714349c242d387120d5a15fc97f1209) (ReplayFast.packedGroup 6 0x31609184b90036055424a84b90036060c06281a5199e02ac05c866d0d6a03ac45e820e818b107425886b3103e03120c1c4b1092a12e400d86b308f61304499922d103e333c05586b50876083c0d280c59cee03120b2cf3f1a1d055625a8e6302aa01e4230816500da293c02241658fd2238a0aac7030f560a1a09fcf3f079d032691680c913de02f207ec18f00ba022480e40eb9e7e367a064cf3f1b450316258881f151214a49bc813f10a902f679f8d8881733cfc6bf40ab9e7e30fa053c4b90ac2006a052c86f1af502864378d008137119c236839306c501367de818911a1006e00d8df10002013467993b1019e35b49d8895320fa4f547368d9d0202069470f8ddb05ce1e941a18901122e183c07f87fd103625cc9f985a11b85013600d8df12762081c00d8df10002013402c847b0136376c13183111b3a380435481e9119e48b4456893325b6080c10084d91b8603540c280bd1a5d026e0628d9d0622048c7008dc306ae4b6a026c207003600046b6804d00b2061c6ed84b51be211e424a94990135013600d8d9d040e0164026409b9c0a00dc4f78dc3119e48b47308e3d115a24cc344869f09825244100842300da06141788d2e809b3cfc6b6403386e20aa200fc36d05de029200dc01b10b200040aa801f0066013407e8ce10f420c446fa86c90136374435584c70d9215540cd409b8d56212405c81010aaa1e8453a831112c637d40648928809b00cc3558d930f460134670809b1ba2029c48189dd0141029e6928dd104e21b141a08101038237e43368555033637d204dc6c50d5621240e794a91bf204042aa829d12c624a418880ea809b34946c987a3006601346e88271098e1b2425081af101213a41fb89dd08b24852026c3111bea1b246c986ab091a349442486631bf217ec055804d0f1616844288db70fbe11fc04d82051182231449689710ace186204dc6ab0aea15ac176404d862237d405586c90f462124053804d12ae026c1cf8b98809b26c402687cc815706140c4810b1b6d029e3b78b9881371aac4b783fd125101362ec8b98806700cc6928d610f1e029c355804d1ba20774240809a814313a4263404d89021aac3c78d25009a23e49108205030a042c6db8fbd2679026e45688f3040a082c18581851b6e091c0c5404d8136082c026830c806735846c982e709421e3c42480a70d561204a1286eb11f20e1c9108039040a36dc0c4933c803f055400d88590002007c055803301fa374467080a11b6e198c6fc83111bea1e8405ac4e919da276408088ad0c620582055c1550002006c00f86ab1b261e8c0558ce10aaa1b140b28dd10cda37d40cd84c68157055400d8d930f461284000801f0d9202ac6e889e3098d02ae1888df501620ddc22780ab0d56123414b8b1907ba0a8c33185051b6e37e4048847f031217ec3458183056a0114428877b05e61f7c1968331048e035410288c1118a2754486897110ba0edc30c87ff100a10a42738923049d007e6b081b11b26029c3c780b51ba2007c0eec9d9098e1e84274401f92ae007a05ac3711ac21e3c05884ad013209f4a5a8de90eea176405a87f50b4237d48068db68363358417384a10f1e212405386ab0902509437588f9070e48842278205030a19b48818df51f7a36da0cdc8490bf643a4274418b8fe6062a0b2c3770a0a48ec344809082ab21bc00d41258caa37d205bc47b033502863f980a104aa1114011818c81571dd412c82e2803f19d46f4866d016d006e000801b015637f400f8dd10aaa17240678ce10d8e098c6c987a5024a16f44b588d71066131a092c101022241f4670401f818a007a075c5fb1be903262fd84c6815737f405584b51ac21e3c05386ab090210f44af88cb040a06140648db71cc21fcc22385a11c7a1a241eb873906550326199933c815737f46b08d9305ce02ac6e88499019233847a0907d03ba37e2064cd610a66364a05bc39f1be902ae6b08d931cda14cc67040a594860084259811d037206f41f0805702c100ce1b6827d0d3203ac21b80aa80370784000801b014a04942468495044a1b1c0198de31cb20552019c49506da02e401981010236373410880b7245a03244998256824b340407eca43096604740dc81bd024903261b680b905fe10dc13e80ab8236045c055802c814b06c468082f91b4e124c0528de30d5612343d985550b921e940648d39084609c472c8e0d01fa24244aa81651b9a1fcc22385a11cc247ac34491bd0642055c73241659cb238342e486ab0312027c3ef88510f1638d49f240c986ee02c422791d1237a17c420f8777132a3732052c1f30d5610eca54923b095e073c08086b51c1e15542e487a5053a247444482e508b6260489385fb072a38340b280a5019106c60d88da68037006c131c4b5059d09561b682ef0699031625a836d05de123405c811b016e0bfc963826305121eac062401b8002007c067801b1972089433183688037387c00081b119aa006c66482550cc633f200dccd51cc2100c3f984470b421a242338e4111d20c8464c801b1ca509563d285c90aaa1aac1888cf9091a062420f8389015a0954648827101fa24244aa85850fbe21443c593e509ca19d467540fd91fa03f422d833e84ab0ddc2278a3d0cea17c2067c48d03e6033a0d8c2250351007e24684b108763c1440f8a8926f2333c9bd87e90f3e))) (q (ReplayFast.packedGroup 6 0x36dc0aa847d1bfa03f4692824900ba37441a5838905a637e4394812480bb00cc07e801b095a042402e8461104a03c43928bc904ca099c67393730856166c00886f90bd64a1c7338de881e336dc2038d2480bb10ec2568d2502aa37f436484a30d6636dc649805d245a083c90b81a502021344731852907b21e44032405d887609248b3847d118223c496d8df50fe24b5c19c91750f161e441d5830900c61f5c17285e501e20172084c0331b6e006c0848461087612b40aa8dfd0d92128c3368e631bea4b6c460922d041e0694294936100ca0d445274109887605546fe86c9094636dc084922d041e069403c88231355042646089ce81fb00cc00d8db7017a374499e883b098d03c608b80fc817b0dc4058844f0d6609f4a5a850505b21dd4392826d01e202f4527877f0f0a167a05ec4ef0089017e05580330172121c226920f151620b402f80bd02ca108493240ab815630b2075ce610d6619a467940ab8156300a06dc373021102ae0558f91011d02ae06280ab094e0dcc2438c4f28c200ac640819d183220b47a240ab81d602ac6278c5d0de630fa055c0ab01b503ae90880c481b73cfc6d340c5806631a205ccf3f1b2502ae616853f1806055405540a789b637c2052d21513b9027630780ff102a02743368f12813f10ec2d1819f070e13f2019c033014a00cc04f80a702aa35b204fc033014a00cc616809f0066029c6b680a19e824f540dc86d503e61acc09f409f8066027c6ab8d3d014e35b423d84b9195208347c88d4b092614d204fc033014a30b409184b91cda08346548d3d2646052c6a5405f81723322019c4b900361acc02f809f0066050c08e815b1456290c34980a1250a06f40dc808902c202cc73084b90696036c4378dcd1a72092406240db8e4a339c2cf40b3816617ac0b140c59c1e37fc21384ff22f23f9c0ef923c8143047406d4033813e017c01984b900361acc23d80c50c5e028494287b310de39846d38de31b9a0b9c3d2838901d60df469c8f01116103ae43784bf0f4a03ac47882e716b6398c359812f052e02c42278fab1e2a249c2d18101021e04340e08e0f02de1e2c3e28855109e47b423187e90ee61e24022416f85ce5284925803b03f209042fe81ab02ed03ae17388fd081a0f9478a844f1a71031604f805f0972006c0628143295212bc08c81bf022a03ac216818d189607ea075c7b3295204040df81cf095e21bc25f84bd1cc619b421d8da71c1e373470682c30f4a1aa40c485fb11fe3c548de896f0746055c1c380eb00c610520a9c5cf14bd050e04f803301410316942809f8972006c0aa809f1e0a2aa49ea86d503e612e400d86b3018a06e409fc66d1cc6183c07f88151e26019a062c4b70daa1acc121855b1cc6019c307409f8066300c33184b900361acc7308033027e335465c82e71806017c25c801b08f6332473187a5013e32441be826704923b0c458409f99721e943368cf919aa0e2420f8cfd05ce124c058844f013e050c08085a31e1a19d4062409f83121afc7318389083e1acc2e185eb19d613fc0a988c1121226bc199809f075e1f7c182884f0f9a1e443b48067108d054e4b0840d029f1a142db414385ce124c0b180d506662304463840d11ee3c343e494a0827f12e400d86b31cc212c40198cfd19720b9c2498c0300be12e400d86b308f6332425f881f26f210ec336879f19f21aa42fd8189027e23fc19f823f04de104c2308a890fbe0ecc48889690c2d04fe0c485fb0d52333c349843b26f2207c456896f0666035430a861709c61f7c2cf80ada02e211a042c2491921017e019847b010a017c05084b90036047406d86b3250a39840568f21030a24d206dd4a92509017e04280330972006c35980a100be4a1473084b910de378c6e6813f083e036a09fcda70262378a06dcea303263a9a056c62f098221bc0b9405f88f612e40979285037e52a472587b30202124c173886f16b61e9475b911d218a168c1be814f02a605d414b8fe11efe036c072805f0481021625c801b02aa12e400d86b31cc200cc04280ad1e8204fc70f803308f6332466a841f098224d445692db0caa33e209fc509010902b65548c02810b12e400d86b31cc200cc25c801b0d66021409f8e1f1cc619b405681f30daa183c07f93d5102a019c0dc8f12815b33f466480ad19a904fe0428033096239b465c8cfd1992124c173881f26f210ec336879f19f24b6c2fd88c111fa0cfc137841308c2050c54440c58b9e33aa042c47b006612e400d8c3f189e300c2498f0518ba107c2608935115a4b6c0428c808067089425c801b0d663984363886f030604fc062849508f632246e6816f1bc600cc0808211119e22b496d828a82df125420f84c1126a22b40b74033806637320c1c0c50972006c359818b1cc2060a0c5c6c92771060e09f80c5092a3c849428183020208444678185915a4b6c437828a830721bc790818300670a2c24a92db016e230469c922d1cf600ca0c1ce0f1b9a00dc6f1413f844a031479f8e4a81d71acc3c89219109e138c13b40c5818a03ac25c82070cc63b42075c0c52932031424a84b900361acc23d81831cc202e41b2813f08be130472c89351e1603aa0c1c509018b089406240c982221e944198cc126d5031625c801b0d6611ec0628e610972006c0648155027d032624a84b90036130449981550191) (q (ReplayFast.packedGroup 6 0x31401488710192337c7c884d5044e06a2064cf910cc602a2062c0c9018a21c46be844d10da365c6c040c9818a00a407580c9058a043406a40eb818a00a407580fd058a042208ac5e30dbd043e2ed84d282130424086ca8b00bd042615585e705361a9443689c71a7d03f60e380ea81eb51845d940eb818a03ac223806710e20e9a033c7f31cc2100c2d082b30d12119c3c9814500ce211c3aa886281d7031401480eb10e2122c3f988530d6634ec6c6886d116e365446081230cc648b447a40eb90e232ba06ac22704622e02064c227046632ba062cc31018a11044368d97188103164388c34812b18cc003402990e200a406280c90ae602541d340c98ae635f2062c02910e230c47a78c348157259ca55402990e202ac0628029019215cc83e81011cda3d046da8da91b661adc24c87a514ea25ac48382c3019e350a064c0c500524f540dc8f41013b1b540f9809c8053031406480d5005202a42384029818a00a406ac0ab10e23112062c0d50ae6031206ac0ab10e202e2064c0d5019202ac43880f50c1e3c1440a848d01d503d614980b881ab0324055887101aa15cc5dd40d5819202ac438857301a902de3528231016d03c635282310bce3a5c4e340c9819202ac43880c508e63112075c6d5096e03960f98aad05e6088206ac3cb1a8503260558b6b01560f2c60f40c5815602f64368c5080170b84005925e817321b46dc40ab812a02aa05bc5e7138d02c648e86850b4502ae43880ab21ae21b435286631bf652b43d285d31f2219b46f98df70bf602dc4aa896d131e1b7c05880b4816f258413f80b58cea37aa058c4e504f207e430a40ab9e9e0ffa050c55528910276359809c812f267c4764095891612dc3f9840310a203fc0d18096811f384c1b3408585ce0ef2040c5d506a5014e1c48499157d00b624a802c807b0e2413889ef035e0fba01cc20b1cf2080a019c01300220f7a00dc6f92709006600c8f2d0032023c9d1801a805b089405b40198032014c0ca8053003200cc01c80530032113400c8d970066014c24380810ae6483ca41882d091e1ecc5c4802d1a9634f46858d5719521084138811120a651ac8d6402d97121ecc0168d7f1a1e45fc6c4402d971221241738085090200b466488b119a900b61738849005a36bc0d08111120a067c2d188d507d60912016c2e710920924458802d007a134407a88fe810b0b9c64c8d17010a044423e85a2810b345c1c48d22810300646cb8033090e35ec6e68da71a7211f41738249241e20b46f187b317123b64458405380a60064019805f8882121c92a87f30815014e00c91fd185a006402f80530032313c04081cd19122a2c04240818032313c029837b0102005c6448085983230fc3f18c5c8103300c61f8c8518ba01a624d80c880c7035c47f4053a4220062019ca8b003100b66c485331bb5006605c80c5003600cc6db8069015601a401980c50036014c0408dfd005a1e846db8dd119c235840318c9106964cf412483890d92128c4248481163206241d78909121e244491689d5081a23bc4d9922110ba0bac1748333100e200406a80e5060202140808213035a069c1f68019055a1db41274085816637a43b782af0f9a021c2e1816280c719b46db8dd11bea02d4263402d9bfa02f464887a10cda131c6fa86a919c237f436488490d6617ec0428101022e046c03181a5012a06ec122802d119e234c49488890aa6054c6f485eb09e21662042cd611b6e02f431682491cc6099c0318095038602cc9508de909fe1dbc8c5874f2311018e731843b0d6602140318a4f0efe027e41a884e810b12b420b84150512118403c408180d2055400d4069806636dc6b080c5003612046c982e7010202846fe884909421e8c0428dd107122784034408589422124a5481bf095e040404f4081806635846c982e71b6e1204670849f010237f442487a3010a37441c480a78222168a042c0331b2602046fe87a319c2212424f8d6105ce36dc062801b0902014c01e811111fe24140cf85a311e623543fe8387048a10ec0d28417082a117c26880790f160a0c0428308810300cc6c98ce1093e35841738db7018a12040408dd107121b1c06487a5022237e42d18685123a173c3308de8810314240198d9319c2127c6b080c51bf21b0c3d2811126d624144ae815317310176240946880a700cc02e80531ac215cc040405380ba014c7a780531f2200cc053405380ba02042b9805d010200cc00d8db700a602ae08e895302b628ac52180211bfa37e435a81a5037a06e46e8880901120e2424e87a110ba05844ed834b24d5014e019801b08fa01746c982e7014237f442487a109421ecc88e837d0162113c0298dd10712079c034c5a300d237e2029d4a9037e3a54029408180ba031402fc487095214fc35994c10995014e2508849095e040408a819f0b461ff41c38415010241cc8958053073a43ea02ec033015601746b0848700be10fc3f985a124aa2da41e3405f806601746b084870156352c9079483089a2da48fe8d5709561ecc6858d3d0842112202ec0ab0066017402f8ce1244a03ac65c405f80ba02ac02f92250171017e055805d0066017c05c8039a4aa119c01c40b99f22006a02fcb6901710176055803300ba33846648487089a2a2c8fe882d1b2e32643d98cb904921e9487d405d8156017c0ca80330036) (ReplayFast.packedGroup 6 0xa4a4194610236123c33a8dc91b62332c6e086a9035e089c2f0872080a7009c9778379089a01844368b69073615cc243948328c220b4247867500a6362c65d8da1035e0772029c86d0d6e014c11380971bbe375c2f08354812f00f441d8d3280a7084c66b8cfb195611fc210818905ce0924763805280c3149c013c02710e221b4635802700c221c404f809726f21e7c61a80ad1e5a140463140ad984612ec5fc4097986a02b4188809717f102b66298c2300d22fe204fc02700c2033c307881b01fe056c9f986b3013d018601386d91da221c41ff8c35019e3c1430780ff20fa4f540cf8c2318a61ff43cf8101034a319424c8220804f21c4013886d00c23654056808b03523cfc1528f2d063502b6014806110da0e6c01385d30cda024635286b71e660cd2030c02700c219b43528091012f1a9435b85d3037e1b7a048c6b70ba61b7c4c888ad06763e4403381ba80c31a9430780ff20fa4f543fe879f02020694116402790e21b7436c806110da025c02c8ccf103e4de421d80270d1219b479682b3012219d427987610ebe1d541fa85f103ca105a013c027044e32ba02cc22702ed009e013843b0d6e1b642588ccf103e4de409186890cda1e7c0d3847d00b2089c0ba85fb031202b43ef84c312da25d447e8977111a08fc1da8249192202c40d28675086618da058c415082e11841418078815b02b44274059804e1b6402e8058812f21b403086dd0c5a39b4a5481191b2a1ecc3d286751bd64a8427f920102ae472a030c2270dba1b6c36c80610116060c657809700ce3cb418881a700b205d40c487a5016217ec13f84e50272258a04bc0270f4a0174704866d1f2205d40d3809709fe02c633a83f4812f0e242fd82e709321adc123882911760fb419f88ff120a0e8c4ae814e80bb039c02e878f012d018636e862d10da01846ca860f01fe41f49ea80cf0ffa1e7c08081a5037234ec797809d12aa064a030c86d0dba02c479680cf06220a941d283110db21ecc3d286751e5a37ac03085f1051d02c643680290dba083c0c680ef06360e24240819b0d661e9405880b50cda37da05ac1010902062410c84ff016908662fd82e707121adc1238829117606941f683e704320cfc22f88ff10a6242c389424792f225f41d18889029d083e31693d50cda06e404e80ff27aa069483e81010f3e183c3fe8675041d00f6210803c845b174c1164241844e2a2c120424590763052120c47f17e22ff45fb8bef04662ffc026c38908420132119c1f717e209245f7403d893e00f20f2c1e5047908b635b8488844324ec15f936a841b183c07f907d27aa1ff43cf8101034a08320dfc98f132248b445690f5037d068e4c78991245a22b44f781a2842b21b468c421390da326a108c6a3085d083e1d6820d8d6e08344be8889063a16fc27f8de4841b1adc31d893b09fe379a102c6830b6d080e7c880b88403089c0fb41b1987a31fc0d88c2a83f708cc62241f7821a00a45fa418d862e365424c8dd28317062c65d4067888e019a0b1c389031904be0978162822b1a8408a41f188fe1ca20f4c57307f507862b082748227177c0894125824a000201ac1f3006904361cd810c81930e6c06441df825e0d22089c2230225077635e82271e3a18e20e7c67f0985057e977815f290611ac2268d97090e001435984d10e0a214c2c186d70f061a740be81f0838704145f041c197a2037c6ae41bf818a4b6c6c741bb9942336c3348cae83633ef473c805c835b10942c841438286357496d8d42828722dc0a18ded031236ca0d5c33302e9069e1198227197d051e35988351cc6051c427416f844e05ba0d1cd4f1b9d06860df92ba833f03fc556877f0fe9066e3528df301ce1e3c2ed805d25ca23e43428f3683273634073945c831f37cc073878f08790636210825c8317365438b8da481631ae46e98d630ba60e243d282e7016106160dc809c830708cc66641778466338a0bac23319b905be1198cde8217111c245816f021505ce07080df194905be1c78319031a07dc17a4165864637ca0b1c0e1092d003e0b1839b001e40e41ff84b50805058e1cd800f24ea3e440adc87118c627e4611415390de317a0a5c4950936314a0a2d311080902ae05583b881b702a406d811d09660ffc1b380ff1e0a183c71e806d08364ba42d08739056d050e24086a5040104962ed83b0821b00a40078ddd044e043208dc441024904360e39358801f032406280290236050c9ac8f91001d01fe4368c5e801f51842d087f30882120c92a80c308ce1294720922f05820c847ce800f137e0b5c08690c305623da485d807f217d050e0e3811a818f031c10a413f8eee0b8a08dc0c90d6e00a41ff81230d4a174c36f898f245a21c45fc89ef18a504360d78c570cd23082075c2271801032607580c90052043411380c500520324075813f023604b41bc940a823704340d4811a827f031406480eb027e21b433481c71af104fe06480eb027e3e4443685271c0d04fe075811b9f2231e2086c86d038e33fa07ec86d078903ae07585610cc608b2075c0c901d603f408d822b087e51f406184ab1f22043408b411b81fa03ac06480c5087e046c092c0c3021b0de4086411b805e3e4400b8109022f21b45f041098d7a3a2c46788ad295621b46b740fd9f2202a2075c0c90052005c7c8833c81ab059c971816a8193)))) (q (q (ReplayFast.packedGroup 6 0x1b7400f887117422f3c797878f01ce2554476405d8056017411a86dd004e007c49b8c711552067c02680f70cea083202ec8710056009c1cd805d091a007c45a893718e2183c25b8aad27aa20540d08eae80bb007c5d0801f175a24dc026805d179d00ae438802b003e055436c85f50ba6023c9be9116811f009c0158263003e0554a4c80f700721b642fa85d301f63f7c0ad81870cda05cc097883b038100e600f88711742136c5e7402b90e2009c1cd8039003e00f478284b701fe183c36a81f3155a067c3c3804d0056123489381490799013607f8aad0f0a3c1455484b70daa1acc12180ff155a1e14307881b27e6067c55486d503e61acc04e884f0f06023a01ec01f0db2179c094834703be17d47968381204100e6013801f175a1ae42e98039170e067c352835917a100e60d48f3f179e3cb45d04027803e005c013847303d1009e255801f0122009c00f86d9007212140bd812d23660dac79685d3025217d41a2803d089a031c813403d8d4a518435b803d009a32b46598cb51916103c2aa85fb0842232c7868686809b11fc04b8107009a414407084211929025e66881070f4a172a01ec6b700b200f46cd81911b0d00f60898dd9007a34b2026d21d052100e60138017003e1b642439461236648446cb844b06fe055435280fb0ba617d47ef81730072016431c8273047100e60268d690322354a013c03902f6121400f8017024e12ac1cd809123660daca308f2d0ba6025c1a28026812f1a9435b8b8b1e660e4201cc4ab003e00e4048d4830625022679f8bb280ff01cc0e94039803e005c093839b0db21a94029848728c2055433e85d30bea20b4001803900b22e8c1248b9a80b31adc799863880a7007c24391b306fe112c6cb404d820a02da01ccb7f04922df2013c6b9024e009c07a883b1755009e013803d10762e6a015c2530d4a1ae436f8991115a050a013cb8504222f2a010c4772301007e0138a8b004e014c0618053004e008401c80a9009a00ac00f837906e6032410a84870d6608044168853107e484402c406d90da320a026c04d004e121c010803901521acc429839b28c20674015806d0d4a210c26584a91d9220fc03f8eef20e222b44c887cb0dbd01fe0c48c1480db0134013921123fa121c010803901521acc429839b1e5a398c1338053107e01669bb8b950531014e0138487004200e404b80a8809b009c2438021007202a435988530056210c26584a907b500e633180218056007c0fa8021004e007c015848716d24bbc226835b023609a41bc882d042e00e412490ef0842115201cc86d1b950086013801f0056518436c86dd1516046c13480390042398c79680eb04ce057c1138003198e092465340218056007c0fa801f004e00ac54582690072484408d946125de0de41138cf1194e334c67b8021198d00e68fe9461090e24f425485730996025c01481b118f100ae013801f002e12ac01c804d090e00ac23881551f22001479684d101d6206c3c583f30f3e014c6a480c51e7e331a029cc3d2422305c61582e708fe092418488f111fa0f9462d4039804e12ac00b801f009a518401584710d4a31e463f8c1701d630040078c4d25b6230491680391856098c87a8c3c807311fc073878f00710136293802790e2009a01fc78b128e0c6a013c03f009a009c00f94990192198c622404d809a00fe01f83fe809b0e6c01386d929322aa41b2845f1cb200fc76886a50a563bbc460922d17f243d461a403f8cc6009e438801f046e009c7968d5f18ce05546c887a5009a12ec01f8cde809b05540b7803f830a4f52013c01f046e13540138d9104c6254c6af816f09b5009e013805d1abd009e0678cdf02de06a2010c47d0492013200fc02723fa00fc01386b710e221b43528021040636e41ff82a51cc2042c2ed868901de014c36f898f132248b445689ef02ca007c671405394560162010c03f07fe19b401f83ff007e21c443683a5073600842e98090804300fc0c4847f004e01645218021003e04740d281bd037203bc18d838900a602240b080b31a4e37ac210824909fe0ebc934882880a71a94152818f0e963ef201fc03f23fa009a01fc03f004e01b4029815504c64bac0fd815a80db21c401f80270db2014c0aa826302b6311406d8ed080a721c4352803f004e1adc4a9815504c6061c2e9806d00a6336c26d8ca080db098c0aa84b50db2069c73085a10fe638f422386892922219c03681b30e6e1ce41eb8675100607ac1fa85f10479018635283d4807f009c8fe803f004e1b640aa82630a76056a01fc027032a009c4a986a50d6e21c40aa818704c6174c01f822700a7068c36f403f8d4a336c650878f09b6039c21e895f119619b40d54027807e014c08680bd004e121c907802700a600fc436810d28c2067403f8c8300c20f0441d8c0480c351846418189188211fc49e84a90f661e94617802b1d060b9c4588c1a807f00fc9088026807f014c086803f188600fc02986a50402031424c81f7035e133a01fc02700a6018401f8c3328c24c045f9883b187500fe01384ab0056014c0869461033a121c0308d97039a0de4416809f015a3034610803f18b102b61138bf6813f009c029841d28c20e2404f80ad007a0912056c23303e22ffa04fc48728c2090404bc6b32981018601380530c5a11c2029c027290e0184436802700a6) (q (ReplayFast.packedGroup 6 0x113403540278032009a041c36f06f6009c1b7837b010602dc3398bf2817319cc00040b786de0dec243811f274202dc3398c40816f196c10386730f42031c6198ced187902d606f8d6681071abc04187fa8167007c437806681474e143a280a28163151c025942a801f003c5c44001801e0002056c00f179902ae0078bb68153003c5ea40a1801e2f7a04fc00f1ba902760078be48137003c67c4097801e2e3a047c00f1bd1022e0078d4a8113003c5e14085801e3222040c00f18e501ee0078ba680db003c60c406b801e2de2033c00f17d901860078dfe80bf003c5ed405d8d7e21744ed89dd110e2224102863480b313e42cc40538b9e08f2023c047009f12d41fc40478592524a01fc00f17aa2f3420f8bc28033003c00c403d844a3cfa01cc00f0ce6006201ac07d219900be3568a5a80574ed416d402982521ecc2fa800f176e2f7c4f58b8e804f003c0278bb6803f003c027400b808e002a00bc4b71e0a1234131860f102a1b54072400f90e2009c00780170056022c01484b3017239843f985a107fe1a243468447003e0acc01a82ef1d1239fc1c9812100d60d8c03d832501a5007e00b802b004e080c152801f046202e401f85a0803f00ac00b801f04b500ae4388017005600bc01c8f910b421e2c01e82631ab602741188096807b00ac00b8027003e00a449b803c807300bc0078017004e32fc6a18263005100be017801f05f63e4407d802b0bce1b6411880df038900be015800f002e009c0788cbe8057003c00b801f0db200bc5c386a51f224bac2d0810315522f3c5e8878b174203ec07b86b90bb617d40738e550141003e4388027007200ac00b80b90db2179c730869f00b2080c15280e1003e08ac00784470b421fcc24585f513f23f7c18d8e39064a0acc194809b07a500e60158017003e0c3a015c5d310e200ac00f80390456003c02980170db2019c07d85f51fbe037c04e4059872e0312015c871002e009c01c822b00a6081c01e8db304c6350c071802a8073014c1038017003e00bc49b800f00ce00e2029cf91040e005c0aa802f045621c401e402f802e009c00f8871177500ae00f86d904560bec1af4017802e00ac01780531e9e4d62029c0530462005c162802f00a615cc00b8f9102e6007c07d85e70db219d42fc8fde80a700bc0158017003e3d3c166402f8ba6005c7c8801f005e08ac007805304a200ac085886d00b2038411584db0396356202ccd6f03862332029c017005e08ac007802b004e0314162822b1cc21a7c7c88435021100be00b802f044e003c1288a3500bd00be00f80170056089c0078f91022e009c06282c501f900ae0e38017804e014c00b80590ae602f200bc0270056005c79685e7003e00bc02986d928c2098c23982fd018a04a435c85f5198a331c66181070aaa0a7c2fd8e6901b1005e00b805300b215cc01380bc80b3009c4368cca802f00ac0298027002e175402c8573183e01746264059993a0174663402b80a6009c00f8b830ae600aa029c05900a6179c01386a5072e40e4062405380b2009c029886d0bce285c6a6405380a601641158027242205542ea8a171a8206446a24053a8c2016401380c500a621b42f38dc90d420e5a02cc487004e007c4368bc5044e46cc02c80c506d605545cf84db17790166013801f044e01645cf8f2d03522ef202cc2271e7d00ae013801f16d5009e00f80270056016418d802f1e5a0c4411b86b710e221b415283a517ae177411882d525b5016643688710056009c00f8bd704621a94a5588ad1322007c013802b01022f5a015c48700c219f4015934d00b2009c03680890462023c042878b1e4a13443ef80a903da07d2047c02704f5018603080590056009c00f82310d4a01b496d88ad132202240178f2d011e049436f4089804e0ae2036d4610056009c036406188fa0164a30802b004e037ca5588c7118a23dc486808900c206240364089804e0d7202cc02b004e007c0ff402b805608c4a42805880c3092410583070f1611647e28f2480b300ac25c8027003e51842b98089013e018443692db115a264435280590bce32ac0178ea50dbd016696d88c1245a1a94464810f1a7e01640964061804e033403080ab081e23049168e8b10da33ea055c02710da380a04fc027013e179c02e886d031619a467a409fa956230491688c910da007c08786a5004e0e844e34089a8c2121c0138f2d0d66214c3ef8089013e07b43318216813f009c4368d748113121c35988530fbe13443c5946100560214a5588c5115a25c44c8806103da02240e781148113009c4368d990cbe3692030c02710da3682015c027003e15cc1668227004e007c2b98e9d089a00ac43e80b100c2007c243946101561acc42987df013d00ae00f80270ae60b34a3080ab0c7222b44c888c512e223040c486a51d3a02240568117016204b402c802b10920782058c027003e0bda056c027003e022479682f68113007c01385731d3a0224030c061022d02ae013801f064d022624386b310a61f7c013801f0ae60b34a308089013f07b43318126813b03846ad40978d4623b456c808081233f445728dd2811f1adc35d8c868043107c010405d8d6e02aa015c5fb0ac61b7a013c01f0db2009c015805d2932098c0aa80f7126e31c42fa80fb0c1e03fc9ea907d26fa1ff43cf81a50202023c2d68140811f) (ReplayFast.packedGroup 6 0xac001803f000101869da916a807f45bc2f680c105b601d49da80bb22d6012c06c9168805700ec8b780f101ce45a48b5804b00ee00ac05f403b807645ac0308f870a9e007c01f8003019e45a442f80a9009641ec333865302e23e140a6808ba1da07e47f2403f803e01847c3854f007645ac0818845018600042f68053007d017e8b3907b22ea0f5c1d5808b01be017a030c061000600ec8b5854901b645a4a2b8fe510be41ec0fc90ec80c300ec8b580eb00bb19bc00f403b8a6e1d6441f801f00761694960403b929e14dc42293b505b100e6961889d02d100ce33780f4804f00e41bd8033003e19bc9d083a90cb60dcc3d980a31ca21ba43b1878b0cca484404d803b004e01743d280f50d8e0444031808f03fa3b3c34285a71a12018401082710bda00148d8875b2415023e08887a5071212644b2896b122e235c48390f50586029c68440638d8e17ec0d7805302a220ca02ec4990f4a018c04780f500b9023e65387e3192d0176029805c80c712646558c9b05ce09241f284211db2018a013c08f191a332c66380271939023e0478d4d13c63522047c0f50f4a06d403488fd1a2a26bc01087cc80771ba43d2803b197a36b46a0811101ea014c07e81b4807700ec64f8cd3191e014c010824923163bec8cb403b81ea044401d8d031aaa008402987cd136e023a01dc1110d8e127c173847d036a247447f89050d0a155c2ac88f3047621ec4ae942501620c241c6838b011e00ec690824b0499026e01c837b003e394437493a106e61ecc1d48033013602943d28d531a3e36ac07a8111049240fc0ab8002814b033405289e31b89033670580691ae902963d180a51a0e058c6b840a583ce1f8c6984033814a0dcc00f80fb019a39443f7867301c200cc489800081f7007c337837b06e600e40ac815d0ce61abc2438e510ec6028c90894c1107e1ba44a280fb117e302205cc0b9003d040e339801e811b023403d8196804f0b9c138802681fb24144ae808e8137026c3398bfe804f1afc3d38809004d03ee9d98921172a0132007c00f0ce62dba02bc03900ad00863b7802081f3148c010408d811a008207ac5cf004103c628f802081db147401040eb8a360082073c5190041036e28b802081b3145401040cf8a26008205bc525004102ce3b5802081234c7c04840b188fa09aa056c09701b502ae32682bc81531cc405840a5819e0062051cf93003d028626e80eb181d027e6048c1d186206b461a409da74203da04bc65b003d023e2df86810b7502261be803907050206332801e80f71744010406f94ca008202bc057051901ae796800080cf4b0c05140618cb635aa00fc01f00bf0064007405389fe0082026c55100a600860268021011e19cc026802118c10136026808100be0ea41fa405f80d60134623804d00be4b6ca308c6e80bf2304916805f009a0ea45fd805f07524e84026806117f631d498f8b7080c301348fe90f5186d0136339805e80531f1488c402180be19cc01080d900ce018461b800117f63cb479f8c24804321bc026805f1f260764014806f0ce603b4249806700c212e40008c471e5a008420f83890702309449a8ef1074501be033805f0ce630da033c86f009a019c02f406b9f26017a033c155017101861fa80d900be12e4339870c80bf006400f805e809b31d43398060807f196c07b4029813e19cc62a4017a39a1f2c3e491d2801f003c014806b052600a400780a901e2040c00b4029801e00a47829211016500a600780290952121c93f84cb00de02dc1bf4029805202b403d800f015200fc24880670166197405081550099019e05680a900f600a4044800f137603c42488f4127aa41f409381a50202183c07f86bf0ffa1e7c4b98919120622241618a75015605540504029801e00a47a789bb001e01ec7a780a910de019c7a0812720fa1afc7c892eb1cc2168405080e70bea03fc04e869f0f1617242aa93410bf63be4a17402981fa3e4405040278942029442e400f80d6003c07a80270cf203ec0144027801e028404b81a901f202ac01381b681f302cc07ac00f014203d407c81a9012d03e603585270cf103d600780a100d6025c05580f501f219e207ac0f5089a21f407ec4db00f503d607a8187015903d607a88cf13de526407b40f5915a22dc131807a801f003c04b80fd0cf203d207ec00f0a4e01aa07dc33701f1003e04b806b01f6003c33c40a784e210849ae400f80ce128c4248f912906484479680f90112129c056807b001e11fc1c482e7014d03ee033806b012e3e4404480fb015621bc05492111e5a02b4379807a81f70cdc05980f9804e4bba07ac1551e5a02ac79f807a816702cc05440f1803202ca077c7c30f921f2c88e911b24364462073c0df01ce0282072c79501f100e601c8018805f17b401740598a724b0a01cc039000217b435680f300b200e406480e481d713749b88c4481cb039401c80010bda03cc1b680338cca19bc98780332855039601c80010bda1ab4079879901c21672071c45f1db50096a0284f5246e0092070c68d09f1036e9c291fb0ebe219202ec80900b9036600c8a6f00720002069ca6f0031033e25487fb0d9e49fc0ab8134819b19cc2f68000819329bc00040c58d5a17b436540bd8d9e1abc372865b108610e4a6092c108be087c12180d10b06157a013c027090e458405bc373003e))) (q (ReplayFast.packedGroup 6 0x6a016c01f24a20002014c5810485006e10e80410055002e00f84b70daa1f4c10e907d012e000435681d90cde218407f841b03ae090c4458a6f07f2074459688dd13262ebc0c0817f0ab6002c0618a91181e08bc5b24013802631ac0118b7b045e006c080802316f60214000866f1e5a00a461789c70d5219946414029804601ec5bd401b80462dec0098c6b045e006c602808514d631040118b7b07860f42011c01b180a0324042401b803601ac617401b8002021401685ed0052008c620801318d6028c001865b18a20dc4643803718be199421c8099033a006c03380f500a642a2016c20700420212014c013044a31aa011c013007a31aa009c029180a004c0168c2e80270214000903918821ecc0148c050d8e004c013837516f604a460d822326ae17a40464013800240e43d98485010a081c01885ed01e605ac06a816700e2008c017801300ad00be00090390f6600c404285ed01e6059c10380d501a200bc0b580710186151416540319882044410383c30252412a016c08500021ab40168b7b0bda1f9401391fd01861b2c4f88c41078610746438069093e044416182e71e02317c47f91d108a610c43e48c5101ae306a016c0850902088c06f8ef51466115c4548e570ec500a61d48084801720f4005402180023cb40028e63004219bc0238097013a02b41c080c70252014c823402180420cdc0008f2d000a398c00180a30052040498881c904da00b4798865b01ee1afc02184750de2066401d85210bae052c04885b3245a021c4998045083a00c41a7850f027e014c88a4031883a0a5c16f82d90eee195c68e805320da450c88390f321821d340184045829613046358c4505a6314a021c005000200a40e4865b01ee028c0018021005a1afc7318f2d04da04049fb80790ee60a04378803b0a42175c0a585b3010e210c16f402d887209f4256802d0cb60512016c411082e11844118078805300840008f2d000a000c014807908c2117c32d802d087209f40a38412805b03dc37881d5007614840a581051dea40540d780df184100a60148021000a000c3b9802d0de200ec2908105081100ee0498b6e805b000c0008e631e5a028c3ae865b005a0a043b987030e0a1c4421c806502fe02bc03f8a06805b000c3b9875f0cb619bc00280a3005a1bc40ea80f700a64304892902525f204149b1402d800a196c07b866f00023cb400180a310860b4496086f1005616545008d0d16de2dac5b1803716d900a601080011e5a000c05180290ee60a0401693f710861cf2016c45f284d00a60008003004200b493180051cc60114072803f0de2446c41f8028805b0d84140807908be4a2a010c0011e5a00141c085030f66031c094866a800b000400180a30ec60014a30848707524e842258a8b0cfa1dcc9a587b30972020c09480c7033a1e94809905b20a61f2c153831f20b240fc09d82c7026e40aa00dc1891905000e00080a30036007c7968003183e00841d493a1004e2fd46288b6b0946037c1118ef48043028c000801f0006398c00d8089188a011c02f40038002007c731801b000600846078089008e0182010c001003e3cb40018c070036009c1d493a116ca0e645f780b51835000e00080030036009c24386b31e5a05e2001c001003e398c796801b070a02245378047000619944378c83005a3012001c001003e006c79683851cc6022402385ed01461acc18a8c230492000c332852b033a1f243e187cb2106421490d90808037007c00080a31e5a398c133801b0042016c021845103b200ec02fc86f18a100ee0008f2d00760fc202dca550035008600d8a550146303c036845080370004051801b00b6030c537865b181e01b460b8bef09ba30340ea81af21a5006e06180011cc6028c79682670086017c00d81d90cde011c26e8021013e3b7c13884e10492310a02fc0011cc6028c7968267003621bc617824918a1016e0008e631e5a028c5b28c0700b6303c03a8bef045e017c782806080eb016c60780a300023cb46038b651cc608a402f806d83b201864378c1a80bf302c26e8c0d1de204c44378c09008e306a02dc0011e5a301c0518c0b090e18a41d493a1099230345f78c1b0732129c3798c088087303c611803b188900fe3c892c08077092400d402b80563dd47bd80d91eed00ae015913501b644fa015c0ed01f244c200dc05d007645bc015804322d2006c00180e7016e45ac4178f86803700ac339804322d200fc2c6858f065e3f94015803b22de006c8b580ed1f0e07bc0f593af00bd006e01f804322d2162c2c08ec10c7e016c00d888480b7010c8b4803f0b1e022c83d40438056198c01d916f01f23e1c06c805922d500fe01d916f007e3e1c021916901b245ac015866300b1010e015803f1f0e19b437f403f805600ec8b780ed01f245ac8b4803f0cc605b201fc66d005700ac01d803f05ba097c8b78f87016e000c07c91690002163c7f2806d0bda43b409e8b64807f00ec8b7802b1f0e03b4030402b812e00ac01d916f00b245ac06c91690a821f148b8402b8056459c01d916f000603c4073916922d64ebc025805b083201dc8ba80bf22ba45dc3e7829700b200ec8b787490c5a1924865804307da50d2015c02b083a00ec8b7807522d203648b593b5007d01d6015841d0076012c01f8075003202ea01fc3bb05b601b2015c41d0076) (q (ReplayFast.packedGroup 6 0x6a001c103001621640098097000a03dc004883d000e20240018439008d0036004884300ca0204081809700ba016c019800d001200049508011270a1be4a15801d00fa21142c1869d001e0062006c009001a01f408180050de201b4001400f820607cc00286f0801b002441e800700fa017404b8103001a003c04380c1089603dc38390bc801f0024421884500ba0204007802a801b01f4040805d00122114006802b1086003e06e8064801b002402e80970206030421c804080130204081805d00fa00540068009001e00ac01d8016801f003c05c809700ba005404c807d01ee016c011810301021d147dc803723f6105c0038051001621bc01040199d623aa406c80f91d5601647114017814600540068009013201740818081003201fa00ac00f003e040c00588590f66003404c809700fa03dc02d85c300ba020404a8c65003607cc9738063034a00540808553002d007e04c809700fa03dc02e80530206025c02e80990172003c014800d00fa002400f8027004900a602d807d00463ee401b86f0804f481407c91f4804b00949028fb323c6030425f802721ca100492f90ad00920a9c8c54027852e481404280b3057602248d740258e8a01647dc93851f2e3eec7d58f6b0e820a8425f8088803f040c01c401b80fa1bc200cc02f0a55005e0298284801b005c02e80990206003400540178eaa20e441f80b9001e017400c803f009e0392007c017107e002404c805d012e040c0408efb00fa03dc04a8c6516de014c03d91f32406184400790a8802f017404b8009002e01343a2809305be02e404082e103b64a849c280110df2028c13640178206025c02e800900b2006c0058099004a319c360808118ca17ec00f801700e6014c31b897d1112004c07a87a11e462dbc802813300dd009602e8009005212fc00d401f803e01dc038805d0012040c00581a50132025c00d805f002603dc4378b6f17f201ec029820920a9007e081805d003e004c791401f8172002403a89e6802f03d401e40158066016c04b80810121003e0818081010500363d0804480130174081808100120374000808b001200cc02d8025012e02042c0869d001a005430292af0faa211a006c08100ba0032004c05d0102517c04b800f00ae009c016801f00124f5401a860f01fe010416f880d05c500260818097001e007c02b80270012106c10d821d0966078a004c0810206025c02e8025001e002400f8057005a009c018945f013250ac91b940509ea1be41eb804b24c201543e987e701c60e0400b40558176023c05082df05c64a3c1a780688097008c37e80570b124f9c121917b0c0a12cc709821a8013015ca2f805528aa41fca1594050dfa00240be93e68013008c27680091c82067200fc00f00ae00b4013805d0102007a016c05d01020234095401f803e012c257806128be024c13081e2803f501427a806700d6007a013c00f004e017404080d300590146005880916d9003e081809900fa1bc403c805100960724686800f012b040c017407980ba0204a158e6309e9009604b81f3020600940ea803101324a340f9807d01ee1bc474280951d55009623281f300ba020404b810300f202bc012407988ca11ac2378415106a01e2018c097010200c204cc1030009023e047809923be02dc8f0409981da03ac8f440938206000a048c69d0f0602ac4234035806a025c0488075012502460488081004613d4081841a8127024c04880810206106c40740938122020402893db28561bf48bd809701324f9c02b8092813307cc049c10303a9024603e92bf1f720132047cfa71f4a039c7d440298052023c06780f123c1023e8ed80e723ad02360118042811720fc00c401da5424e1400e89de8113142c9e84087804e4f5a027c04f0f5902168e487bf2395020e051819c80ff41c483680d920d501a68c18060809f01a4027857080fb040c009403783e6017c10e807d113a12cc304863e803f00dc00f403f807e007a03cd3f7003d01d6070801e80db02f400f404f809e007a035c0cb003d01a6432801e80cf03a400f4065a582007a004c009003d018e535801e80c3491c00f405fa5c2007a02dc6e1003d015e367801e80871b9400f40338dc6007a011c6ad003d004e0098033008647f400f8027000217b402e80230066010c00f886f0cb60c0c63380f500a6471a023c15318a5011600f886f0cb619940518c670a563bec0ce8053215900ce00f866f003e0004062803280731e840054033803e00042f680270072007c01980010bda009c8e3804700a60112023c0c9003d01160028c67044a3002019c033003d010e00f83c30f6600042f6802701de452a01ed0e121c60364873403b9e7250ea01bc6ad09d900d60ec801e80334b042fb92c1003100c600f80310df219bc22e942a806319bc9c24027803e19cc017801f017217b401386650cde002c00180a306e214ac0ce8c350f4604d44f880f5216100be437800a805b4f6c37f816a8037006c0169135019e44fa016c0f101ce44c2014d1e923b203648ef401ba27a44cc06c9148800b001400f401390b2002e009800b0036007a010cc5317f23194082806280371b3400087e50041002e00984b7012e007c33780ff07f2002c01a864f06cd002e25b801f012e00040ec86ad0daa00b4014801f000229bc337800b03b21b5425b8097165a) (ReplayFast.packedGroup 0 0xc00681030002008c0218057000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41107 : (runProg 6 (evenMask 217) (s41107,get4 s41107 0) p41107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h56 h64 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3012,Z6988,(R u1 Z3 1)⟩,⟨(R u14 (R Z694 u13 13) 14),Z4016,Z7772,(R u14 (R Z694 u13 13) 14)⟩,⟨Z1394,(R Z4931 u12 12),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3326,Z7209,(R u65 Z129 65)⟩,⟨Z969,Z4251,Z969,Z969⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5037 u12 12),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2303 45),Z6214,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z300,Z3539,(R (R Z7411 u24 24) u80 80),Z300⟩,⟨Z1105,Z4494,Z1105,Z1105⟩,⟨(R u39 Z1782 39),Z5306,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),(R Z6479 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7522,(R u65 Z447 65)⟩,⟨(R Z1251 u120 120),Z4770,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1951,Z5520,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6790 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3033 124),(R (R Z7070 u24 24) u80 80),(R u65 Z27 65)⟩,⟨Z776,(R Z4070 u12 12),Z776,Z776⟩,⟨Z1415,(R Z4954 u12 12),Z1415,Z1415⟩,⟨(R u108 Z2173 108),Z5966,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨Z175,Z3375,Z7244,Z175⟩,⟨Z998,Z4290,Z998,Z998⟩,⟨(R u29 Z1568 29),Z5211,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),(R (R Z6302 u24 24) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z343,Z3586,(R (R Z7432 u24 24) u80 80),Z343⟩,⟨Z1134,Z4550,Z1134,Z1134⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z6554,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3774,(R Z7574 u24 24),(R Z510 u78 78)⟩,⟨Z1315,Z4802,Z1315,Z1315⟩,⟨Z1976,Z5571,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6823 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3093 124),Z7092,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4099 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1452 124),(R Z4978 u12 12),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2219 108),Z6038,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z192,Z3451,(R Z7298 u80 80),Z192⟩,⟨Z1024,Z4366,Z1024,Z1024⟩,⟨(R Z1627 u24 24),Z5237,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2394 45),(R Z6354 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z368,Z3635,(R Z7456 u80 80),Z368⟩,⟨(R Z1171 u24 24),Z4619,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1857,Z5431,Z1857,Z1857⟩,⟨Z2575,Z6678,Z2575,Z2575⟩⟩,⟨⟨Z545,Z3848,(R Z7643 u24 24),Z545⟩,⟨Z1344,Z4832,Z1344,Z1344⟩,⟨(R u39 Z2003 39),Z5616,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 Z2846 56),Z6887,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3255,(R Z7176 u24 24),(R u1 Z91 1)⟩,⟨Z927,Z4206,Z927,Z927⟩,⟨(R u93 Z1485 93),(R Z5002 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2277 108),(R Z6122 u24 24),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u14 Z262 14),Z3495,Z7354,(R u14 Z262 14)⟩,⟨Z1040,Z4432,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2466 108),Z6414,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z400 u80 80),Z3680,Z7492,(R Z400 u80 80)⟩,⟨Z1197,Z4708,Z1197,Z1197⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6755,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u108 Z595 108),Z3886,Z7699,(R u108 Z595 108)⟩,⟨Z1365,Z4875,Z1365,Z1365⟩,⟨(R u56 Z2047 56),Z5697,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6942 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3018,Z7013,(R u1 Z11 1)⟩,⟨Z729,Z4030,Z7803,Z729⟩,⟨Z1402,(R Z4938 u12 12),Z1402,Z1402⟩,⟨Z2145,Z5810,Z2145,Z2145⟩⟩,⟨⟨Z147,Z3335,(R Z7215 u24 24),Z147⟩,⟨Z980,Z4260,Z980,Z980⟩,⟨(R u93 Z1531 93),(R Z5050 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6238,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z314,Z3563,(R Z7415 u80 80),Z314⟩,⟨(R Z1117 u24 24),Z4511,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1813 u103 103),Z5321,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3739,Z7533,(R u14 Z478 14)⟩,⟨(R u29 Z1255 29),Z4774,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨(R Z2731 u125 125),Z6795,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3038,(R Z7076 u80 80),(R u65 Z31 65)⟩,⟨Z785,(R Z4075 u12 12),Z785,Z785⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z4959 u12 12),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2182,(R Z5982 u24 24),Z2182,Z2182⟩⟩,⟨⟨Z180,Z3393,Z7257,Z180⟩,⟨Z1005,Z4296,Z1005,Z1005⟩,⟨(R u93 Z1582 93),Z5217,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6310 u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3593,(R Z7438 u80 80),(R Z350 u103 103)⟩,⟨Z1140,Z4564,Z1140,Z1140⟩,⟨Z1845,Z5376,Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z525,Z3799,Z7582,Z525⟩,⟨Z1322,Z4812,Z1322,Z1322⟩,⟨(R u39 Z1983 39),Z5587,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2828,Z6833,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3121 29) 45),(R Z7112 u24 24),(R u65 Z64 65)⟩,⟨Z894,(R Z4104 u12 12),Z894,Z894⟩,⟨Z1456,(R Z4982 u12 12),Z1456,Z1456⟩,⟨(R u108 Z2224 108),(R Z6054 u24 24),(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R Z218 u13 13),Z3456,(R Z7305 u80 80),(R Z218 u13 13)⟩,⟨Z1028,Z4379,Z1028,Z1028⟩,⟨(R Z1654 u128 128),Z5242,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2398 45),Z6362,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z378 u24 24),Z3642,(R Z7462 u80 80),(R Z378 u24 24)⟩,⟨Z1177,Z4654,Z1177,Z1177⟩,⟨(R u108 Z1861 108),Z5437,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2579 49),(R Z6716 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,Z3856,(R Z7654 u24 24),Z551⟩,⟨Z1349,Z4839,Z1349,Z1349⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5637,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6905 u24 24),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3261 u125 125) u128 128),(R Z7191 u80 80),(R u1 Z101 1)⟩,⟨Z932,Z4211,Z932,Z932⟩,⟨(R u93 Z1490 93),(R Z5007 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6139,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z270,Z3503,Z7390,Z270⟩,⟨(R u29 Z1050 29),Z4447,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1734,Z5271,Z1734,Z1734⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3686,(R Z7502 u24 24),(R Z404 u80 80)⟩,⟨Z1228,(R Z4737 u12 12),Z1228,Z1228⟩,⟨Z1931,Z5474,Z1931,Z1931⟩,⟨Z2628,(R Z6764 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z605,Z3982,Z7706,Z605⟩,⟨Z1375,Z4889,Z1375,Z1375⟩,⟨Z2067,Z5712,Z2067,Z2067⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6951,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3023 u60 60),(R Z7041 u24 24),(R u65 Z19 65)⟩,⟨(R Z748 u13 13),Z4048,Z7835,(R Z748 u13 13)⟩,⟨Z1407,(R Z4942 u12 12),Z1407,Z1407⟩,⟨Z2156,Z5879,Z2156,Z2156⟩⟩,⟨⟨(R Z163 u12 12),Z3352,(R Z7227 u24 24),(R Z163 u12 12)⟩,⟨Z985,Z4265,Z985,Z985⟩,⟨(R u29 Z1554 29),Z5197,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6258,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3569,(R (R Z7423 u24 24) u80 80),(R u39 Z320 39)⟩,⟨Z1122,Z4528,Z1122,Z1122⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6514,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z495,Z3759,Z7542,Z495⟩,⟨(R u93 Z1286 93),Z4783,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z5536,Z1966,Z1966⟩,⟨(R u126 Z2768 126),Z6807,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3051,(R Z7083 u24 24),(R u1 Z36 1)⟩,⟨(R u14 Z792 14),(R Z4080 u12 12),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1444,(R Z4966 u12 12),Z1444,Z1444⟩,⟨Z2207,Z5998,Z2207,Z2207⟩⟩,⟨⟨Z184,Z3405,Z7268,Z184⟩,⟨Z1016,Z4328,Z1016,Z1016⟩,⟨(R u93 Z1592 93),Z5225,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6326 u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z354,Z3613,(R Z7444 u80 80),Z354⟩,⟨Z1145,Z4572,Z1145,Z1145⟩,⟨(R u108 Z1849 108),Z5397,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2551 113),Z6610,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3827,Z7608,(R Z533 u12 12)⟩,⟨Z1329,Z4817,Z1329,Z1329⟩,⟨(R u39 Z1990 39),Z5597,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6848,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7120,(R u65 Z68 65)⟩,⟨Z907,Z4190,Z907,Z907⟩,⟨Z1460,(R Z4990 u12 12),Z1460,Z1460⟩,⟨Z2241,Z6066,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z233 65),Z3463,(R Z7320 u24 24),(R u65 Z233 65)⟩,⟨Z1032,Z4402,Z1032,Z1032⟩,⟨(R (R Z1658 u80 80) u128 128),Z5249,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2420 109),Z6371,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z383,Z3651,(R Z7475 u80 80),Z383⟩,⟨Z1181,Z4671,Z1181,Z1181⟩,⟨Z1867,Z5445,Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R Z6736 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z3868,(R Z7663 u24 24),Z559⟩,⟨Z1354,Z4852,Z1354,Z1354⟩,⟨(R u39 Z2037 39),Z5658,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2916,Z6909,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z3284 56) 64),(R Z7196 u80 80),(R u65 Z115 65)⟩,⟨Z941,Z4218,Z941,Z941⟩,⟨(R u93 Z1496 93),(R Z5015 u12 12),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2286 108),(R Z6174 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z286,Z3527,(R Z7401 u80 80),Z286⟩,⟨(R u93 Z1076 93),Z4452,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z5279,Z1751,Z1751⟩,⟨(R u49 Z2497 49),(R Z6451 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3710,(R Z7507 u24 24),(R u1 Z414 1)⟩,⟨Z1233,(R Z4741 u12 12),Z1233,Z1233⟩,⟨Z1939,Z5488,Z1939,Z1939⟩,⟨(R Z2652 u60 60),(R (R Z6781 u24 24) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z3996,Z7725,(R Z612 u80 80)⟩,⟨Z1382,(R Z4922 u12 12),Z1382,Z1382⟩,⟨(R (R Z2077 u103 103) u120 120),Z5720,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6971 u24 24),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3029 124),(R Z7056 u24 24),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R Z4058 u12 12),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1411,(R Z4947 u12 12),Z1411,Z1411⟩,⟨Z2161,Z5947,Z2161,Z2161⟩⟩,⟨⟨(R Z167 u12 12),Z3359,(R Z7236 u24 24),(R Z167 u12 12)⟩,⟨Z991,Z4276,Z991,Z991⟩,⟨(R u29 Z1564 29),Z5203,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6282,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z331,Z3577,(R (R Z7428 u24 24) u80 80),Z331⟩,⟨Z1128,Z4533,Z1128,Z1128⟩,⟨Z1824,Z5351,Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3765,Z7559,(R Z506 u78 78)⟩,⟨Z1304,Z4790,Z1304,Z1304⟩,⟨Z1972,Z5550,Z1972,Z1972⟩,⟨Z2779,(R Z6818 u24 24),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R u108 Z3086 108) 124),Z7087,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4094 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1448 124),(R Z4970 u12 12),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2212 u44 44),Z6018,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z188,Z3424,(R Z7293 u80 80),Z188⟩,⟨Z1020,Z4347,Z1020,Z1020⟩,⟨Z1606,Z5230,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6338 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z360,Z3617,(R Z7450 u80 80),Z360⟩,⟨Z1160,Z4602,Z1160,Z1160⟩,⟨(R u108 Z1853 108),Z5411,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2555 113),Z6654,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z539,Z3841,(R Z7637 u24 24),Z539⟩,⟨Z1335,Z4825,Z1335,Z1335⟩,⟨(R u39 Z1999 39),Z5607,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2841 56),Z6860,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z87,Z3211,Z7148,Z87⟩,⟨Z922,Z4198,Z922,Z922⟩,⟨(R u29 Z1477 29),(R Z4995 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2273 108),Z6082,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z251,Z3488,(R Z7341 u24 24),Z251⟩,⟨Z1036,Z4420,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5258,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6387,Z2435,Z2435⟩⟩,⟨⟨Z391,Z3674,(R Z7484 u80 80),Z391⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5453,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2604 113),Z6751,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z3882,Z7689,Z563⟩,⟨Z1358,Z4859,Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z5673,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R (R Z6934 u24 24) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3320,Z7202,(R u65 Z125 65)⟩,⟨Z960,Z4234,Z960,Z960⟩,⟨(R u29 Z1502 29),(R Z5023 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z6190,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z296,Z3533,(R Z7406 u80 80),Z296⟩,⟨Z1091,Z4471,Z1091,Z1091⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R Z6463 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,Z7513,(R u65 Z434 65)⟩,⟨Z1241,(R Z4746 u12 12),Z1241,Z1241⟩,⟨Z1946,Z5498,Z1946,Z1946⟩,⟨(R Z2677 u120 120),(R Z6785 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u14 Z682 14),Z4008,Z7744,(R u14 Z682 14)⟩,⟨Z1388,(R Z4926 u12 12),Z1388,Z1388⟩,⟨(R Z2082 u120 120),Z5738,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2990 126),(R Z6978 u24 24),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3015,Z6990,(R u1 Z5 1)⟩,⟨(R u14 (R Z695 u13 13) 14),Z4022,Z7773,(R u14 (R Z695 u13 13) 14)⟩,⟨Z1395,(R Z4932 u12 12),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3327,Z7210,(R u65 Z130 65)⟩,⟨Z971,Z4252,Z971,Z971⟩,⟨(R u93 Z1527 93),(R Z5041 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z6219,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z308,Z3540,(R Z7412 u80 80),Z308⟩,⟨Z1112,Z4495,Z1112,Z1112⟩,⟨(R u39 Z1783 39),Z5315,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),(R Z6482 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3735,Z7523,Z455⟩,⟨(R Z1252 u120 120),Z4771,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1953,Z5521,Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z6791 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3034 124),(R Z7071 u80 80),(R u65 Z28 65)⟩,⟨(R u14 Z779 14),(R Z4071 u12 12),(R u14 Z779 14),(R u14 Z779 14)⟩,⟨Z1418,(R Z4955 u12 12),Z1418,Z1418⟩,⟨(R u108 Z2176 108),(R Z5970 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z176,Z3376,Z7245,Z176⟩,⟨Z999,Z4293,Z999,Z999⟩,⟨(R u29 Z1569 29),Z5212,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),(R (R Z6303 u24 24) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z347,Z3587,(R Z7434 u80 80),Z347⟩,⟨Z1135,Z4551,Z1135,Z1135⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6562,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3793,(R Z7576 u24 24),(R Z511 u78 78)⟩,⟨Z1316,Z4806,Z1316,Z1316⟩,⟨(R u39 Z1978 39),Z5572,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2796 56),Z6829,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u108 Z3094 108) 124),(R Z7095 u24 24),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4100 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1453,(R Z4979 u12 12),Z1453,Z1453⟩,⟨(R u108 Z2220 108),(R Z6042 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z193,Z3452,(R Z7301 u80 80),Z193⟩,⟨Z1025,Z4374,Z1025,Z1025⟩,⟨Z1637,Z5238,Z1637,Z1637⟩,⟨(R u45 Z2395 45),(R Z6355 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z371,Z3637,(R Z7457 u80 80),Z371⟩,⟨(R Z1172 u24 24),Z4620,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1858 108),Z5432,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2576 49),Z6682,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z546,Z3850,(R Z7644 u24 24),Z546⟩,⟨Z1345,Z4833,Z1345,Z1345⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6897,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3258 u125 125) u128 128),(R Z7188 u80 80),(R u1 Z92 1)⟩,⟨Z928,Z4207,Z928,Z928⟩,⟨(R u93 Z1486 93),(R Z5003 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6126,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z263,Z3496,Z7362,Z263⟩,⟨Z1041,Z4442,Z1041,Z1041⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u108 Z2472 108),Z6418,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z401 u80 80),Z3682,Z7493,(R Z401 u80 80)⟩,⟨Z1198,(R Z4734 u12 12),Z1198,Z1198⟩,⟨Z1925,Z5463,Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z6756,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z599,(R Z3974 u12 12),Z7701,Z599⟩,⟨Z1368,Z4883,Z1368,Z1368⟩,⟨Z2048,Z5701,Z2048,Z2048⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6944 u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3020 u60 60),Z7014,(R u1 Z12 1)⟩,⟨(R Z745 u13 13),Z4031,Z7804,(R Z745 u13 13)⟩,⟨Z1403,(R Z4939 u12 12),Z1403,Z1403⟩,⟨Z2146,Z5842,Z2146,Z2146⟩⟩,⟨⟨Z148,Z3337,Z7221,Z148⟩,⟨Z982,Z4261,Z982,Z982⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5194,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2314 109),Z6242,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u39 Z315 39),Z3564,(R Z7417 u80 80),(R u39 Z315 39)⟩,⟨(R Z1118 u24 24),Z4516,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1814 u103 103),Z5322,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z6502,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3741,Z7535,(R Z483 u12 12)⟩,⟨(R u29 Z1260 29),Z4777,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1961,Z5531,Z1961,Z1961⟩,⟨Z2734,Z6798,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3042,(R Z7078 u80 80),(R u65 Z32 65)⟩,⟨Z786,(R Z4076 u12 12),Z786,Z786⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z4960 u12 12),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2187,Z5986,Z2187,Z2187⟩⟩,⟨⟨Z181,Z3395,Z7259,Z181⟩,⟨Z1009,Z4310,Z1009,Z1009⟩,⟨(R u93 Z1583 93),Z5221,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6314 u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3594,(R Z7440 u80 80),(R Z351 u103 103)⟩,⟨Z1142,Z4567,Z1142,Z1142⟩,⟨(R u108 Z1846 108),Z5377,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z528,Z3800,Z7583,Z528⟩,⟨Z1323,Z4814,Z1323,Z1323⟩,⟨(R u39 Z1984 39),Z5591,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2831,Z6835,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u29 Z3124 29) 45),(R Z7114 u24 24),(R u65 Z65 65)⟩,⟨Z901,(R Z4118 u12 12),Z901,Z901⟩,⟨(R u124 Z1457 124),(R Z4984 u12 12),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2225 108),(R Z6055 u24 24),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R Z7308 u24 24),(R u65 Z221 65)⟩,⟨Z1029,Z4384,Z1029,Z1029⟩,⟨(R (R Z1655 u80 80) u128 128),Z5246,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z379 u24 24),Z3644,(R Z7464 u80 80),(R Z379 u24 24)⟩,⟨Z1178,Z4655,Z1178,Z1178⟩,⟨(R u108 Z1862 108),Z5438,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2587 49),(R Z6719 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3857,(R Z7656 u24 24),Z555⟩,⟨Z1350,Z4840,Z1350,Z1350⟩,⟨(R u39 Z2034 39),Z5642,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6906,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3263 u125 125),(R Z7192 u80 80),(R u1 Z102 1)⟩,⟨Z933,Z4212,Z933,Z933⟩,⟨(R u93 Z1491 93),(R Z5011 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2283 108),Z6146,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z276,Z3505,(R Z7398 u80 80),Z276⟩,⟨(R u29 Z1051 29),Z4448,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1735,Z5272,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z6438,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3688,(R Z7503 u24 24),(R Z405 u80 80)⟩,⟨Z1229,(R Z4738 u12 12),Z1229,Z1229⟩,⟨Z1934,Z5475,Z1934,Z1934⟩,⟨(R u56 Z2634 56),Z6775,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3984,Z7708,(R u108 Z606 108)⟩,⟨Z1376,Z4893,Z1376,Z1376⟩,⟨Z2069,Z5716,Z2069,Z2069⟩,⟨(R u124 Z2976 124),Z6953,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3024 u60 60),Z7049,(R u65 Z20 65)⟩,⟨(R Z750 u13 13),(R Z4054 u12 12),Z7844,(R Z750 u13 13)⟩,⟨Z1408,(R Z4943 u12 12),Z1408,Z1408⟩,⟨(R Z2157 u44 44),(R Z5907 u24 24),(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z164,Z3353,(R Z7229 u24 24),Z164⟩,⟨Z986,Z4270,Z986,Z986⟩,⟨(R u29 Z1555 29),Z5198,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z321,Z3570,(R (R Z7424 u24 24) u80 80),Z321⟩,⟨Z1124,Z4530,Z1124,Z1124⟩,⟨Z1819,Z5345,Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z6518,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z499,Z3761,Z7543,Z499⟩,⟨(R u93 Z1287 93),Z4784,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u126 Z2769 126),Z6810,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3080 124),Z7084,(R u1 Z37 1)⟩,⟨(R u14 Z793 14),(R Z4082 u12 12),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1445,(R Z4967 u12 12),Z1445,Z1445⟩,⟨Z2209,Z6006,Z2209,Z2209⟩⟩,⟨⟨Z185,Z3413,Z7283,Z185⟩,⟨Z1017,Z4332,Z1017,Z1017⟩,⟨(R u93 Z1593 93),Z5226,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6330 u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z355,Z3614,(R Z7445 u80 80),Z355⟩,⟨Z1146,Z4587,Z1146,Z1146⟩,⟨Z1850,Z5402,Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6614,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3829,Z7625,(R Z534 u12 12)⟩,⟨Z1330,Z4819,Z1330,Z1330⟩,⟨(R u39 Z1995 39),Z5599,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6852,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7124,(R u65 Z69 65)⟩,⟨Z908,Z4191,Z908,Z908⟩,⟨(R u29 Z1470 29),(R Z4991 u12 12),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2269 108),Z6070,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z244,Z3464,(R Z7332 u24 24),Z244⟩,⟨Z1033,Z4403,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5252,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z385,Z3656,(R Z7476 u80 80),Z385⟩,⟨Z1182,Z4674,Z1182,Z1182⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6744,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,Z3875,(R Z7673 u24 24),Z560⟩,⟨Z1355,Z4853,Z1355,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5662,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2921 113),Z6913,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,(R Z7198 u80 80),(R u65 Z116 65)⟩,⟨Z954,Z4226,Z954,Z954⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5016 u12 12),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6175 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z289,Z3528,(R Z7402 u80 80),Z289⟩,⟨(R u93 Z1077 93),Z4466,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1759,Z5280,Z1759,Z1759⟩,⟨(R u49 Z2498 49),(R Z6454 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3713,(R Z7508 u24 24),(R u1 Z415 1)⟩,⟨Z1235,(R Z4742 u12 12),Z1235,Z1235⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u124 Z2663 124),(R Z6782 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3998,Z7733,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1383,(R Z4923 u12 12),Z1383,Z1383⟩,⟨(R (R Z2079 u103 103) u120 120),Z5724,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6974 u24 24),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3030 124),Z7062,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z4060 u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(R Z4951 u12 12),Z1412,Z1412⟩,⟨(R Z2162 u44 44),Z5954,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨Z172,Z3363,Z7238,Z172⟩,⟨Z992,Z4278,Z992,Z992⟩,⟨(R u29 Z1565 29),Z5207,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6286,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z332,Z3581,(R (R Z7429 u24 24) u80 80),Z332⟩,⟨Z1131,Z4534,Z1131,Z1131⟩,⟨Z1825,Z5353,Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3767,(R Z7567 u24 24),(R Z507 u78 78)⟩,⟨Z1307,Z4792,Z1307,Z1307⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨(R u126 Z2780 126),(R Z6819 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3087 124),Z7089,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4095 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1449 124),(R Z4972 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2214 u44 44),Z6022,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z189,Z3427,(R Z7294 u80 80),Z189⟩,⟨Z1021,Z4350,Z1021,Z1021⟩,⟨(R u64 Z1613 64),Z5234,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2385 45),(R Z6342 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z362,Z3620,(R Z7451 u80 80),Z362⟩,⟨Z1165,Z4603,Z1165,Z1165⟩,⟨Z1854,Z5420,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6658,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z3842,(R Z7638 u24 24),Z541⟩,⟨Z1336,Z4827,Z1336,Z1336⟩,⟨(R u39 Z2000 39),Z5610,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6870,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3216 64),Z7159,Z88⟩,⟨Z923,Z4200,Z923,Z923⟩,⟨(R u29 Z1481 29),(R Z4996 u12 12),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6094,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨(R u14 Z255 14),Z3489,Z7343,(R u14 Z255 14)⟩,⟨Z1037,Z4424,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5259,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2451 64),Z6394,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z392,Z3675,(R Z7486 u80 80),Z392⟩,⟨Z1194,Z4705,Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z5455,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6752 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,Z3883,Z7691,Z564⟩,⟨Z1359,Z4863,Z1359,Z1359⟩,⟨(R u56 Z2044 56),Z5675,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),(R Z6935 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,(R Z7203 u24 24),(R u65 Z126 65)⟩,⟨Z962,Z4235,Z962,Z962⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5024 u12 12),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2299 45),Z6194,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3534,(R Z7407 u80 80),(R Z297 u78 78)⟩,⟨Z1095,Z4478,Z1095,Z1095⟩,⟨Z1763,Z5297,Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z6470 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7514,(R u65 Z440 65)⟩,⟨Z1244,(R Z4750 u12 12),Z1244,Z1244⟩,⟨Z1947,Z5502,Z1947,Z1947⟩,⟨Z2681,(R Z6787 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z688 14),Z4010,Z7760,(R u14 Z688 14)⟩,⟨Z1389,(R Z4927 u12 12),Z1389,Z1389⟩,⟨(R u45 Z2084 45),Z5742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2991 126),(R Z6979 u24 24),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3016,Z7001,(R u1 Z8 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4024,Z7783,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1396,(R Z4936 u12 12),Z1396,Z1396⟩,⟨Z2133,Z5802,Z2133,Z2133⟩⟩,⟨⟨Z139,Z3328,Z7211,Z139⟩,⟨Z972,Z4254,Z972,Z972⟩,⟨(R u93 Z1528 93),(R Z5042 u12 12),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2309 45),(R Z6234 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3542,(R Z7413 u80 80),(R u39 Z309 39)⟩,⟨Z1114,Z4496,Z1114,Z1114⟩,⟨Z1789,Z5318,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R Z6486 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3737,Z7525,Z459⟩,⟨(R Z1253 u120 120),Z4772,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1954,Z5522,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3035 124),(R Z7073 u80 80),(R u65 Z29 65)⟩,⟨(R u14 Z780 14),(R Z4072 u12 12),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1424,(R Z4956 u12 12),Z1424,Z1424⟩,⟨(R u108 Z2177 108),Z5974,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z178,Z3382,Z7246,Z178⟩,⟨Z1003,Z4294,Z1003,Z1003⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6306 u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3589,(R Z7435 u80 80),(R Z348 u103 103)⟩,⟨Z1137,Z4552,Z1137,Z1137⟩,⟨Z1837,Z5368,Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6570,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z512,Z3794,Z7579,Z512⟩,⟨Z1318,Z4807,Z1318,Z1318⟩,⟨(R u39 Z1981 39),Z5576,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6830,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R u108 Z3098 108) 124),(R Z7107 u24 24),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4102 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1454 124),(R Z4980 u12 12),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2222 108),Z6046,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z194,Z3454,(R Z7303 u80 80),Z194⟩,⟨Z1026,Z4376,Z1026,Z1026⟩,⟨Z1643,Z5240,Z1643,Z1643⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6358,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z374 u24 24),Z3639,(R Z7458 u80 80),(R Z374 u24 24)⟩,⟨(R Z1173 u24 24),Z4651,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z1859 108),Z5434,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2577 49),Z6683,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z548,Z3854,(R Z7646 u24 24),Z548⟩,⟨Z1347,Z4837,Z1347,Z1347⟩,⟨(R u39 Z2031 39),Z5632,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6902 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3259 u125 125) u128 128),(R Z7189 u80 80),(R u1 Z99 1)⟩,⟨Z930,Z4208,Z930,Z930⟩,⟨(R u93 Z1487 93),(R Z5005 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6134,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨(R u14 Z264 14),Z3498,Z7366,(R u14 Z264 14)⟩,⟨Z1042,Z4444,Z1042,Z1042⟩,⟨Z1723,Z5268,Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u128 128),Z6426,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z402,Z3683,Z7495,Z402⟩,⟨Z1199,(R Z4735 u12 12),Z1199,Z1199⟩,⟨Z1928,Z5464,Z1928,Z1928⟩,⟨(R u113 Z2616 113),Z6758,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3975 u12 12),Z7702,(R u108 Z600 108)⟩,⟨Z1369,Z4884,Z1369,Z1369⟩,⟨(R u56 Z2049 56),Z5708,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),(R Z6947 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3021 u60 60),Z7029,(R u1 Z14 1)⟩,⟨(R Z746 u13 13),Z4032,Z7808,(R Z746 u13 13)⟩,⟨Z1404,(R Z4940 u12 12),Z1404,Z1404⟩,⟨Z2154,Z5846,Z2154,Z2154⟩⟩,⟨⟨Z160,Z3339,Z7222,Z160⟩,⟨Z983,Z4262,Z983,Z983⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5195,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2315 109),(R Z6246 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u39 Z316 39),Z3566,(R Z7419 u80 80),(R u39 Z316 39)⟩,⟨(R Z1119 u24 24),Z4518,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,Z5330,Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6503,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z488,Z3756,Z7540,Z488⟩,⟨(R u29 Z1261 29),Z4778,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,Z5533,Z1962,Z1962⟩,⟨Z2744,Z6800,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3043,(R Z7080 u80 80),(R u65 Z34 65)⟩,⟨Z787,(R Z4078 u12 12),Z787,Z787⟩,⟨Z1442,(R Z4961 u12 12),Z1442,Z1442⟩,⟨Z2189,Z5990,Z2189,Z2189⟩⟩,⟨⟨Z182,Z3397,Z7261,Z182⟩,⟨(R Z1011 u24 24),Z4314,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u93 Z1590 93),Z5223,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R Z6315 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3595,(R Z7441 u80 80),(R Z352 u103 103)⟩,⟨Z1143,Z4568,Z1143,Z1143⟩,⟨Z1847,Z5383,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z529,Z3823,Z7584,Z529⟩,⟨Z1327,Z4815,Z1327,Z1327⟩,⟨(R u39 Z1986 39),Z5592,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6836,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z3201 126),(R Z7115 u24 24),(R u65 Z66 65)⟩,⟨Z904,(R Z4119 u12 12),Z904,Z904⟩,⟨(R u124 Z1458 124),(R Z4985 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2231,Z6058,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z7311,(R u65 Z227 65)⟩,⟨Z1030,Z4386,Z1030,Z1030⟩,⟨(R (R Z1656 u80 80) u128 128),Z5247,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2411 109),Z6367,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z380,Z3647,(R Z7465 u80 80),Z380⟩,⟨Z1179,Z4656,Z1179,Z1179⟩,⟨Z1863,Z5442,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6727,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z3861,(R Z7661 u24 24),Z556⟩,⟨Z1351,Z4844,Z1351,Z1351⟩,⟨(R u39 Z2035 39),Z5646,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6907,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 (R u56 Z3272 56) 64),(R Z7193 u80 80),(R u1 Z103 1)⟩,⟨Z934,Z4214,Z934,Z934⟩,⟨(R u93 Z1493 93),(R Z5012 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6150,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z277,Z3506,(R (R Z7399 u24 24) u80 80),Z277⟩,⟨(R u29 Z1056 29),Z4450,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z6442,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z406,Z3707,(R Z7504 u24 24),Z406⟩,⟨Z1230,(R Z4739 u12 12),Z1230,Z1230⟩,⟨Z1936,Z5476,Z1936,Z1936⟩,⟨(R u56 Z2641 56),(R Z6779 u80 80),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u108 Z607 108),Z3986,Z7719,(R u108 Z607 108)⟩,⟨Z1380,Z4897,Z1380,Z1380⟩,⟨Z2071,Z5718,Z2071,Z2071⟩,⟨(R u126 Z2979 126),Z6954,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3026 124),(R Z7053 u80 80),(R u65 Z21 65)⟩,⟨Z767,(R Z4055 u12 12),Z7846,Z767⟩,⟨Z1409,(R Z4945 u12 12),Z1409,Z1409⟩,⟨(R Z2158 u44 44),Z5935,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨(R Z165 u12 12),Z3355,(R Z7232 u24 24),(R Z165 u12 12)⟩,⟨Z988,Z4274,Z988,Z988⟩,⟨(R u29 Z1556 29),Z5199,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6274,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z328,Z3572,(R (R Z7425 u24 24) u80 80),Z328⟩,⟨Z1125,Z4531,Z1125,Z1125⟩,⟨Z1821,Z5346,Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6519,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z500,Z3763,Z7544,Z500⟩,⟨(R u93 Z1292 93),Z4785,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5541,Z1969,Z1969⟩,⟨(R u126 Z2777 126),Z6812,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 (R u108 Z3081 108) 124),Z7085,(R u1 Z38 1)⟩,⟨Z797,(R Z4084 u12 12),Z797,Z797⟩,⟨(R u124 Z1446 124),(R Z4968 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2210 u44 44),Z6010,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z186,Z3417,Z7285,Z186⟩,⟨Z1018,Z4334,Z1018,Z1018⟩,⟨(R u93 Z1594 93),Z5228,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R Z6334 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z357,Z3615,(R Z7447 u80 80),Z357⟩,⟨Z1147,Z4594,Z1147,Z1147⟩,⟨Z1851,Z5403,Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z6618,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3830,(R Z7633 u24 24),(R Z536 u12 12)⟩,⟨Z1332,Z4820,Z1332,Z1332⟩,⟨(R u39 Z1996 39),Z5602,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6857,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7137,(R u65 Z70 65)⟩,⟨Z920,Z4192,Z920,Z920⟩,⟨(R u29 Z1473 29),(R Z4992 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6071,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z247,Z3465,(R Z7337 u24 24),Z247⟩,⟨Z1034,Z4404,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6382,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z386,Z3671,(R Z7477 u80 80),Z386⟩,⟨Z1184,Z4675,Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5448,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2602 113),(R Z6749 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,Z3880,(R Z7680 u24 24),Z561⟩,⟨Z1356,Z4854,Z1356,Z1356⟩,⟨(R u39 Z2039 39),Z5667,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2927 113),Z6921,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3318,(R Z7199 u80 80),(R u65 Z117 65)⟩,⟨Z957,Z4228,Z957,Z957⟩,⟨Z1500,(R Z5020 u12 12),Z1500,Z1500⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6186 u24 24),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3530,(R Z7403 u80 80),(R Z294 u78 78)⟩,⟨(R u93 Z1082 93),Z4467,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1760,Z5284,Z1760,Z1760⟩,⟨(R u49 Z2502 49),(R Z6458 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3715,(R Z7509 u24 24),(R u1 Z420 1)⟩,⟨Z1238,(R Z4744 u12 12),Z1238,Z1238⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u124 Z2669 124),(R Z6783 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4004,Z7737,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1384,(R Z4924 u12 12),Z1384,Z1384⟩,⟨(R (R Z2080 u103 103) u120 120),Z5733,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R Z6976 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3031 124),(R Z7068 u80 80),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4062 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1413,(R Z4952 u12 12),Z1413,Z1413⟩,⟨(R u108 Z2164 108),Z5958,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨Z173,Z3372,Z7239,Z173⟩,⟨Z993,Z4280,Z993,Z993⟩,⟨(R u29 Z1566 29),Z5209,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6294 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z334,Z3582,(R (R Z7430 u24 24) u80 80),Z334⟩,⟨Z1132,Z4535,Z1132,Z1132⟩,⟨Z1828,Z5354,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3771,(R Z7570 u24 24),(R Z508 u78 78)⟩,⟨Z1309,Z4793,Z1309,Z1309⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R Z2783 u120 120),(R Z6820 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u108 Z3088 108) 124),Z7090,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4096 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1450,(R Z4973 u12 12),Z1450,Z1450⟩,⟨Z2215,Z6030,Z2215,Z2215⟩⟩,⟨⟨Z190,Z3428,(R (R Z7295 u24 24) u80 80),Z190⟩,⟨Z1022,Z4351,Z1022,Z1022⟩,⟨(R u64 Z1616 64),Z5235,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u45 Z2386 45),(R Z6343 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z364,Z3632,(R Z7453 u80 80),Z364⟩,⟨Z1167,Z4604,Z1167,Z1167⟩,⟨(R u108 Z1855 108),Z5426,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2557 113),Z6666,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z543,Z3845,(R Z7639 u24 24),Z543⟩,⟨Z1341,Z4829,Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z5611,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2843 56),Z6876,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,Z7165,(R u1 Z89 1)⟩,⟨Z924,Z4202,Z924,Z924⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4997 u12 12),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 Z2275 108),(R Z6110 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u14 Z256 14),Z3491,Z7344,(R u14 Z256 14)⟩,⟨Z1038,Z4426,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2455 64),(R Z6402 u24 24),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z395,Z3677,(R Z7489 u24 24),Z395⟩,⟨Z1195,Z4706,Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5457,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6753,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z593,Z3884,Z7694,Z593⟩,⟨Z1360,Z4870,Z1360,Z1360⟩,⟨Z2045,Z5688,Z2045,Z2045⟩,⟨(R Z2942 u125 125),(R Z6937 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,Z7206,(R u65 Z127 65)⟩,⟨Z967,Z4236,Z967,Z967⟩,⟨(R u29 Z1505 29),(R Z5028 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),Z6198,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3536,(R Z7408 u80 80),(R Z298 u78 78)⟩,⟨Z1101,Z4486,Z1101,Z1101⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6474 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,Z7516,(R u65 Z441 65)⟩,⟨(R Z1249 u120 120),Z4768,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1948,Z5510,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z6788 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z689 14),Z4012,Z7761,(R u14 Z689 14)⟩,⟨Z1390,(R Z4928 u12 12),Z1390,Z1390⟩,⟨(R u45 Z2096 45),Z5746,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2999,Z6982,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3017,Z7012,(R u1 Z10 1)⟩,⟨Z724,Z4028,Z7789,Z724⟩,⟨Z1401,(R Z4937 u12 12),Z1401,Z1401⟩,⟨Z2136,Z5806,Z2136,Z2136⟩⟩,⟨⟨Z141,Z3333,Z7213,Z141⟩,⟨Z979,Z4258,Z979,Z979⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5046 u12 12),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6235 u80 80),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3543,(R Z7414 u80 80),(R u39 Z310 39)⟩,⟨(R Z1116 u24 24),Z4510,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1812 u103 103),Z5320,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z6494,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3738,Z7531,(R u14 Z466 14)⟩,⟨Z1254,Z4773,Z1254,Z1254⟩,⟨Z1956,Z5525,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z6794 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3037,(R Z7074 u80 80),(R u65 Z30 65)⟩,⟨(R u14 Z781 14),(R Z4074 u12 12),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4957 u12 12),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u108 Z2178 108),Z5978,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨Z179,Z3392,Z7251,Z179⟩,⟨Z1004,Z4295,Z1004,Z1004⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),(R Z6307 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3591,(R Z7436 u80 80),(R Z349 u103 103)⟩,⟨Z1138,Z4556,Z1138,Z1138⟩,⟨(R Z1843 u44 44),Z5372,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z524,Z3797,Z7580,Z524⟩,⟨Z1321,Z4808,Z1321,Z1321⟩,⟨(R u39 Z1982 39),Z5580,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u39 Z2807 39),Z6831,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u124 Z3100 124) u128 128),(R Z7109 u24 24),(R u65 Z63 65)⟩,⟨Z883,(R Z4103 u12 12),Z883,Z883⟩,⟨(R u124 Z1455 124),(R Z4981 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2223 108),Z6050,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,(R Z7304 u80 80),(R u1 Z195 1)⟩,⟨Z1027,Z4378,Z1027,Z1027⟩,⟨(R Z1653 u80 80),Z5241,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6359,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z377 u24 24),Z3641,(R Z7459 u80 80),(R Z377 u24 24)⟩,⟨Z1175,Z4652,Z1175,Z1175⟩,⟨Z1860,Z5436,Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,Z3855,(R Z7652 u24 24),Z550⟩,⟨Z1348,Z4838,Z1348,Z1348⟩,⟨(R u39 Z2032 39),Z5633,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2852 56),Z6903,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3260 u125 125) u128 128),(R (R Z7190 u24 24) u80 80),(R u1 Z100 1)⟩,⟨Z931,Z4210,Z931,Z931⟩,⟨(R u93 Z1489 93),(R Z5006 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2281 108),Z6138,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u14 Z267 14),Z3500,Z7371,(R u14 Z267 14)⟩,⟨(R u29 Z1044 29),Z4446,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3684,(R Z7501 u24 24),(R Z403 u80 80)⟩,⟨Z1200,(R Z4736 u12 12),Z1200,Z1200⟩,⟨Z1930,Z5468,Z1930,Z1930⟩,⟨(R u113 Z2617 113),Z6761,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u108 Z601 108),(R Z3976 u12 12),Z7703,(R u108 Z601 108)⟩,⟨Z1370,Z4888,Z1370,Z1370⟩,⟨(R u56 Z2050 56),Z5710,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6950,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3022 u60 60),Z7039,(R u1 Z18 1)⟩,⟨(R Z747 u13 13),Z4046,Z7810,(R Z747 u13 13)⟩,⟨Z1406,(R Z4941 u12 12),Z1406,Z1406⟩,⟨Z2155,Z5856,Z2155,Z2155⟩⟩,⟨⟨(R Z162 u12 12),Z3351,Z7223,(R Z162 u12 12)⟩,⟨Z984,Z4264,Z984,Z984⟩,⟨Z1553,Z5196,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6250,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u39 Z319 39),Z3568,(R Z7421 u80 80),(R u39 Z319 39)⟩,⟨(R Z1121 u24 24),Z4526,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1817 u103 103),Z5335,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z489,Z3758,Z7541,Z489⟩,⟨(R u93 Z1281 93),Z4779,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R u56 Z2750 56),(R Z6806 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨Z35,Z3044,Z7082,Z35⟩,⟨(R u14 Z791 14),(R Z4079 u12 12),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u124 Z1443 124),(R Z4965 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2204,Z5994,Z2204,Z2204⟩⟩,⟨⟨Z183,Z3399,Z7266,Z183⟩,⟨(R Z1015 u24 24),Z4326,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1591 93),Z5224,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6318 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z353,Z3596,(R Z7442 u80 80),Z353⟩,⟨Z1144,Z4570,Z1144,Z1144⟩,⟨Z1848,Z5385,Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6606,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z3826,Z7601,Z531⟩,⟨Z1328,Z4816,Z1328,Z1328⟩,⟨(R u39 Z1987 39),Z5593,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2835 u120 120),Z6840,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7116 u24 24),(R u65 Z67 65)⟩,⟨Z906,(R Z4120 u12 12),Z906,Z906⟩,⟨(R u124 Z1459 124),(R Z4986 u12 12),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2235,Z6062,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z232 65),Z3462,Z7312,(R u65 Z232 65)⟩,⟨Z1031,Z4394,Z1031,Z1031⟩,⟨(R (R Z1657 u80 80) u128 128),Z5248,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2412 109),Z6370,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z382,Z3649,(R Z7466 u80 80),Z382⟩,⟨Z1180,Z4670,Z1180,Z1180⟩,⟨(R u108 Z1864 108),Z5443,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2589 49),(R Z6733 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z3866,(R Z7662 u24 24),Z557⟩,⟨Z1353,Z4850,Z1353,Z1353⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5654,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u49 Z2895 49),Z6908,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u56 Z3273 56) 64),(R Z7194 u80 80),(R u1 Z104 1)⟩,⟨Z936,Z4216,Z936,Z936⟩,⟨(R u93 Z1494 93),(R Z5014 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6154,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z285,Z3512,(R Z7400 u80 80),Z285⟩,⟨(R u93 Z1070 93),Z4451,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z5278,Z1737,Z1737⟩,⟨(R u49 Z2496 49),(R Z6450 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,(R Z7506 u24 24),(R u1 Z408 1)⟩,⟨Z1232,(R Z4740 u12 12),Z1232,Z1232⟩,⟨Z1937,Z5480,Z1937,Z1937⟩,⟨(R u56 Z2647 56),(R Z6780 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3994,Z7723,(R u108 Z611 108)⟩,⟨Z1381,(R Z4921 u12 12),Z1381,Z1381⟩,⟨Z2074,Z5719,Z2074,Z2074⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6960,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3028 124),Z7054,(R u65 Z22 65)⟩,⟨Z768,(R Z4056 u12 12),Z768,Z768⟩,⟨Z1410,(R Z4946 u12 12),Z1410,Z1410⟩,⟨(R Z2159 u44 44),Z5939,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨(R Z166 u12 12),Z3357,(R Z7234 u24 24),(R Z166 u12 12)⟩,⟨Z989,Z4275,Z989,Z989⟩,⟨(R u29 Z1557 29),Z5202,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z329,Z3575,(R (R Z7426 u24 24) u80 80),Z329⟩,⟨Z1127,Z4532,Z1127,Z1127⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨Z2522,Z6526,Z2522,Z2522⟩⟩,⟨⟨Z501,Z3764,Z7553,Z501⟩,⟨(R u93 Z1293 93),Z4789,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5546,Z1971,Z1971⟩,⟨(R u126 Z2778 126),Z6814,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3082 124),Z7086,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4087 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,(R Z4969 u12 12),Z1447,Z1447⟩,⟨(R Z2211 u44 44),Z6014,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z187,Z3422,Z7290,Z187⟩,⟨Z1019,Z4336,Z1019,Z1019⟩,⟨(R u93 Z1595 93),Z5229,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),(R Z6335 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z358,Z3616,(R Z7449 u80 80),Z358⟩,⟨Z1148,Z4599,Z1148,Z1148⟩,⟨(R u108 Z1852 108),Z5407,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2554 113),Z6622,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3831,(R Z7635 u24 24),(R Z537 u12 12)⟩,⟨Z1333,Z4821,Z1333,Z1333⟩,⟨(R u39 Z1998 39),Z5603,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2839 u103 103),Z6859,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R Z3209 u125 125) 126),Z7146,(R u65 Z71 65)⟩,⟨Z921,Z4194,Z921,Z921⟩,⟨(R u29 Z1474 29),(R Z4993 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2272 108),Z6078,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u14 Z249 14),Z3467,(R Z7339 u24 24),(R u14 Z249 14)⟩,⟨Z1035,Z4418,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5257,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2433 u103 103),Z6386,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z389,Z3672,(R Z7481 u80 80),Z389⟩,⟨Z1190,Z4676,Z1190,Z1190⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5449,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2603 113),Z6750,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z3881,Z7688,Z562⟩,⟨Z1357,Z4858,Z1357,Z1357⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5671,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2928 113),(R Z6932 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,(R Z7200 u80 80),(R u65 Z118 65)⟩,⟨Z959,Z4232,Z959,Z959⟩,⟨(R u29 Z1501 29),(R Z5022 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2290 108),(R Z6187 u24 24),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨(R Z295 u78 78),Z3531,(R Z7405 u80 80),(R Z295 u78 78)⟩,⟨(R u93 Z1083 93),Z4470,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1761,Z5292,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R Z6462 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3716,(R Z7510 u24 24),(R Z429 u13 13)⟩,⟨Z1239,(R Z4745 u12 12),Z1239,Z1239⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R u124 Z2674 124),(R Z6784 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4006,Z7742,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1386,(R Z4925 u12 12),Z1386,Z1386⟩,⟨(R (R Z2081 u103 103) u120 120),Z5737,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u126 Z2989 126),(R Z6977 u24 24),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3032 124),(R Z7069 u80 80),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R Z4066 u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1414,(R Z4953 u12 12),Z1414,Z1414⟩,⟨(R u108 Z2165 108),Z5962,(R u108 Z2165 108),(R u108 Z2165 108)⟩⟩,⟨⟨Z174,Z3373,Z7240,Z174⟩,⟨Z997,Z4288,Z997,Z997⟩,⟨(R u29 Z1567 29),Z5210,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,(R Z6298 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z340,Z3585,(R (R Z7431 u24 24) u80 80),Z340⟩,⟨Z1133,Z4536,Z1133,Z1133⟩,⟨Z1830,Z5356,Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z6550,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z509,Z3773,(R Z7572 u24 24),Z509⟩,⟨Z1310,Z4800,Z1310,Z1310⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨Z2787,(R Z6821 u24 24),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u108 Z3092 108) 124),Z7091,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4098 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1451,(R Z4974 u12 12),Z1451,Z1451⟩,⟨(R u108 Z2217 108),Z6035,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z191,Z3430,(R Z7297 u80 80),Z191⟩,⟨Z1023,Z4352,Z1023,Z1023⟩,⟨(R u64 Z1625 64),Z5236,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6350,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z366,Z3633,(R Z7455 u80 80),Z366⟩,⟨(R Z1170 u24 24),Z4618,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1856,Z5430,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z544,Z3847,(R Z7641 u24 24),Z544⟩,⟨Z1342,Z4831,Z1342,Z1342⟩,⟨(R u39 Z2002 39),Z5612,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6886 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3254,(R Z7173 u80 80),(R u1 Z90 1)⟩,⟨Z926,Z4204,Z926,Z926⟩,⟨(R u93 Z1484 93),(R Z5001 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6114,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨(R u14 Z261 14),Z3493,Z7345,(R u14 Z261 14)⟩,⟨Z1039,Z4430,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u44 44),Z6406,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z398,Z3679,Z7490,Z398⟩,⟨Z1196,Z4707,Z1196,Z1196⟩,⟨(R Z1920 u103 103),Z5458,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6754,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z594,Z3885,Z7697,Z594⟩,⟨Z1362,Z4871,Z1362,Z1362⟩,⟨(R u56 Z2046 56),Z5692,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,(R Z6938 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,Z7207,(R u65 Z128 65)⟩,⟨Z968,Z4250,Z968,Z968⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5036 u12 12),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3538,(R Z7409 u80 80),(R Z299 u78 78)⟩,⟨Z1102,Z4488,Z1102,Z1102⟩,⟨(R u39 Z1770 39),Z5302,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),(R Z6478 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,Z7518,(R u65 Z446 65)⟩,⟨(R Z1250 u120 120),Z4769,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1950,Z5516,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z6789 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4014,Z7770,(R u14 (R Z692 u13 13) 14)⟩,⟨Z1391,(R Z4930 u12 12),Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z5782,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,Z6984,Z3011,Z3011⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41107 ok41107)
