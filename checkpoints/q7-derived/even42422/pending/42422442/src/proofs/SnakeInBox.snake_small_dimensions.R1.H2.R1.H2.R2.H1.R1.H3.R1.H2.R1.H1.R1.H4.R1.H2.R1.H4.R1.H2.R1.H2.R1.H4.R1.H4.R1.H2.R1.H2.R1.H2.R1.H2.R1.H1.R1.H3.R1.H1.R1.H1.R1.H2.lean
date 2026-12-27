import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 1324114368627269638) (lf 9372026953419035902006) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1663115) (lf 1153012774138593302) (lf 1663115) (lf 1663115)) (lf 16175194343)) (node (node (lf 110511187370117) (lf 8855301925681393827856) (lf 110511187370117) (lf 110511187370117)) (node (lf 131954281660588) (lf 140754333909014) (lf 131954281660588) (lf 131954281660588)) (node (lf 65426915254343) (lf 1098986069003124804) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280365750)) (node (node (lf 44531361882121) (lf 1409068) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 140754334449752) (lf 3825655861) (lf 3825655861)) (node (lf 794717) (lf 1153056760912593012) (lf 794717) (lf 794717)) (lf 3162371)) (node (node (lf 3825410069) (lf 139652339056726) (lf 3825410069) (lf 3825410069)) (node (lf 12953575599) (lf 1107960283043332104) (lf 12953575599) (lf 12953575599)) (lf 9003074085041038983332) (lf 3506497))) (node (node (node (lf 2483101701) (lf 5756068777307456864272) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 1130504670667014152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 9076861016248450646038) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662171728)) (node (node (lf 24740957921293) (lf 98966247473176) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 1107976778201088038) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 9076861041537218084932) (lf 1777753) (lf 1777753)) (lf 1693418338862694456)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 1130537662861443182) (lf 499763) (lf 499763)) (lf 6510338135) (lf 3293449)) (node (node (lf 119309428007061) (lf 109963242962996) (lf 119309428007061) (lf 119309428007061)) (node (lf 5167980613) (lf 7231952416195958210572) (lf 5167980613) (lf 5167980613)) (lf 1908841) (lf 3457357))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1130511268005314572) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528078) (lf 140748494864420) (lf 130856783528078) (lf 130856783528078)) (lf 16443662547)) (node (node (lf 95118293082253) (lf 7084369463003828371480) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 138001863196740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 1108019656671526982) (lf 123709622509721) (lf 123709622509721)) (lf 9445872513900345131228)) (node (node (lf 810733704834072708) (lf 100067638165556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 666607516339306504) (lf 1466539) (lf 1466539)) (lf 123709958095064) (lf 3211553)) (node (node (lf 121506572181645) (lf 138551887888456) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 1153051256375050252) (lf 48933166964805) (lf 48933166964805)) (lf 15772246187) (lf 3490139))) (node (node (node (lf 10134610055) (lf 139647641436176) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 738675560972320788) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1062950674377605176) (lf 1728595) (lf 1728595)) (lf 138554908639412)) (node (node (lf 1215997189231337478) (lf 94568469331996) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 105015777091735) (lf 138005219033158) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 9003056061838852423768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304359002353)) (node (node (lf 819738705199775878) (lf 123158187999296) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559213) (lf 882780298453483528) (lf 12953559213) (lf 12953559213)) (lf 7852597349) (lf 3457325)) (node (node (lf 1297071878934036496) (lf 9371954890327439704108) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 48933703852041) (lf 882786896194338836) (lf 48933703852041) (lf 48933703852041)) (lf 139104396091565) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 9371909865326282195008) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928551710789) (lf 8560172038198548529174) (lf 59928551710789) (lf 59928551710789)) (lf 17114718443)) (node (node (lf 900799099506311300) (lf 8265060158517142978576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281644176) (lf 137999715794980) (lf 131954281644176) (lf 131954281644176)) (node (lf 103367511432038939215151126) (lf 1044942872669454404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372058511608756486326)) (node (node (lf 9731956877) (lf 1572928) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 1130537662458789992) (lf 3825639449) (lf 3825639449)) (lf 761933) (lf 3252619)) (node (node (lf 3825410057) (lf 138554572243056) (lf 3825410057) (lf 3825410057)) (node (lf 17114325167) (lf 8707908112678497615880) (lf 17114325167) (lf 17114325167)) (lf 7047274535) (lf 3195205))) (node (node (node (lf 4630618117) (lf 6420151563962208682000) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 137997836746760) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 9076897045045469675542) (lf 130305886822541) (lf 130305886822541)) (lf 141303419363565)) (node (node (lf 80999653353768227677749252) (lf 117657945423896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337364) (lf 138001057890360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 127550328799302) (lf 6510288983) (lf 6510288983)) (lf 1040507)) (node (node (lf 3557007381) (lf 138550008840236) (lf 3557007381) (lf 3557007381)) (node (lf 516139) (lf 140753863868443) (lf 516139) (lf 516139)) (lf 1843423) (lf 3326221)) (node (node (lf 972878684850667668) (lf 109963377180726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 112713432342661) (lf 1044912086343794700) (lf 112713432342661) (lf 112713432342661)) (lf 132506789404873) (lf 3211601))) (node (node (node (lf 1543577607) (lf 131951059927056) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 1044920335097200652) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 1044926379995037734) (lf 62128917192781) (lf 62128917192781)) (lf 9224480056519836713138)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 1130533261996294212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687640) (lf 1098997064119550032) (lf 123159866687640) (lf 123159866687640)) (lf 2089087)) (node (node (lf 47832446984199) (lf 117659824472116) (lf 47832446984199) (lf 47832446984199)) (node (lf 9224227824150015983770) (lf 6124994647185017716744) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140752589652184) (lf 3227941)) (node (node (lf 990895282651873420) (lf 131955086458956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874311) (lf 738668409583337486) (lf 57729796874311) (lf 57729796874311)) (lf 62129722712141) (lf 3440993))) (node (node (node (lf 1122313) (lf 8855211853688846254096) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 85222083919892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 8560262128882793775160) (lf 16309182611) (lf 16309182611)) (lf 7986896951)) (node (node (lf 11745239183) (lf 131951865233436) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 138004279394384) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 9076861052532334362712) (lf 2056413) (lf 2056413)) (lf 141304358904001)) (node (node (lf 963870386017198214) (lf 112163608428616) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058205) (lf 8707745983091911983112) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 3391797)) (node (node (lf 1315079681447600132) (lf 9371954891426951331886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502109321) (lf 972858889278717972) (lf 119310502109321) (lf 119310502109321)) (lf 9298240007368016167116) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 8855355999663247949896) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 140747555258390) (lf 59928551661581) (lf 59928551661581)) (lf 17114718383)) (node (node (lf 1006739467) (lf 8855446040869469945872) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1107975678689460260) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 140750642348100) (lf 122610110881943) (lf 122610110881943)) (lf 7986815065)) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 1099008059235991579) (lf 106115288719513) (lf 106115288719513)) (lf 6241755165) (lf 3449251)) (node (node (lf 84122774184073) (lf 109962706092076) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575609) (lf 9003074032256896827400) (lf 12953575609) (lf 12953575609)) (lf 7986798631) (lf 3162439))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 1098953083653939208) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 882795692287361060) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952559)) (node (node (lf 86321394720907) (lf 139648178307096) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702322573461) (lf 1130522266074546232) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 17180524614) (lf 6510288969) (lf 6510288969)) (lf 2056427)) (node (node (lf 99516339626131) (lf 105564793733166) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 630578719320277000) (lf 1564861) (lf 1564861)) (lf 2089183) (lf 3277077)) (node (node (lf 221203) (lf 112163071557696) (lf 221203) (lf 221203)) (node (lf 125357748953220) (lf 1062926485121794060) (lf 125357748953220) (lf 125357748953220)) (lf 128108541542600) (lf 3424597))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 1107970729880502284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 7969876246530466807864) (lf 53331750363153) (lf 53331750363153)) (lf 958517)) (node (node (lf 7526974222789667537028) (lf 105563585773596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424767508519) (lf 140754334285892) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1108013059601662032) (lf 761939) (lf 761939)) (lf 141304358953199)) (node (node (lf 10256777044238889312262) (lf 105565330604086) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389140541) (lf 1153003977105915912) (lf 8389140541) (lf 8389140541)) (lf 1925349) (lf 3211559)) (node (node (lf 6509797401) (lf 131956428636256) (lf 6509797401) (lf 6509797401)) (node (lf 57729259986953) (lf 9076861011850404134926) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 9297942718657935556624) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953444497) (lf 1130533258775068692) (lf 12953444497) (lf 12953444497)) (node (lf 7852466197) (lf 9003056044246666379320) (lf 7852466197) (lf 7852466197)) (lf 69826975260727)) (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 17181925456) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 9076861061328427384936) (lf 2056415) (lf 2056415)) (lf 141304224555201)) (node (node (lf 31337759301653) (lf 139651399532616) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 1044909887320539144) (lf 16980091037) (lf 16980091037)) (lf 15638241477) (lf 3359031)) (node (node (lf 10773348927599370608644) (lf 9298077846437966217268) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 118760746287240) (lf 9076843000750429503508) (lf 118760746287240) (lf 118760746287240)) (lf 9298226494919463764140) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 3441023) (lf 80273610948740) (lf 80273610948740)) (node (lf 15771984011) (lf 9372026976508780085344) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 9076770944255903072278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946257)) (node (node (lf 11476787339) (lf 7379400274593406222360) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 137999849930790) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 8707908145663846449220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852597305)) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857240) (lf 1108015258960576620) (lf 101717040857240) (lf 101717040857240)) (lf 15101304989) (lf 3178761)) (node (node (lf 119307280507017) (lf 123156980039726) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 8707538819708075819020) (lf 141300197728441) (lf 141300197728441)) (lf 15638257831) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1179664) (lf 10000375941) (lf 10000375941)) (node (lf 12684992653) (lf 1130484879725854732) (lf 12684992653) (lf 12684992653)) (node (lf 14899822734) (lf 1062939679261327396) (lf 14899822734) (lf 14899822734)) (lf 17248952553)) (node (node (lf 112710479093899) (lf 131951596797976) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 1130537659237564472) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 1099005860212703302) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675216444)) (node (node (lf 99516339626117) (lf 123156980039726) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 9002641686692668473352) (lf 2056381) (lf 2056381)) (lf 12986944728738600517712) (lf 3391773)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (node (lf 1468229558448218118) (lf 1153040261258608652) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7449976939) (lf 3424599))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (node (lf 12819226791) (lf 1130504671069667342) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632368042000) (lf 972878680487936056) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 138554908754148)) (node (node (lf 7527046286980976582788) (lf 123155772080156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101717107957927) (lf 138004279394374) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 140753326932048) (lf 778315) (lf 778315)) (lf 9445881521099734106334)) (node (node (lf 118207768879239) (lf 138550679928886) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 828737103596027912) (lf 4094009373) (lf 4094009373)) (lf 1990891) (lf 3326247)) (node (node (lf 4362280977) (lf 7527082324569524437036) (lf 4362280977) (lf 4362280977)) (node (lf 57730333745221) (lf 7969822183543728963604) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091627) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 7527082309176361648144) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174817453) (lf 1130522263792844822) (lf 16174817453) (lf 16174817453)) (node (lf 12544308438262711205908) (lf 107757508804676) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 135805995245751)) (node (node (lf 1140973577) (lf 9371846795140289593372) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 1130533263338471512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 9076870070726705397868) (lf 2056395) (lf 2056395)) (lf 1157564759124213952)) (node (node (lf 5972893719) (lf 138552156323916) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 972852292208951304) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 3350935)) (node (node (lf 125355869642884) (lf 9371810780636921724982) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874296242312) (lf 9076536757075279380502) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13503521126143666995246) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1324114369164140550) (lf 9298059838636526469184) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15772246155) (lf 828744800177422358) (lf 15772246155) (lf 15772246155)) (lf 17114734831)) (node (node (lf 110511187435657) (lf 9298023783451228373008) (lf 110511187435657) (lf 110511187435657)) (node (lf 131953073684624) (lf 828752501791981604) (lf 131953073684624) (lf 131953073684624)) (node (lf 48934106488855) (lf 1107993268392083524) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280234678)) (node (node (lf 5435957261) (lf 1425454) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 1130533264412213352) (lf 4362543159) (lf 4362543159)) (lf 6510321741) (lf 3187075)) (node (node (lf 5972893717) (lf 131956428636256) (lf 5972893717) (lf 5972893717)) (node (lf 17114341567) (lf 140746615816200) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3522881))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1130511267736879112) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 1153051257046138902) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662138960)) (node (node (lf 42333143965709) (lf 100065759117336) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 140754334040102) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 1153055658179723332) (lf 6510288983) (lf 6510288983)) (lf 1693418338057388088)) (node (node (lf 1677893651) (lf 117659287601196) (lf 1677893651) (lf 1677893651)) (node (lf 499755) (lf 1130538762373087342) (lf 499755) (lf 499755)) (lf 8523620447) (lf 3326217)) (node (node (lf 119309428007049) (lf 112162266251316) (lf 119309428007049) (lf 119309428007049)) (node (lf 5167947781) (lf 828739302619283468) (lf 5167947781) (lf 5167947781)) (lf 7584161893) (lf 3490125))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 137998105100300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1153040262869221412) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515)) (node (node (lf 112710479126669) (lf 7527136356769936703512) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759972) (lf 138001863278660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441666201) (lf 140753863868486) (lf 119311441666201) (lf 119311441666201)) (lf 9445872513900345000124)) (node (node (lf 810733705035423876) (lf 105565196386356) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1466523) (lf 666607517010395144) (lf 1466523) (lf 1466523)) (lf 1153045214564942040) (lf 3244321)) (node (node (lf 846763051944411276) (lf 139651399532616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 1153055654421626892) (lf 57729259987013) (lf 57729259987013)) (lf 9224444023324234301610) (lf 3318163))) (node (node (node (lf 11208351879) (lf 6641602564839673528336) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 1130493676355878932) (lf 131403384971431) (lf 131403384971431)) (node (lf 712787) (lf 1071957873766563896) (lf 712787) (lf 712787)) (lf 2023543)) (node (node (lf 9731956875) (lf 98966515908636) (lf 9731956875) (lf 9731956875)) (node (lf 135802505339063) (lf 17181925446) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 9076843038133824847960) (lf 1827037) (lf 1827037)) (lf 141304359002337)) (node (node (lf 963853893275631750) (lf 131954281152576) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559197) (lf 882780299124572168) (lf 12953559197) (lf 12953559197)) (lf 7047258181) (lf 3506477)) (node (node (lf 1297089471120080912) (lf 7084369475098456277038) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 57729796874249) (lf 8560172037099036901396) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590605) (lf 3309933)))) (node (node (node (node (lf 1161938600137375748) (lf 3441021) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052433063) (lf 9298167925027583557696) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928820162629) (lf 9076680872263355498518) (lf 59928820162629) (lf 59928820162629)) (lf 16040943791)) (node (node (lf 900803497552822404) (lf 8855355968876922372112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 1130522264732368932) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 1062957271447371844) (lf 135804250415315) (lf 135804250415315)) (lf 7986913385)) (node (node (lf 9731956873) (lf 1638472) (lf 9731956873) (lf 9731956873)) (node (lf 4362543129) (lf 1108013062084804712) (lf 4362543129) (lf 4362543129)) (lf 1024093) (lf 3318163)) (node (node (lf 5972893705) (lf 139654083887216) (lf 5972893705) (lf 5972893705)) (node (lf 1144019871287656622) (lf 9003056017858387312648) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7449927751) (lf 3227973))) (node (node (node (lf 2483200005) (lf 6641512492847125954576) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 1130522262853320712) (lf 11611234469) (lf 11611234469)) (node (lf 1062970472097464516) (lf 1153056754604359702) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175194349)) (node (node (lf 81000833945388945089052676) (lf 123155503644696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 101160438923291) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 129749620490310) (lf 53332287348761) (lf 53332287348761)) (lf 2072827)) (node (node (lf 83417800140907063963435012) (lf 139649520484396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417835) (lf 140754334679156) (lf 417835) (lf 417835)) (lf 17114603743) (lf 3162383)) (node (node (lf 972878684850667656) (lf 112162400469046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125358017413317) (lf 140746884169740) (lf 125358017413317) (lf 125358017413317)) (lf 1080992019110461640) (lf 3244369))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 1130531059214909452) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 9076861025044543668262) (lf 53331750395921) (lf 53331750395921)) (lf 2007157)) (node (node (lf 112711552835717) (lf 95667980976156) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 1130534361507938372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 140751984590928) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529118)) (node (node (lf 10256632912558071889926) (lf 131953475846196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362575925) (lf 675614715594063880) (lf 4362575925) (lf 4362575925)) (lf 843877) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 138552156323916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 1044913185855504398) (lf 44535120453641) (lf 44535120453641)) (lf 68726792478797) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 9297933711458680799248) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953444525) (lf 137998642053140) (lf 12953444525) (lf 12953444525)) (node (lf 133055269986450) (lf 9002983986652628320312) (lf 133055269986450) (lf 133055269986450)) (lf 8523800663)) (node (node (lf 11745222795) (lf 139648446742556) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 138004547862608) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 9076897081329353392216) (lf 1810587) (lf 1810587)) (lf 141304358772929)) (node (node (lf 963870385950048390) (lf 117661166649416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 1153029265873731592) (lf 16980091061) (lf 16980091061)) (lf 6778560549) (lf 3424565)) (node (node (lf 1315106070263595045) (lf 7527136372163099492404) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 128106595131529) (lf 1044916484390387732) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007368016167084) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 9372081006510169096264) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1044917583902015510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9372026984762366017710)) (node (node (lf 9597722763) (lf 9371954874934276915216) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 140754334023716) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 8560262135479863541828) (lf 135804250415255) (lf 135804250415255)) (lf 7986815033)) (node (node (lf 1543675923) (lf 1966192) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 1130537662727225452) (lf 106115288703129) (lf 106115288703129)) (lf 8389369885) (lf 3482023)) (node (node (lf 101715094462613) (lf 112161729380396) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744825) (lf 9076861008551869251592) (lf 141300197744825) (lf 141300197744825)) (lf 6912794663) (lf 3211591))) (node (node (node (lf 10000343173) (lf 7084252365015470014480) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 140754333794312) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097415308) (lf 90165322760228) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419347177)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 103916265447589) (lf 1044936279022436408) (lf 103916265447589) (lf 103916265447589)) (node (lf 794713) (lf 1044953867785797702) (lf 794713) (lf 794713)) (lf 2072701)) (node (node (lf 86321931657349) (lf 109962840309806) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 630578719991365640) (lf 1548467) (lf 1548467)) (lf 1843297) (lf 3293461)) (node (node (lf 1286299) (lf 117660629778496) (lf 1286299) (lf 1286299)) (node (lf 125358017388676) (lf 1098955282677628940) (lf 125358017388676) (lf 125358017388676)) (lf 131957033582792) (lf 3473749))) (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (node (lf 11745452199) (lf 140746883817484) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 8560172056890246201400) (lf 62127843385361) (lf 62127843385361)) (lf 8389566517)) (node (node (lf 7527046280383705464964) (lf 109961632350236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508503) (lf 16844980294) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 140753058463824) (lf 761931) (lf 761931)) (lf 141304358887647)) (node (node (lf 100615582834835) (lf 112162400469046) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 738665111048454152) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3227943)) (node (node (lf 4362313745) (lf 138553498501216) (lf 4362313745) (lf 4362313745)) (node (lf 48933703852101) (lf 9076473705580984451092) (lf 48933703852101) (lf 48933703852101)) (lf 62129722466349) (lf 3195235))) (node (node (node (lf 9740205143286557491204) (lf 9371729694952907980816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174817455) (lf 1130534358286712852) (lf 16174817455) (lf 16174817455)) (node (lf 7852302357) (lf 9076843020541638803512) (lf 7852302357) (lf 7852302357)) (lf 65428660084791)) (node (node (lf 9346855575561) (lf 7379508363183486566428) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 1044953871208480856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 9076897090125446414440) (lf 1826971) (lf 1826971)) (lf 141303419248833)) (node (node (lf 48929945346069) (lf 117661435084876) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 1062924286098456584) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3359035)) (node (node (lf 125906229502117) (lf 9371864822732938641460) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839309448) (lf 9076861015148939018260) (lf 127556839309448) (lf 127556839309448)) (lf 9298240007367613317292) (lf 3506545)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 9372081019704308629600) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939107644646129676) (lf 9003056025554968707094) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856913489)) (node (node (lf 7453250302387237781643) (lf 1245208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 1130522264866586662) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108004270019068054) (lf 9003056050843736145988) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 7852466233)) (node (node (lf 12013723795) (lf 98967589650476) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897432) (lf 1130538762238869612) (lf 105565532897432) (lf 105565532897432)) (lf 16980353229) (lf 3211529)) (node (node (lf 119309428007063) (lf 138550143057966) (lf 119309428007063) (lf 119309428007063)) (node (lf 17248559289) (lf 9076473701182937939980) (lf 17248559289) (lf 17248559289)) (lf 16577847527) (lf 3342663))) (node (node (node (lf 11074117765) (lf 94567664025616) (lf 11074117765) (lf 11074117765)) (node (lf 15906349229) (lf 738675560435449868) (lf 15906349229) (lf 15906349229)) (node (lf 15973564558) (lf 1071946878650286116) (lf 15973564558) (lf 15973564558)) (lf 1990771)) (node (node (lf 86321394720901) (lf 138548666662936) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025317) (lf 1107986673805738040) (lf 134702591025317) (lf 134702591025317)) (node (lf 729113) (lf 1108013059601662022) (lf 729113) (lf 729113)) (lf 14020088513050138345532)) (node (node (lf 702645114753925252) (lf 131953073193006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564851) (lf 8559928836122088685576) (lf 1564851) (lf 1564851)) (lf 141302345490649) (lf 3440925)) (node (node (lf 1946329101) (lf 139650862661696) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504451858438) (lf 9003056020057410568204) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040960235) (lf 3490135))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 85221681266702) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226405969936) (lf 1044936275599605816) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1135041812513980596)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 138004547862598) (lf 101717107957911) (lf 101717107957911)) (node (lf 680011) (lf 1108019656671526992) (lf 680011) (lf 680011)) (lf 9445881521099733975230)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 7969822176946659196936) (lf 8389107757) (lf 8389107757)) (lf 133056612319460) (lf 3375405)) (node (node (lf 6509764625) (lf 7527172396562072010796) (lf 6509764625) (lf 6509764625)) (node (lf 48933166948361) (lf 8560117993903508357140) (lf 48933166948361) (lf 48933166948361)) (lf 139104396091621) (lf 3228009))) (node (node (node (lf 110511187370119) (lf 8855247882485865283600) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174653585) (lf 1044920335768289302) (lf 16174653585) (lf 16174653585)) (node (lf 12544308436063285182484) (lf 972885277557702724) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 140204310323415)) (node (node (lf 44531361898505) (lf 9371864809538799108124) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 1130537661385048152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 9076897092324469669996) (lf 1663131) (lf 1663131)) (lf 9482770506746634698944)) (node (node (lf 31337759301641) (lf 139651667968076) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341879) (lf 1044909887320621064) (lf 8523341879) (lf 8523341879)) (lf 16443547845) (lf 3375425)) (node (node (lf 125356406513796) (lf 9298059833138968330294) (lf 125356406513796) (lf 125356406513796)) (node (lf 1663051) (lf 1153011674626949142) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 8855355995265201438784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 9076626829067826954262) (lf 1679437) (lf 1679437)) (lf 140203907735727)) (node (node (lf 684626317392527492) (lf 7527172381168909221904) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1080969475363537040) (lf 1130504672546062372) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 65426780905495) (lf 140750642266180) (lf 65426780905495) (lf 65426780905495)) (lf 1112522164304265398)) (node (node (lf 5435957257) (lf 1474612) (lf 5435957257) (lf 5435957257)) (node (lf 3825655833) (lf 1130534363923857512) (lf 3825655833) (lf 3825655833)) (lf 8389402717) (lf 3195139)) (node (node (lf 31337759285257) (lf 138553498501216) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 8560262102494514708488) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3547567))) (node (node (node (lf 1409392645) (lf 83572547584016) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 137997836664840) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 9076870023447705403414) (lf 130306960629957) (lf 130306960629957)) (lf 1657386792527921232)) (node (node (lf 42334217707533) (lf 105563317338136) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 1130511270958104632) (lf 64325255864341) (lf 64325255864341)) (node (lf 729175) (lf 1153056757691367492) (lf 729175) (lf 729175)) (lf 1693417238545760312)) (node (node (lf 1946361877) (lf 123156845821996) (lf 1946361877) (lf 1946361877)) (node (lf 499739) (lf 140754334629998) (lf 499739) (lf 499739)) (lf 8523604055) (lf 3195149)) (node (node (lf 828746454143238280) (lf 138550545711156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940561512800755716) (lf 8560117989505461846028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7584161865) (lf 3539277))) (node (node (node (lf 1105927) (lf 112159850332176) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 85221547048972) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 9076861023945032040484) (lf 62127843418185) (lf 62127843418185)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 9298023787849274884120) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 1130522266879852612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622395033) (lf 140753998102598) (lf 123709622395033) (lf 123709622395033)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371)) (lf 140752589668572) (lf 3178789)) (node (node (lf 990878240020267148) (lf 117661435084876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 9076473702282449567758) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 3375457))) (node (node (node (lf 11208417415) (lf 7527046280379342618640) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 1130504671472320532) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1107986671322398776) (lf 16309215443) (lf 16309215443)) (lf 8523800691)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 138003205521488) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1153049062452035672) (lf 1810643) (lf 1810643)) (lf 141304359002305)) (node (node (lf 963870386017198226) (lf 138551351017536) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980123837) (lf 7969876220142187741192) (lf 16980123837) (lf 16980123837)) (lf 7047258149) (lf 3522861)) (node (node (lf 10625756967207180632080) (lf 9371765740242601426990) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 57730333745161) (lf 81369229738004) (lf 57730333745161) (lf 57730333745161)) (lf 139104127590573) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 126455515504774) (lf 9371954901322555981888) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388872717) (lf 1153029266813255702) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439)) (node (node (lf 900803498022609030) (lf 9298077826646756917264) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3691421747) (lf 1044925283906158628) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 1098986069003206724) (lf 119311441748119) (lf 119311441748119)) (lf 7986913369)) (node (node (lf 9731940489) (lf 1671244) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719541) (lf 1130538761970434152) (lf 106115288719541) (lf 106115288719541)) (lf 761885) (lf 3350935)) (node (node (lf 5973155865) (lf 139654889193596) (lf 5973155865) (lf 5973155865)) (node (lf 1581121) (lf 9076842994153359736840) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 3293509))) (node (node (node (lf 4630683653) (lf 7895891089861657165840) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 1044920334828765192) (lf 11611234445) (lf 11611234445)) (node (lf 990904631520952460) (lf 747687703466000420) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419363561)) (node (node (lf 81000834017446539126980612) (lf 131951596797976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 101165472284728) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 134148203872326) (lf 5973401673) (lf 5973401673)) (lf 2089211)) (node (node (lf 86321931657363) (lf 98967723868206) (lf 86321931657363) (lf 86321931657363)) (node (lf 352283) (lf 140754334695542) (lf 352283) (lf 352283)) (lf 1827031) (lf 3244303)) (node (node (lf 972878684850651272) (lf 117659958689846) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 112163609419908) (lf 972854491232206860) (lf 112163609419908) (lf 112163609419908)) (lf 131957033582820) (lf 3375445))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 1130533258238197772) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 882806686732550200) (lf 62127843418129) (lf 62127843418129)) (lf 1024117)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 1130537660042870852) (lf 1499191) (lf 1499191)) (node (lf 123159866572952) (lf 1062977062656868432) (lf 123159866572952) (lf 123159866572952)) (lf 14093884496544902398014)) (node (node (lf 10256777027746147745798) (lf 138550545711156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362575917) (lf 8559964864919107715080) (lf 4362575917) (lf 4362575917)) (lf 1594336947366314084) (lf 3326245)) (node (node (lf 1946361873) (lf 139651667968076) (lf 1946361873) (lf 1946361873)) (node (lf 57730333745223) (lf 9002983963562884136974) (lf 57730333745223) (lf 57730333745223)) (lf 68726792478765) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 9371720687753653223440) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468561) (lf 1130522263658627092) (lf 11745468561) (lf 11745468561)) (node (lf 7852466245) (lf 9076770962947600744504) (lf 7852466245) (lf 7852466245)) (lf 8523800631)) (node (node (lf 11745222791) (lf 9371720694350722990108) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 138005084799056) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 1153055659521900632) (lf 1827027) (lf 1827027)) (lf 141304224686305)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 74772159971336) (lf 12684992669) (lf 12684992669)) (lf 15906709733) (lf 3506485)) (node (node (lf 1315106069726666756) (lf 8855301945472603127860) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 128107668906121) (lf 8707836061681529323540) (lf 128107668906121) (lf 128107668906121)) (lf 8855504637150434525356) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 9371954907919625748556) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1107967979624726550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1974385)) (node (node (lf 11476770955) (lf 9298239956233342550032) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 1130504672680280102) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101266) (lf 8707836088069808390212) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 7986683961)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 1108015258624950299) (lf 105565532897460) (lf 105565532897460)) (lf 15101305037) (lf 3514795)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (node (lf 17248559295) (lf 1153055654153191432) (lf 17248559295) (lf 17248559295)) (lf 16040927463) (lf 3227975))) (node (node (node (lf 11074084997) (lf 9297861653864642740240) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 698136016963354636) (lf 11611185293) (lf 11611185293)) (node (lf 16040845455) (lf 972867685371740196) (lf 16040845455) (lf 16040845455)) (lf 16175177961)) (node (node (lf 112709673787531) (lf 109961363914776) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 1130533261190987832) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288921) (lf 1098997064119550022) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675347548)) (node (node (lf 99516339658901) (lf 112161863598126) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 8559919828922833928200) (lf 1548459) (lf 1548459)) (lf 6510338129) (lf 3162391)) (node (node (lf 1269907) (lf 123158187999296) (lf 1269907) (lf 1269907)) (node (lf 1468229559387750471) (lf 140746884251660) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 131957033566408) (lf 3490133))) (node (node (node (lf 2617434119) (lf 109960827043856) (lf 2617434119) (lf 2617434119)) (node (lf 11745452175) (lf 140746884603916) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192721) (lf 8707746009480191049784) (lf 62128917192721) (lf 62128917192721)) (lf 139104664576181)) (node (node (lf 7527046286980976582794) (lf 112160655638556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633159703) (lf 138003205521478) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1099008059235991632) (lf 761883) (lf 761883)) (lf 141304358887615)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 747672309632122888) (lf 4094074909) (lf 4094074909)) (lf 1925351) (lf 3260711)) (node (node (lf 6509797393) (lf 139654889193596) (lf 6509797393) (lf 6509797393)) (node (lf 57729796874309) (lf 1153003977911222292) (lf 57729796874309) (lf 57729796874309)) (lf 68726792233005) (lf 3342691))) (node (node (node (lf 9740205143287027277830) (lf 7084360451406527102992) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16174669969) (lf 1130537656821645332) (lf 16174669969) (lf 16174669969)) (node (lf 12544308438262711205956) (lf 9076861034940148318264) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 69826975031351)) (node (node (lf 1140973581) (lf 7527082315773431414812) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 1130531064315183192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1153055660595642472) (lf 1728715) (lf 1728715)) (lf 1157564759124345056)) (node (node (lf 1677910025) (lf 123158993305676) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 1107960283043250184) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3440955)) (node (node (lf 98967590576260) (lf 9298167918430513791028) (lf 98967590576260) (lf 98967590576260)) (node (lf 1044953874296242312) (lf 1153055654958497812) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1957999) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 698134917183275016) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 9076843001849941131286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722695761)) (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1130531060959739942) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101206) (lf 9076843027138708570180) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 7047159865)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 105565532881048) (lf 140753326931995) (lf 105565532881048) (lf 105565532881048)) (lf 14832738461) (lf 3227913)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1153003977374351372) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015) (lf 3391821))) (node (node (node (lf 13221601413) (lf 95667175669776) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 828747552983023628) (lf 15906218125) (lf 15906218125)) (node (lf 130856783528078) (lf 1098968476817162276) (lf 130856783528078) (lf 130856783528078)) (lf 7986913395)) (node (node (lf 95117487743109) (lf 7084324427007554584600) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025301) (lf 1130538758749208632) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 140753058463814) (lf 6510288921) (lf 6510288921)) (lf 114852565098911132447113276)) (node (node (lf 810733705035423890) (lf 138550143057966) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564843) (lf 6789068426640514777096) (lf 1564843) (lf 1564843)) (lf 141302345474265) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 112163608428616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 9076842996352382992396) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3359067))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1044920335231418382) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755344) (lf 972878680488017976) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 138554908754100)) (node (node (lf 1215980696489771014) (lf 138548935098396) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135802102669491) (lf 138004682096710) (lf 135802102669491) (lf 135802102669491)) (node (lf 679963) (lf 140753863868496) (lf 679963) (lf 679963)) (lf 9445881521099197104318)) (node (node (lf 118209782145171) (lf 112163071557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 8560117987306438590472) (lf 8389107741) (lf 8389107741)) (lf 1876069) (lf 3391789)) (node (node (lf 6510092313) (lf 9298077842039919706156) (lf 6510092313) (lf 6510092313)) (node (lf 57729259970569) (lf 9002839851673342902292) (lf 57729259970569) (lf 57729259970569)) (lf 132507057823917) (lf 3309929))) (node (node (node (lf 84122371432581) (lf 9297969740255699828752) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174817425) (lf 1107970730551590934) (lf 16174817425) (lf 16174817425)) (node (lf 12544308438262711091220) (lf 1044942872669372484) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 140204310192311)) (node (node (lf 5435957263) (lf 9298239962830412316700) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 1130538760896692312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1153055660864077932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564758318907584)) (node (node (lf 48929945346057) (lf 131955757547606) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341871) (lf 1062924286098538504) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 9371846809433940754486) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679563) (lf 747680006213517334) (lf 1679563) (lf 1679563)) (lf 16175194347) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 9298077853035035983936) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 1153022669743390742) (lf 44535388921925) (lf 44535388921925)) (lf 16175194287)) (node (node (lf 7379382255801213173892) (lf 8855337954478412857360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131954281660560) (lf 90170356006948) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151174) (lf 972885277557784644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1144050110474928310)) (node (node (lf 79724190736521) (lf 1490998) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543157) (lf 1099005862830047336) (lf 4362543157) (lf 4362543157)) (lf 6510321693) (lf 3219847)) (node (node (lf 48929945329673) (lf 139653010145376) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 9002983960264349253640) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3178821))) (node (node (node (lf 2483134469) (lf 6346364587667236257808) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 85221278613512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1153052356557783062) (lf 121509793800333) (lf 121509793800333)) (lf 132507192107241)) (node (node (lf 42334217805837) (lf 112160387203096) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 101165472202808) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 118753162035270) (lf 5973401625) (lf 5973401625)) (lf 1024123)) (node (node (lf 3556974613) (lf 131952938975276) (lf 3556974613) (lf 3556974613)) (node (lf 516147) (lf 1130538762775740532) (lf 516147) (lf 516147)) (lf 15101321431) (lf 3244301)) (node (node (lf 972861642219094152) (lf 105565330604086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125907840344261) (lf 8707691942095406694412) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960349040712) (lf 3178833))) (node (node (node (lf 1006706695) (lf 123154966773776) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 137998105182220) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 91264834388006) (lf 44535388905489) (lf 44535388905489)) (lf 16577880243)) (node (node (lf 95118293049477) (lf 1277980) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1130531062973005892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 1044953867785797712) (lf 123159866687688) (lf 123159866687688)) (lf 9335178535360133824700)) (node (node (lf 47832447000599) (lf 112162266251316) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056363) (lf 1153002877594271752) (lf 2056363) (lf 2056363)) (lf 140752589668568) (lf 3195173)) (node (node (lf 990895282651873428) (lf 123158993305676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852103) (lf 1153003977508569102) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930667) (lf 3408225))) (node (node (node (lf 747680011046158471) (lf 8264916043329066860560) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403384938639) (lf 1130511268542185492) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 140749837041720) (lf 14430134419) (lf 14430134419)) (lf 7986896983)) (node (node (lf 9731956871) (lf 112160655638556) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 127553751547984) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 9003074076237361938520) (lf 1810635) (lf 1810635)) (lf 141304358904033)) (node (node (lf 7896026202252887867526) (lf 139650862661696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 8560172030501967134728) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3457327)) (node (node (lf 1351717) (lf 9371810776238875213870) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1044916484390305812) (lf 128107668906181) (lf 128107668906181)) (lf 139104127393965) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 126456052375686) (lf 9372081002112122585152) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928820162573) (lf 1107967979624644630) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023)) (node (node (lf 900803498022609028) (lf 9371864802941729341456) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282405043) (lf 1130537657895387172) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1107993268392165444) (lf 135804653084887) (lf 135804653084887)) (lf 7986913337)) (node (node (lf 79724123619464) (lf 1753174) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107974297) (lf 140754334580840) (lf 101717107974297) (lf 101717107974297)) (lf 8389369933) (lf 3416479)) (node (node (lf 48932092846089) (lf 105564659515436) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441187619047702584) (lf 1153049057083326472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798663) (lf 3342661))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 1130531058946473992) (lf 15906218155) (lf 15906218155)) (node (lf 1062962225558880396) (lf 828752496758816804) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194345)) (node (node (lf 81000834017453136398098436) (lf 138548666662936) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702591025331) (lf 138001057972280) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401625) (lf 135247849717830) (lf 5973401625) (lf 5973401625)) (lf 2056435)) (node (node (lf 99516071190675) (lf 100067235512366) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558540946620442) (lf 6789032397843495747592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17114587351) (lf 3195157)) (node (node (lf 237595) (lf 131953610063926) (lf 237595) (lf 237595)) (node (lf 1026932878649892996) (lf 1044912086343876620) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1080992019110461640) (lf 3391829))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 1130537656284774412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192777) (lf 882806687403638840) (lf 62128917192777) (lf 62128917192777)) (lf 8389566517)) (node (node (lf 6346382602072256233604) (lf 100066027552796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339772698647) (lf 1130538759554515012) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1099005860212703312) (lf 778333) (lf 778333)) (lf 14093884496544365527102)) (node (node (lf 84023517546404981246148614) (lf 139650057355316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 9076473698983914684424) (lf 4362575901) (lf 4362575901)) (lf 1892581) (lf 3162407)) (node (node (lf 4362313753) (lf 139652339056726) (lf 4362313753) (lf 4362313753)) (node (lf 48933166964745) (lf 1153040261392826382) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 6715398548333900709904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174669997) (lf 1044920335634071572) (lf 16174669997) (lf 16174669997)) (node (lf 5973254165) (lf 8707908139066776682552) (lf 5973254165) (lf 5973254165)) (lf 7986667575)) (node (node (lf 783705509597364358) (lf 6715398554930970476572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505322663) (lf 135250333057104) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 1153056759033544792) (lf 1827019) (lf 1827019)) (lf 141304224686273)) (node (node (lf 1677910037) (lf 138551887888456) (lf 1677910037) (lf 1677910037)) (node (lf 16980091053) (lf 972852292208869384) (lf 16980091053) (lf 16980091053)) (lf 16443580645) (lf 3522869)) (node (node (lf 1315106070263537668) (lf 9298023803242437673012) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 127557845983428) (lf 9002983966861419020308) (lf 127557845983428) (lf 127557845983428)) (lf 9298240007368015970476) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 9372026971011221946454) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 140747555340310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856946281)) (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1130511269750145062) (lf 16308953267) (lf 16308953267)) (node (lf 999917878962176150) (lf 9002983993249698086980) (lf 999917878962176150) (lf 999917878962176150)) (lf 7852597337)) (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (node (lf 864792845495992472) (lf 1108015261108060268) (lf 864792845495992472) (lf 864792845495992472)) (lf 16980386013) (lf 3547567)) (node (node (lf 101715094462601) (lf 138550008840236) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559225) (lf 1152999579327774732) (lf 12953559225) (lf 12953559225)) (lf 16577798375) (lf 3260743))) (node (node (node (lf 13221568645) (lf 9371648630159615164432) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 698139315498287116) (lf 15906218149) (lf 15906218149)) (node (lf 15973728458) (lf 1044925280483409956) (lf 15973728458) (lf 15973728458)) (lf 17248952557)) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859493557) (lf 1130534360702631992) (lf 134702859493557) (lf 134702859493557)) (node (lf 729161) (lf 1062977062656868422) (lf 729161) (lf 729161)) (lf 14020088513050675347516)) (node (node (lf 99516071190661) (lf 117659421818926) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 8707493781512778776584) (lf 1548443) (lf 1548443)) (lf 6510288977) (lf 3277079)) (node (node (lf 1269899) (lf 131954281152576) (lf 1269899) (lf 1269899)) (node (lf 1468220762355195910) (lf 9002983962463372509196) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1925227) (lf 3539285))) (node (node (node (lf 4764917767) (lf 112159850332176) (lf 4764917767) (lf 4764917767)) (node (lf 16040452267) (lf 140754333827084) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078755400) (lf 101160439038008) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 139104664461493)) (node (node (lf 7527046286980775231620) (lf 117658213859356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93694038668630720082395158) (lf 127553751547974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 1108015258624950352) (lf 778323) (lf 778323)) (lf 140204310388927)) (node (node (lf 100615582834823) (lf 131953610063926) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107765) (lf 7231952413996934955016) (lf 8389107765) (lf 8389107765)) (lf 1990887) (lf 3309863)) (node (node (lf 6510092317) (lf 7084360466799689891884) (lf 6510092317) (lf 6510092317)) (node (lf 44535120437257) (lf 738671708118220820) (lf 44535120437257) (lf 44535120437257)) (lf 110016382146554406048989228) (lf 3178857))) (node (node (node (lf 9740205143287027277828) (lf 7379508356586416799760) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12953428113) (lf 828747553654112278) (lf 12953428113) (lf 12953428113)) (node (lf 12544200349672228290580) (lf 9076897063737167347768) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 140204310421719)) (node (node (lf 44531361898509) (lf 9297969746852769595420) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 1062968266563715099) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1153056760107286632) (lf 2056403) (lf 2056403)) (lf 1157564759124345024)) (node (node (lf 3825410071) (lf 131955086458956) (lf 3825410071) (lf 3825410071)) (node (lf 8523358271) (lf 140746615734280) (lf 8523358271) (lf 8523358271)) (lf 15906676933) (lf 3522875)) (node (node (lf 125356406571173) (lf 7896071254737473241142) (lf 125356406571173) (lf 125356406571173)) (node (lf 127557845983368) (lf 738672807629848598) (lf 127557845983368) (lf 127557845983368)) (lf 69826572574767) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1130484879457419272) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1153049058022850582) (lf 130305886871749) (lf 130305886871749)) (lf 1657386792662171752)) (node (node (lf 24740152582155) (lf 95667712540696) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 1130537658029604902) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 1153049061109858372) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1693418338862825560)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 140754334613612) (lf 516157) (lf 516157)) (lf 16980353181) (lf 3260681)) (node (node (lf 119307280490633) (lf 105565196386356) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 738667310071709708) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3440973))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 1130504670935449612) (lf 103915460010125) (lf 103915460010125)) (node (lf 15973728398) (lf 1107975676206120996) (lf 15973728398) (lf 15973728398)) (lf 16577896691)) (node (node (lf 112709673787525) (lf 7379508360984463310872) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 140754334187576) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 1108015258624950342) (lf 123709622509769) (lf 123709622509769)) (lf 141304224719085)) (node (node (lf 810731505810817156) (lf 139649654702126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056383) (lf 7231790284410349322248) (lf 2056383) (lf 2056383)) (lf 1153045214564942040) (lf 3522845)) (node (node (lf 103914386137229) (lf 117661166649416) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 9076861010750892507148) (lf 44535120453701) (lf 44535120453701)) (lf 16040943787) (lf 3391835))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 140754333843470) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473473078722576) (lf 1044936275599687736) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 134706416615604)) (node (node (lf 9961448974183116652550) (lf 139648446742556) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015777091751) (lf 138005084799046) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 140753998102608) (lf 614427) (lf 614427)) (lf 9408965512754617893054)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 8707691939896383438856) (lf 12953559221) (lf 12953559221)) (lf 7315726437) (lf 3440941)) (node (node (lf 6510092305) (lf 9371864818334892130348) (lf 6510092305) (lf 6510092305)) (node (lf 57730333810761) (lf 882786895523250196) (lf 57730333810761) (lf 57730333810761)) (lf 139104396091597) (lf 3342697))) (node (node (node (lf 110510650499205) (lf 9371765723749927010320) (lf 110510650499205) (lf 110510650499205)) (node (lf 105564794618000) (lf 1130538756467507222) (lf 105564794618000) (lf 105564794618000)) (node (lf 1761367) (lf 1062957271447289924) (lf 1761367) (lf 1761367)) (lf 1144050111280365782)) (node (node (lf 1140957193) (lf 9372080982320913285148) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 140751984590875) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1153056760375722092) (lf 1810525) (lf 1810525)) (lf 1157563658807279808)) (node (node (lf 1677893641) (lf 138552827412566) (lf 1677893641) (lf 1677893641)) (node (lf 12953575607) (lf 1098953083654373384) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 3440961)) (node (node (lf 1368103) (lf 8855401025763917086774) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 9076545764274534137878) (lf 1925323) (lf 1925323)) (lf 140203907735783) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p24921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298602c83ba94bb00dc1d94a5b851e0d22528c10501fe2eba524c0fd16752916347868d18d128f6020813a947716742ad4a358406289e68a8718943b0474246846a93a314a421c48138e321c0e38187fb8f220ee23f6c6510c9a21f23a3c0710e8e1ec6401871a8e4f169c1008d150fad1c466cc87a68e130ee403887078f22200438c45a3902620543d6445d87c60f24512442595720a8453a441f8c9a29d211dc47503e3202c0f5c7fd0f6103d61f480370761032e3a78791040619bc1dd40af8c5215d435f85e90bd6101410e80cb085202bc11d86ad0da61b446c581b7084a16942d1841f0a66198414e80f5148a117415d8a3b03d61d1c38387a908b203c407e8105146a1c2450e40f58b4a1c443498237036e07c4078810301ea03fc52d8a270e13097c02d80ee83e30a7410e81f10e0e1ea422c8709150d1c462d2821d15de040c11b81f10e0e1ea422c441f815e15d431486bf0bd217ac0658429083e08ec36986d10daa1ab46c584250b420cdc1a181b7036a341437f8661073608dc13b82c100820ec409d801900f610e41fb806300c2130c17a845d0e222bbc55d8aa114fa040c16788528e231a4c5568aa714ee040c393445d94a21a4c51e4425884a10a468286bf0aea19842ba862908ba13ac524445d8d7e15d431485c508ba15d4314823709d62a3222ec367068606d42fa81e70c3e1fb438887fb08ba1bfc1cd8277058213ac0208b0b15ce2acc1d8813b0d2a040c57984c3032a2b5c53d8727890a216222ec64b0a82128435282ff058201041d884c5027508ee37b89d10de902be2ba86290d7e17a40658425085217ac10e8405047614cc4e886f70d5a1b4c3688d8b0a8206d40db86610cb2155c11b86111b220a1c078872714922a34573802708ba1ea43838725015e02b40dd809114de29740208a3781ce0062393c29d03e21c1c3d4845d148a2bbc54386930e13009c6d38aad0e920af43848a690e4e06ec05741f1853a1d1c5308a5114761a4c2b28a3d03e20af40158a3694c31d1c392829d1b4e2a443498a83057a29840dd8025015d369e013856503e136461f385aa93a31bac32c855704d6184a11dcd050c5208ea275c5950b5908ee35f86ff04ee23a44e881d510b9032e2ba86290d7e17a42f580cb0d5a1b546c884eb047608bc1a48da58c8619626d1c375071d368640586a11b3f1c443fd4d9d8a0a1ad26cdc7451b3320043c844eb89d613ec216470d8e1a1e3a6cbc0070159364e16889a88d6f1a9c35b4d918aea18a435f823d0bd51ad635386b488471a9c1ab86b68197364431485750d7e17ac2f486f50a7614f421181b5036e13ec21680cb0cb2155c309801901da10e2211c6bf0c521bd429e853b1ab215d421186590c831abc3204d918c5215d435f85e91b261bd428a8d909b2715d431486bf0bd217ac6c984eb09f608f42164d938c5215d435f85eb047a1b5435685750c521afc2f485eb1b26190c6ab85150dfe0d8411783489b2b158c1ea83a49b271afc6c6c5750cb1362e35f85750c52107c2128d8d1b221b4c6c54d918dea363e29485409b1b1afc3148d8d0a761b4c37a4d8d8aea107c2128d8b8cb2190632084fc81b30a842b2802b03dd035606a800f01b13626356852f0cfa1b6a6c3c6a90cd61b2a6c1c35b0baa1aea362c6ad070614ac37586db0b360d9428b86c509a716ec0a1441d8a56360a20bc41709a610726c2c501096214e2686c50f0b9e34326c1c6ad0dd636061c186dc9aff076c0ea88969afb146c3624d7b87fe1ac429886090dba0cf42e141438d561b0c362863f0aea156a09ec13d0022050a6bcc0350afa35de15d81fa811f023c006808c9aeb01041d64d739a0e1f126b8c3890dbd35be2b883aa9adb15940f6473385ca083a385c74b02561c2c3994d6b8b3208326b4c2970691359e14782f49acb010409f4d63822a059a36fc6ad0dbd35862bb842507651cbe401872e9abf15fc02183ae9abb200c3a34d5b8c7e1a123a6c11706910966386874c813706dc04d425384b2094c1a44d598a2a355e1fe842c9aab005c0b54d538b3e083a39ec5190e7935462ac865a9a8706cc6a14d4f8d5a14c430886dc9a9b1fd43934d4183663502398c7e50e611f863fa87e08edf18fc32c47178e2e1dba6a5c51706d6352635586c49a8f200c3c4475d90121d726a2cd090f8d1eee3e787ba8f731c443dc4d3b836634ea6a1c51d1a830d8c0e44d058a3a341269fc76b0ffa1cea69dc51f1a7534f63c488030fb134ee1b881c89a73193c1ab86b88fdf1fbc31048078ed61ff440545b58a9e1a022d9c5b30a9e16d2387c8070ba21c3c69bc7eb0c491fbe40988150fd11c4e38987ee9a4f0d646934d359a0e2012697c3551a5d34ce1a082689a631aac1b785e70d8d34663538d189a5f1a9c289864f0d711ce640487389a5b34841c7476990121da2695c4a508c611e2685cd0b0c4934a62e882249a4f144c2e886ba9a4b084c1b383489a471a9c183864f071e1adc690cd090ef9347e1b48d1d826a071a68dc1c9038a0da409f4d198a261ae268bc57b07613456400874e9a27207c1c787838e2e1e0a3e8c7030fa21532688c6cf10361d9e3f887669a1f045400c4d0d8c421aec685c7eb1a1320244034d07902a204a3bdc813102a1dea682c1b3019a1cf61b681c88e2b1c5439e41c78366071a681c3ff086d) (q (ReplayFast.packedGroup 6 0x13472e8c2d1c0601cc0c48c2f14de1e643e187571c2e0b3471d4e6185aa374472fce171bdf37bc3cc4e5d9ad6096c72dc0f9179139662b68e46885310a41d74e279c4e30ca729c427084213f2713ce53185a012c2c98e27186a380c0c58073000a377c5fb8483029938be039801f17ad389e7298c2d00963834701807302da06240bf8175185e2f5c5fb8e2f1c4d395e2c982cd05d2385c5fb875909061de43cd83ba9cab11cc61e4e539866165c026820f059a0b9c1788c2f17ee05ec7298073000a383461a8483029e1cdc3f28797188d394e02687230ef21e6c623cc471ca330ec727c58b0771393612a822f0132086a725c5171b1d392632183489c8f18d42d64e4585d60bbc1a44e43831601d2720c17d0b1e29da71fc8030fa6153271ec7990bf21f0c3f34e3b82da37ca71cc2bd0cbd38de31c8c4094ef013424183bb0f221e5c40087e50e321cdc53b4df39be60c6a71ac789100638c2719c2bd02fe2f5a718c79314dd38be174817517ed38b6701806e94ef01bc002814e8b2315b42d640778096164453b407580ea000403b4e2b85ce083a6b1c1931ac538a66ee85e89c4f124c6b14e258c7e388e35f86589c43371c61e4e1f8ae216c2708c5710761383e6188dff88da30f23d8c7b10f111c8661b8c331bfe30dc0268e0d00e21c843e187571c220b3470b8c2d0b321c8c3bc879b1c1e2fdc6e88c3f1c3e162c61d8c410da218b42d68553076e11fc33f4e1f986e38343844e0b8082382a707c04d1c1a01c439087c30eae38441668e17185a383c61f858f0e11381e2a6862d1c0d38762cc8e1b8c7216b270bc593040538460268e0d00e21c8c3bc879b1c22385a70cc5990e65385e5378c2c9c2b38446164e138da23102708c599041d383e2cc82f1041d383600d8023186215c4705c3e7076128d60bd82cf146a01d26ffcc33009a30d46ff8c2f1c1630b42cc8733041e2fdc173817d187e01d43838dce9c1730d47058c329bff01340c786950d3601d46208c3f187a1c8c39085970c7e1de43e1879b0eae38346168e0f05e237fc5fb4e0f8d0a2ab423f8c3b0b160eea706c59304060eec166847f0d09382e026818b1c0938263cc8def0401381e2dc8c3a9c0b01d4701c7231c031de43cd8a6e9bff120c1db4dcf8b1e12041dd4c4784ba35aa3aac0f10eaa311c1de8dc116a630cc1e68c351bb237fa6e0c3d11865311e3aa80451b822d4c02e805f00b630cc5fb8c2d188e2f240788dcf186a37641f48dff987a1a646178dfd8346023a6e0cc39008a03e45e4806300c230b46238c3317ee1fec40087d70b4e185430b8c3b188212746e04dcf89060eec3cc87c30eae1f7410085a7049a185461d8dc118811d5661c804518621d545a9802307ba03e45e4806300c230b46238c3317ee379c0ba8dce847308e411683489bef356c61e4db1849a30ea3aacc3101e201145448a8700ba017c6198c4717ee30b41e18db1000a00b40148bd7173e1d54617819d1bee30f43458c3f18820e6c18e831b056a0ab416682e3069208b413f82451bf7081424ec49d0eb137e63bc879a9bef003400a8df5857a04fa3aac177059e052c3aa82029b6330c4619805f185a01745fb8c47187201146d84df3873631026f8c6830d0a166c20e4def8f861d5a6f6c16d0346067461a8bd7090637ae089814c9bd313bc2154703874a1c0c3c34db1878636c46f3c3c30b4e185430b8c3b188237043a8875910061de43e987890f360e941dd8dd10b9211fc61f854d0b361b4431d867e9b83080c6e08201059a30fc122859b0da22ab46f2c5590c25378e11e80d3080a10a461880230749124600680130abe30e42b1823d186210a4069448d8922123427e4de19b321f5a6efc01f17ae04546e9801b01f22f240498018837f08e40df80ce9bbb156432c449d8ef21e6c1dc449b893613b424e4009801203726edcdd11b7e053a6ecc57b01e9375e024814f000a01ca6e0c2d51b81375634e8697185e0af461e4dd3804200745cf414d877605346dfcdbf0f2d37462c784850775373e3ee80731b9b1f0c3904dcb83320bee02e808a85f30be419d82fa9b9300c40838c6c9b8f15bc2d84dc58fea1cb26e1c011001a05826e0c58900aa080a0b8c11302e20b3c101814f0eab1d546dfc7e50e6d0b2e1f6808e858f0b2c19982c69b7b14b424a4dbb8a5215126dcc5310c061b626a7c3891a9d05a601880850026034a0b2c169002a0592330c03b03e919761fe84388be719842a9865c8bdf17cc2a885ee9b6f145c37685449b6b1a9c28780a51b0617541128db3901a1d863f887608ecb1e143b24db18fae20043c88a6e819f024c0674daf870a0bca6d6c11502c536ae2a78da98aa2184a688c2510d5234426d3c7790fbd362e38187d6988f161c2c48c4699d7045409f4c77812603ba636c09301a51a1e35686ab0df11a0e34185570d0d31a621483b2967722b40ed898295e714546c74aef91b607344564ae789c62aca55dc5290a822ace2738436954f14541d945499afe2a9a2a3c54909c6151a40fc5191b1d1dde40f832f0f0a1dda556c59b0da21a02553c8ab039a2362550caa1154e077c4524aa791562a860ed81d912c12a46340867f05e2125a546c1b303912a0e10a801894f71b4437e4709809a1c2253bc2d1040529be2c983b894d329a434c869718d929a663b869d19d5) (ReplayFast.packedGroup 6 0x383473741e38b2e356c3428c3d0aa616c41f384731861027e5a98009008a0194031809f00ca2fdc2eb8c3500c62f2400485991866011407c848302fa2a2454381e30b1e000c5eb85f906320c6c10582ad056a0e04122834904c630ec7138e4e8bf30b341738e41187d175e0328bf702ea00247068063179201945fb85991866011407c81e395122a1c03787230ef21e6c6e88e4f187e30ec17383190636082c1af838104c60d24156829317ae1a1423f858e813f2f245fb859916a630cc0f18e6301f22fdc5a98bc903c630d40b6809e8b1f007c2eb806e83c705b42cc8e0d01f201bc39185d70ef211fc242879b187e393c1738c3b0d0a1a0c10585530c0a16b2004cc330012017c6168593185e01745fb80451cf900266198b530012078c61a8e1b185d078e617804503c601946168e0d031239ba0f1ce0d185e01145fb858f03c630b22c7c17b0e01078e6178bf702f63834022800d002a018c5e480f900de1c8c38e858f0ef21fd43cd87431ba2393c09d8c3f187606e40f081e3071a14cc620862f14f5163e2cc80450e461de43cd8dd1187e163c1f38c310bae11fc390454b8a960ee22ebc7230ef21e6c1db458f8b32371c088400998660114004806500c230b45a98bc902da03e4702400996a630cc5fb85d70011038624282d31bb5002661980090355027e30a858f09061664723862f187230ec2c585b914ee0eec166879904161f0c2fc4009808a30bc5a98bf7013e30b40318bc90b3205b4706806f0e322004395873501c2018c5e48045059a00240a540e184160914070472197ae39542b7863f0cbe1964342828f06d60b022ebc1ab02da30bc0228e0d0bae30b4380c073144e02322ebc0631cb5163e2b8856f1c1d027e2c98a34811b0b3c70b407f80fe03c43908b53186e027c165808d010a30d41f580330e01027e61b872116a601fc04f80f102da065c0d185d701120fac2c745d78e422d4c61b807f013e065c0d1816d01e200dc2c7c7331861027e0788c2f013e3a04046409f9866027c1f683eb0bae06442c747019bf230c22ebcc2f1866027c5fb85d707da30d424180570e0230b42c98e1c8e0330bc5fb8c33186a166410682451c79175e16682cf1c29027e617809f17ee066473d446d80b211b470b409f81e202240198bd7022600c45cf80371862006c02b85b30c2a18d43178c39187610442b385b9074a1e343c387c310021f8c38085d7013e002a45fc19101152156019808488db38043ac411197ae30bc61e82c7054a22fa03fcc330e422d4c61b8855022205b46ff8bf7188e0fb41f58c35186201fc042803303062f5a03fc16d00fe060c5eb811508da37d461e4c479bfe2fdc0b6808b00662f5c62381831869311e70c8c2d0116164c02c8c4707761e643e187571cd20b346e14e6980b2385a703c5931cbe39a26ffcdff07da05e461a4dff82da022c019847182de2f5a088cc370e422d4c42a8c3308e20fb41f58c351862044439981971c0d1cce61a872116a630cc5fb87330b2637fc703c085006637e26ffc0571bd91cce6198c3517ee120c02b8c370e422d4c61687330b32083c0ce82cd05ce2f5c61f81131bb5044661b872116a630cc42a847107d630c41f68c350222386461685931cbe30ec2ca862f0b5a15bc6ff4df988de2f5a088cc370e422d4c619885508e20fac618807f01060fb461a8bf700ae120c399859307761e5c3f2873708da30f42378bd7057a0c64166814f022204fa399cc33186a2fdc2418c37185a166410782e70e6522662c982cd05d2081461f87591bf2373a399c49b115111c62388089011a00dc01981a30b1f30c47038bd688e311c45fb8197011600dc0198031113111c62c78c2d0b2601643998471011600dc019889998622f5c44c8e0788de30d244ccbd7173e2a1c0dd8899038a146426644718346067403e8c3517ae11c42378c3d186215bc1d84733806237b4045458f8b661664399820f0b62371c5fb82e70aba15b461e8057187e30e431e858f1ba21e4c40187d31c0e310242acc2f10aa39e40b6808b006606045eb4e7987da063461a4c4788fe132a42acc2f10aa157472e83ed07d630d46188567188e30e272fc059021a042c5cf8bc9012209341dc8e2781be37143ca4c478d2a310461f8633116921566178c4717ee3a0442a4e218ade22d62cb85ac90ab388442a807d1169311e6178c3300ae311c61685931cf9387672f83ba988f30cc02b8e79173e30bc70e8e27186200a42cc85b10ada30e420883a50f0e20043c88c469cf339e46194e318f12200c02c8e309c7b120c02b869b187a31042b785ad0c2a18cc3168c391876162c2dc8e3d077539e60188c2f1cf239fc5fb8e211d030fb473dcc351c371a5434d8c3f188230f42cb856f1c3538866e58e7b186a30fc34d85971c4139fe616859300b230bc73ec2cf1c2e1d643bc879b0776120c61a83ed121539ee6e58695186939e64858e1d87da30d434d8c41187a15bc70e4e278b320fac70f4721986e389c3904e77859e080a73ac4f5092910a601e84289ce70ad418e47e789260ba40b245f98fce09142fc4e71856a0ab41a44e6f9c0601ca736c3fd087939ae2dc85d69cd318bc61d4e6785ba0b8c11c4e6584e631da731c5ad0b6615c41f84e5d9c6e16ca713ce27186538ee12d8d6a9c4f01347138c3f1cba30b47308bf71bbe))) (q (ReplayFast.packedGroup 6 0xd2413081e28223161c6c540e1892230bc0048c33000a03841e18c311bb2163a070cc2f001230cc2c3800501c22fdc0cc81111862158c2478c2d0d2630fc6c585a7093a080c16680090d3230f431f8c4109261f9c556854f1876185c7118c38891f00140708bf700120174617814b091d17e6086823902d1052e1788d52822300146ec83e9022103866178bd71866001408980e1187e17e4616805f1866167c107820d059a1d543cb87e50e6e052a380cde10b4d17e60048587000a39840468699187e1d6461e87791bb21f7c6188563005a379c61c87e31881172617281648b6f0ff421b42d9841e083416c8252800b2d4c0048dc10009122e3e3818790121eba0bec6170b4d00162db817d08fe001461a8b53001230cc2c3804d07761e4440087190d2e30f40c38bd700121a4461f848b1862008c25d807282fb16dc0028c3516a600243488697187e30f4620863f0b9230b42c4804b02fa2fdc1748aad187630cc1778bc900c2358c5eb8813030d05f60048691187e1a5c61e85c9185a012c0be85f9030e01cc5eb8023091630c22fcc0090b9230b42c487230ef21e6c3808c328b93167c1738d5a8b6f0014248c5f918690b2e6f2867e819700242b183a50a9a169c20285b70c2a172461c8575059502362c48e76800b2d4c619804d011a00242c380cb08fe0eec3c888010e321cd43cc87c30eae1e4c4018789000a124c2488c3f0d1630f4620839b0ee630b410182cd1c660c5a002cbf716a630cc065847f02ea00123c6c5bd1c990016004858716a601341dd879110021c64039800502991cd60b681a11c5d06fe1b58348819730cc046873517ee066c0df8c3f16a6013400485870b421a2c6208c3d07361dcc61680cb10021c643c3849102fe2f5c15e8115099635941f9477385ca0c6a39ac1bf187e30cc0468b53009a3744242879110021c640ba8073116e007c0d08bd6837f30cc0df819301191c861cd831a85df393c1268e08837f30cc5fb8b5302ea1e340468b53009a00242c38a8900ea01cc078801b0046007c6e98c3117ae068424584c9187a1584620839b0a7a03e45e487fb037e024c40087870fae378c2d38c390d8e185430b86f70da230ea046cb53009a1dcc6178b53031230bc1778c2d011a2fdc5a9804d1c6a12465a9804d0e4201d4039800d0922374a046cb53009a00242c3849d01190bbe6178009091e00242c38b53009a0bbc23f83bb0f2e1f9439b879110021c643c988030f1230bc249859f17ee05ec6eb807500e60b3400d8dd30922083a177cc2f16a601341778a7717ed0bbe6178b53001205ec2478c2f16a6013439a87790e4601d403980f10046374c618859f00122a2454386990fce30f462082ef05d618fc2bd8659047219fc37286e1051129ee368867e94ef019439a87790e460624390489981e601c2390c04d0e411d5612e8e50892303c45a98009002612446f187548fcf002434c8df68fc715d4712478d96a601343b9c7230ef21cd63cd80090e67161c1dc45f98bf200220c3c01f030e01ca395c0eb00311c8603a8ddf00e51c0624183ba8bf31a7461745d78336132a2c7c6991879123e3498c3e891718fc21fc57b1c7110ee2cf8e2a85bb05fc03942cb8d7e17a215ac7231b4e169a156c6111ae1053e0898173029d05460ce815082e301540b842558c5e16ba102c3fd09f9078e21d84ef087d064e0cd87e6801300241de8e5d186d05e60cf81518066022a07fc5711c15033e01e83b080ff1b9c033c52b0a89011640a8773065d002603f8045186e30cc004806700ba017c5fb8c2d0b2637b40678c3509060eec3cb87e50e6e05e40a882cd1be5033e1f682cb0b6603c4703409f81ea30c2033cc3700fe00245a9809f185a30cc0c98067019e0184022800d002a05fc5eb80ff1be507062aa85ac81ff0b3417082db01fe0c3409f40ff8b2637ec5e48a89150e09141268c3b0c5e0a1c1408239021d033e03380611792064c04f8c2d16a6002402280cf01f203fc3c888010e3230d45a98c3300de008c618857118820e6c31c831b09d636c444c40ff986a30cc6e78e4f187e30ec2cb862f1cc5033e6198e0d1c0603e4037406796a62fdc0ba809f17ee30cc6168593001201140338c3509060eec3cc87c30eae17e46198593186a2d4c53b82d5056a30fa033c09f17ee30cc6168593001201142c780f100ce30fc6e882d50f321f0c3ab85d680cf2d4c2c780ff173e03c404f806717ee064c6198c2d0b260024022800d002a2a2454380cf08fe123c24583bb0f321f0c3ab8deb17ae04ec09f81c1055a13f40f1831b072208e41fe8c6c83c70b34733830d040a091413f40cf8b2e064c004800d00262a2454380cf037e078c17182dd1cce0d24076827f0506086c1cd86350ab235ec33f41e380260c6418d8685055a0e442ac82390692095410d40cf95122a1c5eb81e31cce033c636851d038e0e5c1b4831c8b1f2d4c706809f186630b40228e2c84c718fc33f419382da30cc5a98009008a098c030819b02b2055c0c98bc9186a2f5c07c801f00de1c8c3bc879b1b9e393c61f8c3b1c261a0a131cc33013e30b42c98b53001201145fb8263186a120c1dd87990f861d5c2c785f981e20ad461f82d50baf08146208245073618e4143458f96a630cc2c98c3509060eec3c888010e3205b403a42b58b2e38dc731426382da) (q (ReplayFast.packedGroup 6 0xa4206845b0f521e9c6a38d990a952f2614782c0973f167c1064b53823e0062556c5550bd12a462df8a89812a086a3bcc05f0ef12a1e2ca856d0c4e16b253dc40b1b2929de31784ea8f6b01743da4a6f870e0d22522c39b0c620a1a45bc517041d20b6214885a902b015404647b58f6a0212409c4bd095220b2404c3b90c361c02401cd9907691e6601487989003014c1da87fd8122053a3fdc33105f91fd601b8571075d1fc630381e28fcf13bc2a247e58a9e03d23f1c5970b611f7e1b181c688db0b3c23647d58c5a16aa3e9c05f01111f3e2cb82628f9b0a5408f47c389de15023bac05f0ee91f062bb863a8f7f18e42d947bd881a0e922a5c54b0749058e02e81628f6b00440b147af9a7a1e8a3d0c7a107691eae2c482008f47158c2d347a18e22117a3cecdef1cd11e662068d948f2f13b427a84388f2302c400c478d8a320da454647898a3207123c2c62d0b651de60f1877584ba1dce2ce820c8ee314a432e476b8ada16aa214cd8f0a5210a23acc59f1521053602b814c8eab1a9c686474f8366346a165c59b05950bbe2c582ee8e870d6c6da40af8b7602ba39fc35b1a51038602d80e08e7b06846fa42558b2a095239bc68b14891cd63538d828d8b1b1420e472d8a4a361a394c5711b211af635386bc837b06bc0de46cd8d521b32365c6a90d951c963538d268e471a9c69c46b98d4e1ae235dc6a70d751b3e35486ce8e431e1439f45c38f9e170a386c7cf0f991c0e3e787b48dbb1f3c3d146db8f861e6236cc7f10f411b1e3fe876a899b202426646c390121e72270c81509c11b0640a87708c931fd43d545f98fea1d0a2e4c8030e4915363ea854c89c31ef427045c38f821382266c7bf09c10cbe3ba832e893b014c72744718d5a36e21dac05914dd0e663558d7c87271ab46c0431983661cf208fc1b5023d0b8e357864885c31ab436c42db8d5a1b6a15bc6ad0db9070e0d981c2838b06cc0e241cb8366072a157c6b10b850ab635586c2841f1aac36041c98d561b1a0c9c35d1a31054629882ac8297019470c40cb80c638ea005c3871b11002628d8d30800b083c619800b00b230b40298bc9000a054402e81930012021407180e90412057400c4009801207241de8c330b0e064c23f83b50f321f0c3ee800b00b230b4002815100ba052c61f868b187a1e4c40187890fa6000401b803118622e7c2b183a50822032a0c9c20f1866002c02c8c2d02a2059417281928393083c619800b00b230b4002815100ba072461782e51b86022a107cc33001601646168151000a065c0c9c1c9185d05f602f825b0419059e273843c82a3002c5fb8057186503860858084813f042c6fe400b800a0024619815100160f341e18c35092230c2005c15101c205b400482e3185e002c61a8691187e3104174872080170b8c617815101c205b40048c330b0e00145448a87013e05f45eb8491186200b40c98c3f0d16083c6208c3d185a0e6c18d831d05c20b6c15b8349001603c4086810b1cbe2e7c5e48c3b0376024431882570b7e0a04057821d187202a42fc87290e1a0e92005c2e3185e0024070816d02a2064c61f868b187a0014620839b063a0adc18d82db05c205f45eb8491186200b404f805d18662a2454380850eaa059c018863117922e7c61d8e4f01221e4c401800a84c316ec2f4420f82a20b8c617800500121a2c61e8c4100ba03840b68a89150e0b9418d83190412083c1c98399055e167413042e382a203840048c330b0e0c140e48c2d093a385a0e4c0090d3a1cd461a415181c22fdc0a8847082cf03840b680091866161c5448a8706921e3461c85f90e050546070816d186600140048a8700660b8c61a8167077a0f0c6188dd9187a0eb426686990a2a30bc6208dfd02a21d3c0868015039204ea171c0090d3a3754617858f1881059e002803317ee03840b680091866161c5448a870b9230b40b38c2f1cc230fc620839b0e9e0c6c18e828f05c60d2439180f11cbe30ec2cd86310da216fc12b86128e4700145448a87010a1d5402d863103c51726002803301c205b402f85c90f2a02143fa80f1021a042c39687228b9330cc39b85c9185d1c16271842989ce10e2091c5770851002e01687050246002a3aac2871a4a0a223a7c3991ce51726002843b187e03840b680091866161c1dd8dd108fe17245fb40e19866001400480e10e9e30d41e6869d0d2230bc61f8c41033a10ec6168e570e4110ee02f843a8e9f0384002819f1135185e3bc87588b1f0e6c18e417d800a067c019800900ba04546fa8c3d0d1630fc17484931ac5059e04f80090b0e1a643498c3d187e310431f87e31872059c5fb808d0eb21de43cd87df0776169c23f86170b1e30ea0b3c09f000a067c004858700ba045424981670b1e200461d87d702f91cde0048693187e1a6461e863f1882161c1dd847f0b1e394239ac693187e167c24982f10fcd059e3a7879104060eec166847f02cd1c8e5e48b9f012203720a7c7950fea1cb406e409f800a00242ae8563013d03860048c330b0e00145eb80e10e460f343488c3f1882053c39081971bda2fda0a7c009079a161c16682e917ee120c0a78dbf07751c8e0708005186a068c44d463b87fa10c22fcc00515122a1c20284110bf22e7a2c7c59b14f5032e6208c39019615d435f863b0cb1124601b83e91b95123e2dd8d0284c3) (ReplayFast.packedGroup 6 0x945c9804d05ba03c41dc87090f2a006c01080230c923114650857f19ae186c38042dd804a2e4c0268cf900de33c42c28745003600f401d8039194231145f98563090600945c9804d08da373416e446d80de33c467f86150ac61d2c2368d6d185a31d23a2ccd7004a2e4c0268cf900de33c42c2861b0cc204141dc855d0ac61e5465086490e03116c20283b28cc31614404458d8ad60e940f68405043a31b22c5c0411a2d0ede0128b9307c20f5c1db8ce88ad315cc24ec2b903f50ace151856903dd0aae2b587bc80df1c2c0378bbf19f200945c98cd7197e08062c5820084ff32fc66b8201803a040438440df851e0bda046c3bd0b6501be66b8cf9004a2e4c0378c7501be312c0658bd101f6023413f8ce9031e080403a427f804a2e4c0658bd1008e166467c81851942008c03882018e32366424e8cbe830b15c41f385b081bf31d467c80251726012c2c6827f17a203ec12682010ea61d5c6e28dcd01be000c380806d07ae0f840c28ca119d203fc5f9427f99f216340848c75004a2e4c082818904fe0f2c65f427f812600945c9804b18ea28d403a8c210e32018468a8201048a03ba037c7af19ae1c2c67c8025172609fc11a8c4500420acc62580cb02962f446108cbf01f60aac03742b3804a2e4c66b870b04fe08d46228021043a33e4025858d0e8a00945c9804b00421c6c38c8d5d1a2a07a4101829d059a0c5213fc6610ef20acc13f8c4a8ef300945c9801b004207e4622427f99f216340128b9300961c045e8810904fe091410087571b9a1d1608280708cc31c2c0128b930ae61982383c5711941198662280210cc11c062c6804b01f609340388a270401198665f8cf9004a2e4c026858b0e120ee407880fb0f3609fc5e88617048a032c1008c4a85b30b6465f449999420f5c66b42df804a2e4c16cc3cb19ad01be023806e8567052c61080cb17a233e40128b93197e0aac07c8bd1004a2e4c0238cd7079601ba155c02502ea2e4a054c0a9046a07e4330854f0aa20aac16c82530026082c10d82df069101be24e870700dd02a615980a889071c041dc446f874a34f42d3446d805a0a840f744338afa07ea11fc4e3093107960aa811e82fb0f7c485417380ba0222054c23f03e9013e2ca87d4805715fc0fd402582fa00943bc8c4a804b05f45e8870b005603c466b810d177e11b4674804f17e6060c0dd8537004a02a465f4113806e0eb2054c09100a20ed43c987950f4217246e285f90c2a02a406f81e5043a09141c68280805711b4674804f17e600ac678811300ba11ba0a6c23503f1044e6108cbf009e2fcc2368ce902e6044c385859309060532015c46d19d21dcc0be8bd1009e2fcc385846d005631142198ce8805716246748051005615943a280d91ada31d410e88030fae34541008245049a0a0c67c863119fd200e2d386150f5e0a223a2c5890e8a357468a87d90402169c12286150d3a0a1c63a87af873633fa236c70b009e2fcc3d783e907da328465f8cd719e200b41da87931a8e35746ca8799080a2efc086880302d2068c0cc8c7508da3082401c21d046a35b46224801881a26f23fec03503e91ebe485870b99ae02361de808d19e21efc67f408d879232fa027ccbf009e33a40be8bd100a60234078810d19ae2efc38587af18961dd43fe849d19f11ebe0278ce9011a335c385817d17a204345df80f110011c2e1e483bf19e20ede07f8ca0811b013c674819f0066053c625808d011d053e02f8084811b013c67483ed19e205f45e880530b0e0ef41dc879b0c2e053c02e8c21011a31d4029858707721e6c30b820105de091467c8a4519fd053e0278ce9033e2152027c033009e308402e8191010a05f45e8804f184232fc029805d01e2043466b8bbf0a6e0f1c048814f18961dd467c849d0f2a371432480df08be091430d8d6b19e1053e1e38053022a064402e8593076a1e6c30b8161059a080a027ccd702fa2f44385817d17a203f40868bbf012232fc02783c70906053c1db470b8a6e03f4250882c859f021412cc00f01dd05f6085805b02fa0964650803707d2022212cc17d02160b3c00d8035006600c46228bf3177e15ac38583bd07da32fc6788cd70b0e0962385c08f1bfa05b40cc8c7518420a840dd81130e1607ba0bec10b00b633a43d78bf302fa33c4237c46f006e0fac044417d99d2042c0be8bbf100631d46178c2119ae32fc24d810309062162617c7af17e6042c02d8197010a00dc237c46f194130b61cd821d05111ebe085805b00660224042819d059e31d465083eb0d3a33c2167c10b00b603843d78cf10196312c04483ed197e33a42378bf30322308424d8483185e0bfc17c82cf13591ebe0be87af19ad2f5e02d808490071a7467443a78d3233ea0beccd717ae024c018810b00b602241de817d188a159465f85870b4e1f5c4018c4b04b603ba0bec05b0062042c04483bd19ae024c11a80d303f2153c1d3817d194230b46254c31826a0da428e81c6985f067463a4bd780b62f5a616c5890f5e30b45eb87a2985b1f5c5fbc803197d2f5e083861b19f2097c63b47af873e2efc217840d02161e3e081885684b300d40198031188a2fcc5df87990f4e1e3c30d825919f233fc06c825f0216291463a47738d3a31d2219cd790d2e33ea217c42f09ce10ca133c2670ee51e9e3d78798846308c42de8a888a97)))) (q (q (ReplayFast.packedGroup 6 0xb7c32987211022311a694c6f1055a3524023c575008e17b2693c6f11a9134962ab8de49a37143c35d40678a32019a68cc5170de236ea687c6a1084e1b32033c6eb00cd33e604e8cf89a1b14646dd4cff8a2a01fa67dc41909b214e267cc121038533c61b1839c99d3140466bc4b30a7132fe2be8579039132860618d4298eb12cc23c4c4b84220892623c5d50a1e1af2622c3711a9131062878734987f0ff42154c3d8e1a11f4205853898770c9c1544c398c0e03a421e448988c612942444c378a4e151261ac6ed1b7530ce0f58478978310045e04c2f840e36ba42ac52510a930b633583770d990b6616c84888e031c2c31084d90e021faa1d3c523074d30861b680c1038604b4099824509ce01e400c8a8317fb042c04d4bf788c6129433584790b461b323bcc36f0ef12f4628a8540817b02f45e84bf38bee1b3a5e8c0b300312f06071809a977f13bc2184b938a8e150429586f696ab13840f58407880e11d25a5c42d169315dc1d84b1b9a5a1ae238bc7170f6d2c6632986c6962f0e3c69086ba8633146418c4b158dce151a522c52b0dc6150a18cc319038e00e405b812d00311b1e1ab86c6946b05040d347798a2e1de2416c36d1059289e39087b68fff1e0c3ff47798dda1de244cc6ed0a8d215633586cc905b146412246c785521b1c404c80b0d71201e1b086e5100734ec28f823d1a911fbe0608d3a8f77194435047af8a2e36ea3d5c4e51b1d1e862608d8e8f3717dc38542038aa6080a3cac5290a851b4e28c86d28ef317846a44773901e1c3429c4731874e193440b8d091b391c6628587228e171fbc36747018d861062369c6f31b7516be320865e8aff201c15444998a16193435c44838c9a064a21fc6a1084f367c40c43b78a321f7a1dac6750d990e9e1bd866d0d990b7e1a98509014e0b7609481bc85b31eec40e42679016367c352424b8c9a339a123c80d0db21062122c0c11519080e2ac85e883ef00fc0fa41bf924e029c46d40f38baa2f0206ec57303ed02ae28c8d4081531464546405786fe0c441ce40558152015402c8057169101560548b5500aa2d2a054c049009601345fe4091832236b2046c03503f101be0308d0e804b197c32c828f037d007e10583488007000c65f401b889a16ba001ccd7003e311400d800300c6312c2c9870b004a2e4c01081050e11007e0128b9305b232fc00f806f19e1007e048808d003e2fcc15f82b919f61a5c67481a10ca222ca00fc0910036000c0318c4b004a2e4c025801e811b024400d800300c6312c0128b93009631d404682bf074d02460128b930122062463a4091804a2e4c04882b902fe2fca048c16d0f5e0c72046cbf3003f007c737406f8ae6006c16e84ea80c7018c13340478ab2197a001c025172601bc5e880470006328401187310f4201c2037c02517261264001c2df0152312c0128b9317a2011c58a8b1900de023467480ff19e2000c622802101221e6c24140918aca00842c480470e361c646ae8d151ada07bc3d58203051a0d4c123824b008a1d6c11240038152312c16f8041011a33a407f8cf10b1200945c98bd1008e15fc1d88cbf077a335c1da80fb0f2a1c246e2800301b9023616f8bd1004a2e4c0488cf119ae03ec1db808c812300945c98bd107ca03e4046c08d004a390c5c9408d811a33c404887010ee502466e687dd0e3234540378bbf05be01040548c4b004a2e4c5e8804700362c5c2c483e50f56169c122869d0d2e185463a8cfb19fe15ec21f83b30aae156421384210c261b4c320406f85be01044018cf100de345c67d80910d2e33a2048c80319e20b7c020806f1a2e33ec2b0802517262f440798091003a011c1d883ad0afe101462280ab0e36120a055c025172600742e48d5d01560acc0f781b918ea0a740d0813c80df02a4625802517262f441de877900dd200e5e88025172603cc00e82df0152312c07f8ce9197e164c1e787088fab15fc02181f88f7b00ec0fc477997ee1c6216fc2df17e51cc63cd8bd085bf00945c98bd101f20b7a2d7ce3107490b7e16f8cf10152312c2c4802517261cc42d78cbe8e0315742b28561188a1de467d44838e0201c216fc025172632fc00f8bd1008e0b7c241808d803618bc04687a18e3236640548c4b076a32fa3cdc02501f22e4a2b4c03f0ad1190e321829a8e0f109c2dfc03d075916be00f87088b3b15fc02183b285bb18b467f42b58b0e0f440108565056909fe10d8348841716fc10d40a9803609742ce8bd104fe33c4317820b197e0b74054871b1aba13ac00d862f004a2e4c2ae85510ae615bc3098c4519f614c41c3802103da07bc15182db043a31d41cd828085bb00945c983bd078a1c1c2d7427f97a200945c9827f0e0202a60128b93008e01bc5df80a9188a008416e40a9803609742ce802517262c6c58b8235007608340fc80a900ca15fc63a8c21194205ec011807284ff00945c98bd1008e09fa38fc5590aa2197a13fc02517261c646cc8cbf07a21cca037c01d008e226200dc02517261c7c00d8bbf19f201bc678858504fd1de60218d76857f00fc15f84328ea700742c281010c360ad615a80708e8b15fc02183b08e6300943808b928e3f00945c9806f0e0233c200dc06f19e200945c9801b0e030f8c66b401b803632fa241c07101f6335a236c7310e3d0b7607c8070803733e40378cf10b0a) (q (ReplayFast.packedGroup 6 0x11d26eac1271ba91ade32786b69dd3364432a813e9dcf15e42f44ee58cde1294350416789c6059a068c01701a13b8e1ab8d1a9a7f04a469f46138a9e184a770c29505ed3b7e33e81509dbb205c42a4edb8c96072276cc63f0d013a061c38e80855304a432882a89daf118c23b47bb894a1eea132cd071005082e132820a86570cac14f82209dab34bc58ccd3510a9144e2898129163100ae021802a9a7f34fc1544ed3802200540424433807610ca15ec36b057a0e72768c66d087d3b3e1a682249d9b1d741124ecb801a04ea3e9c0310fa53af675e803505813b2609a87bd1a813b1e2b9856f058d1e5e29687969d8b15d42f54ec38b3e1a126a9c2171aa53b06389861e9d7f0d6c2e8873f1b661ada75ec2c11d6e07e2307c5790bd5182e305860f0ab5390e3578e429c9b14c475a843709ce100472642bd857a375a105c09904153aee31f85b50cb13ae623384fc8e0302942e985090e011ef675b87bd05813ade160857d05893ad629886030b6d3ace3618187082a136c23a46bd86b608946d986bc9d630b0c2bc8e549d5f0d6c24c4ead806604ea267c4cf0d753a9e1c18ea69d570e0c3748d7684a30df42fb8250988f169431244cf899e1b3a300c35b188e36cc3004ea98e2a2072750cea1173e0bda753c6e90e550af615e8d908e0311341be85f70e013a2e74d80311d153a9628f8d91057a0722617c157185d3a462cb8e910d013a8e1e18b6c9d430a3c1794e9f889a106274ec3670272031c0e14e9b806202120b0c05d02c13a6627585ad0b2e1b7a74bc52d086d393e2968e4e859f016c1674e958b2e1a0212cc05b04b2022273ec5f51cf9188e2d286229d270df442a4e918aa616b2747c38307393a3602f8b9e9d17004c0684e898a4a200a743c51d0c751e5e3cb84969d0b0d041644e8386a21ae2740c67d0dbd38d61b38e350581393e72784969cff16943524e7d8cc61b7a73dc66302a11cae301872a8733177c1cc4e798a62180c21b4e7782b2126a739c3a1082d39be2088c4e977f138c5df4e6780b60222395c531056d05ce0b981a881db03b43954e63898606aa730c1e70581397e3b782c28bbb31dc0068c6c83e70d9c2ee81f30485397632c82c4826304c409c80189cb715f432c4e5986ea24e272bc12f0031395616182c5007e07e2728c2910031393e27a84369c9b071c546803901a5391e54681c7007231b2721c293069139062a9854f0d0938f671a82c88c8b19142ad46018baa180271dc5f50c4138de3b08dd2829b00ec0a64d1b8b9e346a71ac3410485180605282248bfb17f4300855a9c5b0da40e3479b86fa1e6a00dc453003504461df81108ea70f8c3a9454b877e152a6fcc5291c5919861e4866098eb16246fc418f879e063a5f9c50118e91cc6291873090070df45f947c187fa1f02155c36f1005009e01382aa876b0dec1da4d5b8a2a18ea691c3651ab5024602e8090988f0d6c623424586da0912522c517148929a61a88d228c8729a434586930d2231aa158c2b10c8538962bd8e249a4f0d946934dd78a3e375a3fac3eb0fe938ce546865501a50ed629283b49c6314ac1c382da8f831f04216431986da0c62717c0c11a81353e37f8d4e9c5b10f4273853e9c570d4424c4e2980822d22713c51d1519190e08b86429c4b01041d94e238aea38a2330c0590cc1385e6a38e169c3b0f5448542ef80b20bba70dc02f0ad607b270cc1d7112d31a62bb803d18d1385e2b183a4848300ec1204635808634e20e0c56d0c6a07026f3c0411bcd06fe0df89769c2b15dc1d5476b8c6a16643b54e1383220212120c579048207e2707c5991cb138361e6890a9c1700d469c4e09821610f2703c1b30a92208a702c3c1121534e611b8d389c07218c05388789c030f1448547478e8e07b227dc4fb09e606dc077825f086d1e9e1ea87a69327264c6ffc0a111cd2b5e1e58ad69bfb0f2c4854dfb87c6242a6fcc55f0b4d1726289835d0d7508061e5820082e3164c0b840ad87b2242a003c40d000d00a64188857014e213a003c3bf0052116c2a587a9000e17240564df78ada07060e085ec9beb15b42f685550b5537ce2cc85ac9bdf0fd448542b5809a0ad26f6c3a900310eee02683ba9bd706d40d9803f0275379e0da81b30275063e026818f00e5378e1df890a95af0f8c56b465783be378a32acd3b00723642191c6550cae156a114c5570a9e197a111c2290646088a6f2c52312cd378e0ea88d09bc332245bd83c51951377e1eb83d5171d32466488b6b07c6327a6edc0e703c5375e1b882ac9bab118c2538478848f143c1238c46988b147c6224d918a3e36426d2cda50581374e1a68c4a9aa315d46a885ea987b140c3818c3c9b5f147c6d74dd18a5a11026a0c3691a811cd628187730e69373e04e810e9b6b1b9c302c6051b6937160ac81aa9b8314643d04dbf8d9a109c3ddc3070f7536e633584889b6b0e2415b44839a12120a6d8c5191a3d36be09a8d909b4f030c69d4d958a2e14ac37185449b230dc40e34c358a2e30d26c5c0c3038936261c186eb1aed361e37985469a4f145c6934d838a4e150a6c0c5050e451d0e10887429afb0e041414d7b86ca1bc402b4d7986ca35226bbc35f06260e726b5c2110ba635960538224986730cc4054d5b87061b941ce4d538802026a6a0c13503851c2e224870a9a7315e40fc4d3186b2) (ReplayFast.packedGroup 6 0xce435583450af215f475b8a7114ea102c4e58d938ca6268a6afc6970d3a2ae2173c6af0d5a167c173868097fb19344e04ad5806a0ae40ce8a299da604fa511c2f51b25127601f849c8f7b2c3c3458b2a88bb3dec54b402b877a00ac22e8d5f0f7a288c1e583c51585288e51483bf14451ef601583bd08ba357c5128ac107ae2b4a22ec3bd0e8a05e627c84e9085a090421540bd88ba28a41e88ad2805700ac02d84f109f210e2044cad9158e0efc574402b877a00d40458339068a022456a8f65005502261de80350112372c00b808b06720d147c1817903462ff405e87bd03e92ff601a83bd09f20d1c0448bfd1b9700d41de834509ee00646e58ad5877a00d40448f830faa09ec2d98ad51f0e2b4c1e68ae89f0f0f7c1e38ad895ab2b5457a83c915c93e0e7c18f8715aa0efc5724f8787a60f045694f8395822b0c1e38ac49b97372c0bc811e9ecb37647c1463589f213a431a8f6508613e16349868b154a196c5664f8382f2068c162407180e22ae434b8ab09f032a9455c847314c9396e35786ab1cb53dfe35786ad1efb167c33f4a2b94520f7c515465b8d5e1aac15d865a8c1f18ac3074f7b8d5e1ab433f868108fe0b347bb4f798cd62cb27bbc79d14c131b60848c6c80e31a7434c8afa803b007408080708c1f1ac435582370c1d3dd656883c514653a5635786ad1d2934866908ac507aa2b927b6cab1079a2aa255ecf6d157a1a645934f6d8d263db2690c3d907be2b0a46ccf0f1a42211a455ce19115625840e788d89edf2afc3498b2c95fb3dbc57e4f739ee60f241ea8ac09ee72b4c1e18ac295fb2bf455846878a821a1a7b8c69916253dbe34e869115793db63458ab895fb1a4c57e4e8386ca3a0a445cf6d112a17544454f6d8ba617444464f6b86c6070a7b4c3bf0816159c1dc800107491c9e2c487269ecf14546dd4d979e062442219c2bb086522fe02e8033117d01b66cb806c85430a841518bf49ecb08d43ea4a618b262982508c1d511b5221e50888870886222a508c45108962842442c44f08aa2212765c0151d95265e2e989969d071bc415644099b423a0a192c4b30c9a143c35384630a4233a43e287c7030e342423a86b90d6a0c9420484e09ec71c4c3e54f6186ca1bbc1cc4f5f860e344a6a9c6a904221ddc4014c338e32194c619418f8042063a3e9c10d0fa503ae0758d529a53145c694458d805e16327aec52d08712fde2928bf69b7f0ddc6df49e386f6278a7adc8df03a222c2191c51b0645279631889e49e9b226c79ac1d1118d27967a68f3504fa27940f181091a76386273ac52d1ce927962998f3504fa2acc37c437386ee0dd41b989e49eb304c47164f579e5a16c27aac4bd11393d4e161858b05813d464a883b512cd004e009800d01ad3d3e749890283cb04bc0f24f4d8a662acc7a686f91b5e3c727a6c27d1e693d2e291852113013d26291884c80cb01946d64f4789e213e421e4f3b8a5a125a77fc4ed1dfd3ce6251897e843308641574e3d9c7a0eb25b2cf3916ca3cec5c24f45823204ea7a1c51f03913cd63188f349e8313c427c84369e7f2fac0dd8bae9e7b1d1411a842e9e733ce464983c519653cee1e18b6e9e730f441ee8c7a83cb119c0f24f359e4e3cd479bcf2910713cd65738d1e904b35fc4124e5d88d23972550caa110753cce6af83ab1aea15ec1634f318a3e34ec0498e329bbb15d46ee85f09e5f39542ab86589e5b15bc2b982c2904b20c40e888249e57193442f413982720eb2752c36b1d4938f60218e3c8a93152441c432386d60c8c0e444b5896a208a794c1d5118d3c9e41c8f2583b6226a09cc369027200f40e14f238a3610aa148c0a3119102fe05f801883cb0a440f24f218a0a140c44640ef801e00340774ab395661ba478ecf1d121139be7378c6096f3329c66383d116f13c7e71282c29ceb39d421b4f1d83ae231a70cce19114a07444684e1983ba38626d2c3671b49395e0198e5701153c6e01982c89e33242418189069bff02946ff4f17908a029c4174f15806a399a537c6ad051e29ba789c57b0cb138f61b3803d008238f2788c291025e047a787c6571086075c4174f0d8a0a140c4bc4f0b8a0a3a0a784c5050a06281a559cab30c06078a73cc5570a9e196268ec3691a3a39362738e7895671ba45598f0306d2030407380e31c99389e0618e269e0f12a44d94f0584221af632685d50d79393609881c29567180c2988e4d01ce038c0988ab31c593c0e48481df107139361b486031c993c06486844b10712a86620884a843714cc5508f011045026604c8d0304353c060ee88429dff13d42204efd858a18fc72eceb71cb9121e2908486848f17541ad8246828300540068140988f11146234d1386ee344c42a426584ca312a5edcba503762f6a760cec110353bee3318461093d0996132875a8447174c05382229b5313ac2ca8da89df3200c69a8d1a9def055c10382f885d70bac1294ef58b4a242a32dc57d0cb527d6326865113e90a566328c03090a315a00fc017052a007a176c0c70266070a08dc2ed0235021601a80848c8b005c00a80ee8537191427e411b8236191c14d42dd86aa143416e41c58a3a04cc0e24d2192c2074c46c46a39a42368a213c4270d453bce0968d909afb35f41ce46b78ba21ada778c5d114d1071606481c49ddf08f41424eed86a21aea775c4630742))) (q (q (ReplayFast.packedGroup 6 0x3fc6ec84910fc60b041508a8105ee2cb4169899c93b72c3c1e48ae2868f2c7c578802b15260d1c27c833909d210c452b8243081e087c4ed4a1f886238a46ab49cd86820cd416040bf8d561ab437b40b5816a02fa3c8c0bb0f2101ce093807293970e8464649c58cd636fa3cfc1eb0f3d26f6326850b17ed26ae22789918ad2200a471c52b05c1037e1bf80de91670c346b348878a46200a442c569074d2006372839281bf0c3406f47e19ae633a23e8c37d1aa51e8e3b982b88f33174c3cd478b87920f8c5b0478787ae242a3a3c50b08c6049c619473b9bbe324235dc3511a351a1e4438449110919ce1e88b628ce333a46a28e2a8ccb2acc39545df8bbe311232dcdd70c6e072231ec50d0c6b194469546198a3e0dc462283990bc238ca309c6ef0bc235e20e5c371039516a61af85a88c1f14746c545f18c9a17a61a88b1a8b970d5c69687188b8f020c0d645b988222ed22d4c28f061a0b122c1c28f061a0dfc179457d898a242a2bcc2c903420b0a2b9cad1077e2bc22b4cd730a71127628b8d8288bb14a427e445b87ba3a8a21dc73b03d611da20fc54f0aaa17b2039c8e3024a22ca024c04900e50e9602680210e8d0b462b285a680e700840bd807285730d6c2e885050d7509060e7889a8403169448941fb9e3a24420fbc5bb0c2617a20fac5171d0505e634c8d5f15f501de57c869d1569018e27884e90d0d00ae01586350b3900ae0fa806903f605e4031802b158201dc1f981f715b609044008a4283ef018c560807703f607d403483f302f200ac06ec40b137901de0fa80631582008c0fd802b0ae607dc56d856708160e943c587e100ee087406e82b915b9037630c8e6a80ef018c56081fb03ee2b6c20581f5004600ac2b383a50f0e34542b986b10d5e03742ad85970b32107c5708a9915be01dc15d8aa883eb08040fa42b98d621abc15c41f780c605e4168863315c507d60fd806300562b045128ad903ee2b6c205861d03ea290c3cc878b0c92040c22d41f5806a05e427481f483ef05e40fb441f8b0616542cb8add15c216e431e87d086f7017470941fb80c62b4a0fac23503f604340fa8d1f01a90b4635886ab1dcd07de35886ab0af208dc2f8405380a61cca031c1f705a229041208ac900c6299c01f8179046a107c24e42d183ee0804563806314ce00fc56181791a722b24207861d13922b443188f4080c707dc0bc86b10d56018c56485790bd23d043148ad080c707dc561817900561aac03189c1137a17542078991046a2902031c1f7040200ac1f982d10a9e15f40318acf08ba2b34563812108761a647c0406383ee0804563855f0b0e00ac561861d0b4e1f5c0bc84f909e21aac356837b1e822a5c031843885a308040fb8ac705a23e14567437b9b3234547348a610ce619d43e889d50b962732168c1f704022b1c2af8ac30d621abc2ad859f0b362a5c3308aca840315cc35886af0ab616547a041f98c5a3d020fbc17900561ac435786ab0d5a07dc01682010ace07e42b982d1081626f44e589cd074a156c3c385830b2a165c2d489c90c32171c59186650fa10b460fc857305a107e610081f7005a00ac0fc857d06f60afc2398aec857f29ec69e82be86f711cc58441f98402159c0fb802d02f200ac35886af0d561ab40fc837b15d2102c4e589cd074a27242e3855b0f0e18642c18d15160a1f4451d859b153a2c343388e6886f707e4100817905a2102c30e89c885a307dc35786ab06f507e6100856703ee00b401586af0d5618540fc85870b4e1f642398d4714f60b420fcc6150402159c0fb802d02f200ac3578ae9081626f41d283f30f1600d43f081f9043a39ac2fe8b04840307dc35786ab04022bac2bc837b88e60b4632c8aec840307dc72d820108e62c4c7a08a871611080672d81f70b0e08043d3861b08e62c843078b12840307dc72d847304010afe2c3861d0f4508065898241149d07ee11a810d02d107de0fd82bf02f200ac35581f715da0b442b48a4704020fcc5fe4201857e2bb4355820106f62baa100c5730d621aac10085e88ad30904575849d82f200ac355814d046a15cc1f989c1137a17544c842d183ee07ec01f817905a2291c11a841f821a07d40b4813501a90b460fb817903f60b4457582bf15da1aac1bdc4110c9a272a168c2bf15da1ac435585790bd2127455782010d322ba2100c63315e107de0fd81790d621aac100840b081a07dc2b982d10bd2189c7a042d18ae6053452642b98b2a156a0fbc40d08160afc0fb82b9057e090455a8f7116050ae651f8a4f0d32292a0fbc2bf00561aac24e82b90af207dc5898a4d17fa0fbc1f981a115aa030409e420183f605e401584e9137a08041688569057206841f981f7027a091456a42d182f21aac4e5864d03f605e4355802b057e1ac41688b090b0e0dec58982410af217a452786150f4d0dee2b185870c3a169c3ec87d71a8e36647b442d195721ac4357833f068a15cc2ad85990b2e0bd454f8b2705a226aa100c1790d56272c28586ad139a00ac4de86b10d5e13c419f834509ee0fbc2b985690ab616642cb82f5092a26ac32689c506f62fda0fdc17914d608040fd86ab1396196c20f4201881610345388241147107ee0bc8a6b1b961abc355865914d600ac35886af06721aac1a28a75058a2ff40fd80350076156c50f83f3147208042ca8a729b97) (ReplayFast.packedGroup 6 0x3b3c194838e85fb175467e42f7954e363a15bc2b705ee2f941eb8bde85ef0f141e58be0856f2d0459f83bf16850abe2ec82f7056e138c2778d49066a0aba17bc331067a352427382ae85e3029405188ec85df222c43288690b9e21aa173c52d0cb90b9620a84db08ed0b861a58f5e85ab19445fb42d38e32351467442d18ade1dba153c40709c105e60bc82da854b194423c42a38cf619dc2ad425d8a561bac1c182da849b14bc17042098a56145c16d8179056d07e63278307081107be30686090ab500761eb801c83db020403d8018831f0f2422b87110e65024e049803900dd05e62cd84d31a9105ce1d480c90859044628a854481ff054c0ab80b481bb1a14537867e817b00f463483b3011315ec0e44077847a31b2031c0fb0e1101262c9805900360444168402780c6009c024807712160d1405e85a101123764357833f0d5a12441798abd0fca1a0203bc90b00ee018c013804901ba1684044803700be0cfc1a2808b00be066402540dd817a009a06ccb191c5501de12e825b1e8d01c623180518a1630ca025cb9f05ee0822024c049004e018c35784f10d5a13dc3ac8afc8093009c03881ed004e018c01580710092036407f86150c6e18c403b855f01ba2ac45428a21152a2abc55b8d5f00a2012c63a87530b1629643ec8a3f154a351c6ae81090072163206ec07709f213a40bc869d0b162b94562842b01b903fe02486ab0d5a1bd427884e90a810366031802b01b101462c482d10fae36642b2805100a62b72038c071009218dc0318027121634840b9858b01fd05ce01b84f909d20eb4218810d02e6023a06cc339068a0b044d0824d031d01c6013806300560ce4355834500e2036445f82c10be503660f786b10d5607e45588a9b14f220543a88d471aba0364536858b158a00bc70d821d1d8a2be453d8ae483f31a740fc802b068a0ce4160824d8d5617ca0fcc58b015a2a920f7c02b150a1a74545407180c601c401340ff82f23db2013c0ff004d063e015818f150a2a3c1528a62831f109415182a714c902fe4bc835b1241009e05f818f1215007601387b1003902fe278890b017e2b1c01b84f90872042c73340bf873e022204fc3e51215014612680510e4d018e485804901fe02fc03181ef013e063a0f7cae91f0e2bd2031c04903de0e6c03141ef817e02f404fc4f909e2027c21e40bf873618c405f41ed94560f8c1f28ae481133dcc044418f817a2ba451783cb15b106162c382d0829719440f740ff809207e42d9404982962b8c02482d301fe2c3c571814b0ae615c427886ad09ee1f8c59682d51502127c24289ce8093052c07f8b0f15c6012427884f703da165c74a818f05d2061424b41ed82962b8c27884f703da125424f857305ab124451983cb15e107b657180ff161e052c0f68b2d05ca0b54580833f068a19b44d682fd0b3206160c2857285ab2a04596833f068a0d1c16a42e582962b8c17282d385a62c02172c5d7009107b607f8b0f15c6012423f818f165a12042428b010bae2a020c7c6af0d5a165c33f414b8d5a052c23f818f15463dfc7bc89c2831f03fc58781ed164a16540a5847f15c600ac54986b10d5e1aac35689c11386371c2ad8b2b0aba15c4568818f0ea239a416686750d122cb20f6c5f51e81052e7a089bf01fe2c3c571804900562a4c35886af09e21aac27b85951382371c2ad8b2b0aba15c4568818f0f262984551814b05ce127a0c7c02f1aba194c0f740ff81fe2b8c0c783c915e1063e0f68a330092063c1738aa315c63dec2cd8b2505de027c52f41ed8cb22b8a0c7cae309e213dc596818f14660f440f68a81093e12144df41ed95c6063c51983d100562a4c0108b2d0b0e15942d086ab0d5a0b9455187bd03da0b341788e691eee2c7c3a886170cd6199c6ae854d142617346b641ed95c60f440158a930042161c2b286ad0782167c33785850776366c0f6459f9eee19ac4fe4585843a16843de83d100562a4c01085870aca1aac337866907761e4c36d8d5d1c7e1f740f785cd05a20a7458f86151aa10f0635586ad142619b44fd42f18d5e1aac6c642e595c6012435682e507a2270c33689a8831f2cb44858ae30b420f0c0c78ad085ab2a8c17e82d513590ace1e4890a831f37643de40ff9602242c1ef8af08093012455f80ff1d2a2cb43478585165503fe55f86ab0d5a2c3c34c8f6f1d762caa024cae3031e1ac43578049161e16642cf855a80932afc0158a9301fe28cc01083d10aca0acc54080490e3635741e081ee8567063c1788f6e831f0b3455f802b152603fc5198021067e1ab41a28aa305ea0bcc5718e690ea21d5c6ae8dcd0566063c5958b010782124c0f787cf0aca2c3a32cc3d11215167e55f802b152603fc19c83450ade15c47968b2b1eea0a8c4d045858d5e1aac2b78658878300ac54986ab053a0a8c2f98b2a868f1ac435783cd07822c3c56885990ae2156a169c3c715e1021e019805d0322021a150c54f0cfd03fe07f82a1161e3dbc57886b10d5e0b4c55187d30eea167c2ad8a57068e2c942bb85850c361e9c56842d380562a4c2b28ae30cc22c942cd8f7a854303fc55f86b10d5e1aac1508aa305a62cb42cb855b0ade2ff459542d3867e0d143318a2285431f4c3b5834681ff2bc407f8ad1077e2b8a07fcaf113b603fc58083c715c503fe2b88abf00562a4c19c833f068a)) (q (ReplayFast.packedGroup 6 0x165c76c44f1875615ec27841f39d0a07ca347c68f19bd1f060da8eb883df0ff421b87c103dd090e3a28b4904851206356821309011a1e3438cca940b250c391896493df194432689ee93c711542258a04847f139411f49a98c9a11e2339cde107aa19cc63c47e186ee0df44f1415582b205523e7c5e50cbd017e02f8f368907120c40b4431908a21244258171896605c202fc05f04d63c0a169c4431b0905560aa801882e31124281864d0b9e3674405880d101e07ac36c870d0a72136426b841919f22fca08dc4bd0ad1017e02f8838818f194405bc3a70cda0c0421f405f9e06031c7938e9d06da11fc68f8daf026a0c4c0f28d4109ca138c05b84310032242c0ac8451034a017c24f8efd067635dc13c87bf040232a46248c1318be05c45f540c783b63c0c6828533018e227c453844b023622bc309880716761f3c458411b9a0a076c45388a10a061c8c407870d101a1b6422581db0a6612cc67484d909ae148c02888b11d4e048459d8f6b013a26a2063cf031a0a031c08d8d3b017a184c40380b705a624d44bd89770a460fd6514888685a7112c6c8812d0032056409082d307ea253c49687cf8a461ef63f0888687eb364409683f5003110c62618a3287eb140c22581591a7602746c8812d0242194421887b3030e1b643e38ce909b2106420a85c50742162448584c303da39dc71083f4886312cc2818bf308fa11841d087bd1e750b4e225898b1276252c1be852d145d046e48a8d05121a2414781850105a61ab41c1844b0e32203c386880b03d6194c063836d036612cc67484d700a211d409083a10fbe242c27284c31b7a3cec08d815902aa2a0c1a442d39a0a3c0c28082d3127a25e44c684b30896148c29c87c51a0e221c13c898885a73c0c68282d312f6251c29184b30bb2115413c897685a717cc280844b0f9e148c21882d312591f3e225894f0966194439185d91016135c0f584750742242c2618cc8886310c478187cf04f2252a3e7c44b06fa1f3a519c01903da3712517c52319d219443e287c71a0e061c3668efb17e51f3e29187190bb220142508d070f9d28ae26b8050938311544e04a2988aa1f824dfc37f137e38e41ce4a25806628a213fc017022e09fa2b5c6ed0c310126017856b0091288e25b86510d490c863ae8320944319440938bf2942f02942e9822493ef282433689f693ff285c33689fe94273aa436649fd83aa235a4fdce450c8e3b0a4edc4d919d1273e2628bd085db0db417649c38ca6252239fcdb30e7d10c622585cf086127063868ce88ccb34d438c46058dd218121c4c3890cc908ce1158233069121964328980818f04cc0638f6a937f1abc6b449ad9ab62d246ac49a98b9e3a7a4d0c6eb1ecd26761fe89558bea10da476c3870e571b9c39548b38b7e35d43c4488b873e11d2435c44b0e6921a625e83090b15037672180dc90cb19b44aa45cd8c9e17322e5c3070b95019606f806509f120566c880931a75184e28f86129003126469a83a684130dbc10447e9870e19f436f45fb8af60eaa157c5fb055d1b7e29886de82e714740d983fd0a5a0b9c0b984fd01c6039c23380188fcb01ec69d80c98172032400c47dd8f2234ea2b7c56f0ada16223e9c13503ca35043c8815900f2069a3e7c6cd0d9e198c2fa8e748f7b130c48542e38a3e0b8a36fc2db0dbe180c37f47b181b60b9a351c6a318810b8e29882e28f3f054c0ab87908ed719ac3b5479b8a6205e205ec3710a3e02f40e580411c4a0ecc2bb85888ed70c2435047598b4a1a7a3abc5270a2e151223bc4150f3e11da2a1c5170de2150a3a9c03d1a2d1d4625b890a8bd3193c1ba85e88e97192c2c447498dba1fca39dc5170ded13362668edc8e67139479d423b8c9a08ea393ce970da236f238dc083021d1c262e785c88db71bac2a346b78a321502268c35f14b511ee23d84d108f9157e2af88cc8bc317843708c448d6304b43c8469d806e0fac70840d18072034409d467f869a0e3a33dc51900fd19a61b88f3082f30e0c1b2851b02f1199e10b809a8cc30cec69944cf8fd21fac6838d09099d16de29485b68cb7041c74d44359c920ab214dc5bb0b3610d414d463d8e0a36ea1e2c37d1a21083e1e2820e8c2f0da47134251842209421eecc910e76334c1ee8b828c1b030c74345d98a0a1dcc38c457f8bea3a5a211c30706a229a421183270afd175e2628d8e8b9b0c1c2f4459f8a360722213c66b10aa12bc21341e98d7e388a0c2c3d10309018e1e5806280db07a43a4874b1a9a3734036458d8a1a04a423c458b8a0a193c6d087228b130dc47a1458586221a0a2b9c3d7020a01d22afc71911b9157609081bc8483231c120890882e714740b9454d8a4630b222dc1290c790f561ea845a855f1b84157437b80660dea27cc37f1165014e1e4805289ef0d94694401f836a007a278ce151c79138611b8f3c86570d4c35b432186420caa269c52f05c70d941c18178852f0a5c17141798dca05e440043998dc20e62104c6e3041112061c4834888df13142a344318a461e6a215c3710a3e196a212c4bf0935102625f8d8e878b0dac32f43c1888a242a1ddc52b1b690ea6285864d094a10221a3c4bf0a8d0cfe29186ce8397147c0e5418b87aa11ba0c1c6f31ecd06060c081830316063459e4181867e2d6c0c08b44867f06240bf8bd88653203440887610f06) (ReplayFast.packedGroup 6 0x774268856f0ac6007c29984bd001613d4012400b8a0614cc27a89630dfe11240058de50a7113460ee87c70ade158c26886151a12007c299857f004a25922bfcc410afe247a268c563003e13444b14025870a06cc76f826d004916e62e788dc8adf38642b1c271003d134e30884d289eb134400f44d381d2078a268c0e90fe106d6291809988921cd200fc90d003e02640da88250e8e0d8c26888af1d4e05c413f44d183b60d8c7538430836b026400f81b509a6147c7a6441786b2029c2e984d0836b007c20b8f4d04fa22ec0da88b8882f026400f81d1082e134c28f88c6882f105c48a44d188920b5c3b18c4a882f007c79a836302e20c1613e891282370d6c4004107908a076c4534099921a026449f80990d96026444f801f060a026449d81d11196046c3f789190ba634ec04e84490a46140c2b186770a721f1c361841702621824548810682370264182893b0892148c49e811b1232158c39a411b84ee007a04cc099023622c213fc53303972cec424411b8a46140c0e58099060a22b204cc3050132076c426811b003e09fc182898b003e046c3f7892b0ba634ec04e84490d460b5c3f985b9188e17d4083890a85af140c38686dd19f509fe4c6898b036b0d8c0b840998a46076c182809900be21243aa883a81330264291811b0a061fbc0da8449110e17dc40d881d0e261c342dc8f550a7106d6182891282633644355836303660dfc26881b51dd1041e2968d3b01621fbc6c886550d560d8c0d98ddb03c6340c05e81310032205408383f304fe15bc1bf85ed09e902660ed83050132017c424884b05ae20ea04cc5230a06072c182898906fa148c354801f02360d8c0d985330dea09dc2f789270d8208442ea835b100a2c7458f8d07008a0e9c367828b12ae17d41bf80990691046e182811b1162148c28188ad039711240e588868237074408d475588921e6208dc50311b6237c22488870a46046a16bc4490bee0b5a365c89f03b620f2182c903003e1b2c3778533060a1d54412805f1c0e19a430c851f188a375c69d80970bb61906355852d0c8213f42fe8efe860b007c36586ef03b61d54412884d096a375c325877b10820c1476883a68ef71bbc4128c450bb634ec30c80951b22375c0d98365137d1d5613e801e8d971b2c00f877b04fa1d523bdc1db0ecb09f441c4755915e22743a18822813314b404c81e28d97007c13b805e8417148c2b486ca8133082c04c47478a3e134a363ca911ce10a4605282908d83262462089268d4712f44584677843224ba1e8c35d0ced0e962b283d1074919de1ab88cc8ce3074446e465b8b9e265a304c3a11265158e25e889e85e30bc441b80a710d914de4bb844f12d1007e484801f03ba229a027c62d009d007e202801e89a30dfc26844a7894e1d1a29ac5190bad119e02d865a86530d34194418b8ac6062a15fc16d00e509261df82be83fb0dd449a401f921207740fe8535003e086c70c889f115e18241ba88b1049217d436788171a1238aa124c1e31bb62b9c0718f59048a119a00fc1fd1212077429b85350436386444f851f06e2007c6c887ef1a760dd44588121113a02741a6824d0422228c1248817103a1d7411285c51db630f2310c37506ee24fa2dec375127515662e78eec804b1aac37e8c451bae15d42f685590b7a00922dcc5d30c4107f60fe81dd04363864453889f0b7222bc30488b10a4619c2304c8af0a661fa44518303062e22741b6824502e2393445645b9914e140c44f8d3b0fde227400f88b10a460dd412688a303960922126c303074e1dec238401f913e007c45187ef113a08441a68d3b013a229c12683030dc211c4456877d0ba63b32238c34d1b45119e44e88a1060e0c5e1a886a285af0d6c3aa41fd8a6607f410d8e1905ae1fa46f2831712ba259425e8735123e0ffe2bf827b12c50c5e29986f91bca3c2446188c509661cd429c88bd0f8e0db406081871a12070c090864d1b3a16e423d42d783fa386410d8d3b003e3794259893112ba259c281837d0a721f1468382498a5a1b3c36685f50cc6376c3c8815d08ce127a00fc7ef1a760dc4355852d03660e1c740801f152229bc77441fd83fa259c299821b07fe22944558f0912a224c44b28379060a1a9c23886ff0c062acc18b8943140a318c555864f051a0d5c40286c7008a1b040b7824905ad11c64ae896508e2258c2e7857f0bde33622bfc36d02e111c63018ddb18ce0c5c0f18ae701c63d621ffc1fd043614cc45288ab0a3e34ec3f7893112ba259c04e80b1123e12f4281824d0dc2258c2e983ff0a72136420c87a50d861d943f58c4b0c420d4c2fa89431bb63d621ffc7c70f961b0c38984190c420fec2bf424d9a7602c43f7851f188a375c2ba824d0bda0ffc304871f1eb2039c6e8424d88e219dc12641fd83fa140c4ae41fd8b5e07f446045af92a2100e25e82198a4622120fec523074e072e40e870d19ad00fe2018218807707f401f803b039513d6296851f0b1215bc2d784f51452127a2d7c52d0b5d28ee3218ce0947312540ad8e9088cb119424d46938d261a6466d4a338b2e126a517c4e31bd11d362978e8089d70fdc1f8857109d516d62a985b488cb11943404679842a026a14bc4650cf20a5a2ffc54f1559013e6d5804e836b06d43a642af9692355a126c2af0546156c2ff824c87b30f941ec8b629453))))) (q (q (q (ReplayFast.packedGroup 6 0x236c1be870a81770d7c4f2805680df079409a8d41016202ec3c8815500f20692021c1591206089c110890d04fa01bc1af83130d56010a037c27700de242c10089151226113c48085498e1e0ae2110c05f06260d7c2a488451242075410888d51b5e04d46a08979017e027424c83f5101a25dc3b08eab044225ec0f388011792254a2a4cc311e6d10b6508884885cf212c0ea88dc816b01f4436404387fa079428d82e701ce038c05a8019025e10b403e8043034a06b4160834309190e4e04e83f4844f0564481822704fa0e4a20ac671115d0e4e00f8f6106be240c299805f0a9209446a181b30a3a071c1c981fb06fa14b41fe84370bea0cfc40b8d091d5e10521c9c35f0d5a0e0c374852f07261b1c1ce4227844e007c2f8cca11e99089e412805f003e0d7c299851d044e2a3404e825103960fd420ac89d03b620ea1fac2110e7e0ae2128c8af03b6212a113c05f003e1d1c0fd82271092221c40d876710761ec412842278a4614cc1fa8b3a83f721340ed88b0808b201440680450ec20a2c730822682b3243c4848a4b1206077c20a860d1e1a14cc0fd801f06d204d40e1878102b2030402f415986d204d40e1809d06ea07943e9879100f205640d282ff0be11f4e782883a8f030da409a81c303ca21147158e2f0f222044490807902b21e0c0d282ff08e110563068f0d06ea007c0f2897903ae077c46e884b06d204d40e187d31c5e02743c884c3125201e40ac896f069a069422183a105fe0e3c3be87810d861c344ed84148c1b3c746d7801e855f147430680c3055d292e2998a4303f528de2618a36948f12f44544a438c2e086c6188f0e948307946a087d301761e4426183ad00f2242c51fc5b307b928f60718438946f020c17383f101ce038c6f6481d85ae20723b9c28f06d204d46a0879f1171171e28282b9089e1dca037c0830626171c17384c3026e038c0374a298242171a513cd1f09d204d40d9831306be0dfc14782331791287e254890e8b8f130c2e34a059196075441e49f7851e056c45c49d98096160a4e6c5331387185c45540a3814602844ec49bf8cd627da43fc66f10fd0ea618183a8841712a4335820a8e17148c2fb85d30e150ea633783a89117192c44545598ee615624d4c07d033a2d4a4cbc1531dc125a65e08a37021d05ce28e81728ff70ccc3fd43db802200340b543d992d20f641ed496987a60f7c1f08b66879b2dec5bc83cd16d9254602083ae9233045451e48c380960bca2adc59b0ab5230603c84c307e122f60de8121035306a40d28083098d127e2968155093d0f1606285e70789133629283fb894a118c42a84cd102e0fec0c3888b1e4513e61fe8f22878b146c31d4265861a0a3c79685ad1be6165c27c40db84220f1406d8dcf04c922ee1ac8d6a91733af40d2471788b61c5c15448a7871a07ea2f1c53101d2229a0b9c0c307fa05cc50f43238bc60c8a453c6111cd900ee1b8851f197e00ea3f4c0831cc510fe335843f1d25124e0d2849303591afe35f8eb08dfb1bf43f4406f80de06aa1aac10902cd0aa61aa82a891470d5416e86511a7d20de16e8a2708b516be2d787f88e93311c3a48836910b07ac22d486d80f2006233fc783060e19fa41bc4451ce520561838da2825f04bc09b80188fe3147c68f87e9988a011c6eb4215842a2f023cbc4c30f2d1f2e16386bf1c691e9622d8a2705bd1dee57384088ec7118c4d447558be62eca06cc37701b11b762ea86dd18811c9e2ea8c41014e1b7671b880c8d9f12fc1f746cb8a1234aa2d7c18708b511ae692846a8b4721542d185ae8d47102425f84e509ce1c9c2a346778f0611c233ac64d1a55170e28482d4899b1aa423184cc8b5f129476b40e581ca18440f1458b897e0fc21edcc89198e0f6c5bd44f58cde162a25ec3ff12190b661da814705b107ce1b381f2896b20145aa880a88f3180c0f181091a750ffe0ee83fe880f0c345e443ff83b60ffc48484f5003e14cc1c18479095612d479a84c9097a0d7c29085031d4e17bc2d7860508921b044c4880b101e1a9c2ea84630c9a07ac57b84070b85181639a89148b5f24a42bfc171124d12d627a8f3505c6007c27a84790a4212ac75384b50afe11244a584a7131115fe25585210a0614e439a87c7129a061c2bf44b58a0624a448d8605124d11e61c18859096a09f41b184790b5e12f637282bc88f3248c25a827d12fa174c22482e312fe3104405880f03d612f438685030a720b5c26b809d1ed604844e184788c13051c42043ff8c12210c70c87ef07fe2592304c4f504f23d344038361122a05c4489460588921dcc77145af92fa05c44bf422b845627322bfc6511ba9085e10b838489eb077427a456f99d63b8409f44f589ea3c9a16cc67505b113d648b890909ea007c29185031226112448784ab0a721f1468388870ac709c448144f584fa2422269c4c9183109fe1da827e896b074446b44318cde256a13fce93125d007e486800b9136002c00f827f0a5e076c10d88250c0a0d8c3a384308807249c2ea898884ff134c005827f00be076c41d8449104a3d2410d884d0a06007c25a84030e6a21044258d3b0caa034c10b813089a7134c005805f003e086c1b1860703c62b9c7234385870a296a269c8250017077400544d187422512012c34d1235002e00585630a06007c27a8963089216bc26989668017) (q (ReplayFast.packedGroup 6 0x12644a640c39e06030c78e42af8ca61c640f8847c8187389c19a860f025a07140618bc112d207b4157443981fe0ae435c8653129510c64c582b91319106e261815b1c9d10466668c8908222eba1ffc3fd0f8228da1fdc94b129e221c48143b585e2223a1aac37d05a90c0e2458634849b194412642278952089a16bc0a7051a0c04451426988aa1e8a126c3011dc9089e18084f4837f0a340df4071894601c210bc4a30bb106fe180871681ff140406d80ff043603fc0a480ff01b6273207fc269044e06fc07f8d4106aa347a07fc22704d2350425981bf083630c46d785ef013a0da406d80ff042e25744bc80bf12a625dc24c83030ba20ca210bc5330dfe02741268c410baa203c16b8449042e258c36e8902849b26241d185d319b106fe0df83b504d2350404e8d1f09ce138c113841b186236bc06d824d06b60fec4bd880112a50fee06d829d188220146838c391206002c36e8f50849b26344ac8965049a30e448141bf844e09a420d8daf01b6247c4948351037d0ed625980db04d236bc29986fb044e106c618836914823d2c07f83b50a720af41d183fb12ba03644bd43fb889217544d7873113150e8e4c4844912f10af64af897d12e605544bf40ff81fe24a2145c66b086109a606d8f1c849f0f6c0098d5501ad08c64ae81df1089089e06d8f02828b259c0ef884c81b70a7406d813104e205120a4c4bd1135051679380db81b605140a481351ed60274138827d1862240c1af80ff07ea244a0a4c14504fa05220ffc9071002245a0dfc60d1255052648980db028a240414e82710016240c15c83f5101607ac0a441a98ada08c20a4c8c7037619d20a2cf37026a3dac68f84e709c630c406d81450bba10e20a2cd1f09ce138c09a8f6b18621acc189835f071a14cc1c0827307463b241a080ff029212cc0a241498a421844220890f04b635c41348dc9092505160a2884910d625da0a2c2b90132203c4e083fe81ff249c0b8892081b7036c6d7891481b73cdc13e80db057a245206dcf370966240448a829d04e2002c231852108fe240c189835f0a66036c14780570d7e03fc46d898b06b23a4c40b88190e72061c3dc8db9028a22f426f81be81ff036c147835f00ae0c4c35f829d04e2002c231852108fe240c108814911be1c241ac80fe82930df440185f71032206c3dc87671b72093c0a281ff0b0503fe299897b0a3618ec26f809d01fe1edc39088bc81b70a74138800b08c6148423f890301e20c4c29980db11b6262c4ab83590cd609fc1be8219102e206439c87b90912121c0a28149035222f4090854b0b45036e463829d04e2240c005852106260d7c0d78359082e2434113891706fa17dc4d587d112160a2c0418e5501b6192c2e283fa86ab180c1aa44d389a633a21d1c31306be09cc13883a31af9137e28d81c9111613e226ec6d51c850af614e83831a461b9418982bd026209c441244d39ec618920d4c31303510ed63e287c71a0e34242698c4112a625cc1da897a89a725644c683b512fd0f6607483d8895717542e8897688cb01e47288ebc88370c3c3b943ff92ba09c442243d98c22059a1d3c29113250e8e37c82730de906de1478c2f036e04ba1c4c76f1ca9085e29983891a9d06de0db8216872721841d388528647007c2548a46846316b474c85550bd628ba113c54f0aa20c8a110c3d916c908161e58cb2839700d478d41bd88ca125a098c00b0262240a0acc52108aa15a4744415588921562098c89b03b605543b284bd02aa17c4299815902aa0d7c0de837f061a0e7437a84bd104a07ec0988d431b220df411881210a021d2c5fb41bd897a05542f8847f0d06059425581db0a6607ec420866b028e134a0acc15503b61d940aa81db097a1e6c2f88533039620941288d051a860e4c41d415583ba14cc10d89c307fe257205dc5530a9e1a22037c6ad0a620812005c00b121d010e30f8e7d0d3d002e0ac8903008601bc13e800a808b089c46f400b880a002c75583130a060d7c481805f02aa011417386710d4e0df411081af03aa0d7441d8aa10422029c0de880e808b055402f840500163aac28189030aba011441d84b30896086405d891c808b240c202800b1d56017c0aa855d06fa1aa46a0809d026a06e4189816d0a060d7c1c682110afe31043a185d5008a202c40681e109be13740d881eb0db219343a0841b17e61cbc1d1812a8aff10140058eab00be1574281884b0966112c10c80bb12b115764c6884d0e8624aa0aac405001636bc79b406f8afe09dc0aa806f0afd06f638a855d008901be202800b062601bc48085030422231c05386c70d7a26220aac57f04ee101400583131a4601bc0aa87090a4606f449384490f7906f6202800b0626348c03781550e120df4291850306be1c2c053835909661c3c4ab815b13ee037c0908663142606f2387c4050016140c1d38219102e110c39c890b145206f2384c98b12561b1e25984168aff1014005831300be15fc21686c71a460b9c110870903aa203441d876111751b1e216844902aa07547a4883b0f3221322bfc05f080a002c6a085dd080a002c6a0809d1a3e139c6d7805f06be1b1c2bf83f50e862122363c05f131212cc224865b05ae1fcc71d8dd0808b31041ad85d5008919c646f81d510991836400891c844f232446e811b119d088641788c90e8623720aac8c911be) (ReplayFast.packedGroup 6 0x130c6c8812d120e2434188815b0fca06aa064c90b01fe03242f9817908a200b40a2812b036a19440d486e919b906a632881a902421f7c7b5851d013a078426c8523131a091c4bd41e18962140429c85d90f8e0bf44bc41a9896206a448a41b5929a0d6c24c880f0e1a36142918ea7129d04ae064812b02f106a651585d882831404243412b88a2080448985491229032601681451b22048469d809d025603247b0890c819300b40a28d91024203fc0bc8451096214040228141036a245c29185390f8e03240c38635121d032628084b11b22048469d809d0256243432887c70f92061c6cf82a508c236440968d3b0caa114405c80c9035208641008913120e1a7c18083110cc63bdc48141a9931616940d441b59b22048469d809d025604b422884b10a02252c4a789470b4a148c18082190192134c29c8903128217143e482070622055c2c48d9f05f2192c331875883531a7c331849e82f3011441c41418a661d1c2638140828b011479b41418dca1e6c343411b992a2fb42398ce6813320fc0ea88cc80970f6c0d24045896601140168ea7009600b404c8ca106c6039648981711219026602580ff0132046c0168045120a231c6c0880f0e2a14141c180e51216020c2618d3105ba04a404e82af073e24341fc81a9085d03966c0880b03d6193c48988c70b8e135c2c6404b82362452022c02d04fa046c01680ff0a660114650836304e21bd402b814500960d4c0ff404b92f22634291832c808b046c04c802d01fe14cc37a80450622056c1bf8057066609c4179804b00f205040d2404581fe011405f835903fe03920a2c94d1296251c0da894e823700b413e811a818f25ec0638952823700b404c80ff02f232841718d911a76140408d8121013a0514486812b12da25c429182b882f3026401680ff055214bc1c18d230dca05e416d82ff04e2198c16b890d0ca21a840f087f885af23344a58947082e240a154c501005a026407f811b07460aa416b85230ca202dc46789570252029c15c42d791be0b5c4ad43a38a020c440ad82710fd2245c48189130603148c4d5890a8553026407f802d0a02046c483865106020a3405b897b11be146c09482a911461db404e870308f60e7c6ab411b8d56252c4a783a31282086422489470a36046a1d1c5230622056c138890313561fa44a2411b8432113c4a2852d07fd0266016827d013103964c680c712b102fe4a6894f0236250204cc0e5017e0264290890e813303fc2f984050bde140c04c86c1131225f4402880b0baa1cd40f582a78d4e19342318b11054d026604c8914865b10144c683a313121e6449e40e5805a09f401680bf01fe039469d809d1b2204841718f4b120a244c15cc5030ba6112429c87c70d86061c20c84db0549078639c82df118d02fe016827d065a00b415c8ca10bde14040dc80f1071a05b407f8947017e25dc4bc89730ca6118c21c85d10a42202c0f085d903d617e429b84750e3a020c2b985f317210cb601682b91b220484171832d194214044b9897b0ca22fdc1be827112690cb607f802d1942251a15cc02d04fa039607f80e5005a0ae4463890f025201c448a42b98a02252c4a688cd1292174415c83d1101620340f587610ec606ec625856281cb039401688c7065a0c446918271121e116c3d68d071e9e245a196c90f037e241a181c6510a061a9c6c084b50bb10bf61d08eb280eb140c03a894312be258c224830319d10b963288eea805b00b448441b18896210a03ac52112bd00b64808f03036201d401680ff01ca0b9417e8c41101e1c3440686d90baa0b4c4858307062e240c074879685fb056c78c83150be63104407870d101a1b642ea864d05a612cc48584c318d50b960d8891485a7110c28183a105a6136420941b19e3a030c01680751a7636440a2809d024204ac48541459b2234ec35880bd118104ae2818443074212c409587c70a72136426b847682571b0c0c382e481cb03fc482407581862432016c0c3028a2434259890f03be140407f853301ca00b4425883f044e07e423e8840805b03940618f1d037203fc299802d00ea112409580ff0a4214041a6846304ea06c435384310c9a1754402880b101a07ac3b08475054e1034196822483630d3449e83070ca20844238877d0eba061c23a840b081a0892095c5f30bde262437f864d05f901d62908604805b17cc29081df0a0205b44a686a70862193439a8463100a202c22181eb12161d8c1538475010600b40d88a31025611b403a40e583be140478e80ff1b220484072883f0c6a0c1c3db81870f061fe423887bb1cf620f2072cd91025a04843ee84890892122c23c844901ca0c1c31a893b0cee1eda245c479129512266c88121120a121e29083030a7111f633182bd870e1b7a0a2c1df057a243c7a580ff096605144e2883e885718d44a742bd857a3d2c06180ff0a66140421586f90be612cc23e8539090e12242188805101607ac353864d16520a9c231890e891326344bf89c51299121e4a38973138a25ea23ec7c50f8e341c6848431131a15344bf44319882364c785442b8a023c746c8812104ea10ac310864b122e2fdc48742bd9e96030c07f85330a0211f437d85ef057a17cc2598539074619342558cfc857b14047a587c50f8e341c68484b30862153415e447d81863c7407f85330df90e661b883988883))) (q (ReplayFast.packedGroup 6 0xdf41a98211087e310c57f8e93053e1dda10bc76b0fee1fe4683876918761b32109c1ff108507ee41a80190829033605b80cd106200647a641b18a6620cc00c88aa819b03340d8824d04a2093444a8523005a06a4072805f1e422234438890f0892128c4c841b1819a05564418019036104d61108dee819b07fc41c40b7801602dc06688df03b6002c4c6800b0182184c01688b0819b002c4c6800b11be02dc078800b019a243c00f81a903f5033605b81db001604d405b81db001622c46c881211b5e002c25980cc826b06a445840cd848e05044a740c18016259a05bc00b016e033406080b6819b283c12688fe8183006400581ff1eb502de005884c80df084c1b681b304d6250c09a830f179200ac1c2400b8182033407f826f019a02dc03785330182002c06d8d1d11b10306066806f0a66030400c89c30291030606680ff00de14cc02f88d90436243c6828daf018214840ef8231109621242518154818314cc46c80ff043636bc68283670181033610b8019019a089c0ee88a0844f03340378942842f0334037894302a3077c41f407b81da0544308807a840f148410b41e182e622a20e8c1730c1d06c610388c48353341401640cd80de06a400c8533019a22aa0d4c0cd00de3c3a066c1a903fe01bc10d802d00be243c69d80cd0bc20dc428f81c7024206c40ef84a9046221242248140836306a41b8851f038e048469d806f043612cc016805f0bc20334487895d0282278c2248880803f007c02f802c835306c40d488690cc602640b6806f0a66086c11983310dbd06c60d4806f040d06a603781a9036207446828149043507460378e18836301bc00c81a900be074448781e1053a0d5c0d881df143e14140fc82270cc601bc29982bd108106c6682801900be243c29085051e0e27bc35c880f0e1a14e40d8895c83c301bc00c8f0e83a322bc0e8801903be212a0e8c06f12c906a601688af035205242f1806f0a0a00b40f041a9805a086c037c06f0352178c0a441a9835205b479341a980de226c072c26b005901be037853301ca006417181a881cb01bc1718f3680df0744072809900de328446341d183a20392037c06f01ca05b405b81db107d01be072826504d2026428e81b31b02202c0f5806f08c22882134c84b03b60392132c0e502da2092072c89b04ca09a475389151a0a0d84072426980323cda132c02d1d4e099444f802d049a22bc44e88ad10460fd43a1809d1a86041a132c02d1e990936650814880f701ec330424788aa112c4bb4245907a077c49842339c4e22aa112c66b0cde27e210ac1290429086609483a1042b10ec16f41ef8742242a0e1c1530f99036e0f781c3029200640ee81d1042a141406d8ca10c2e250a06dc0190a6622ac46680db016d085610a8ca11b4e081a10ac533082a3d8445541c38386129c0f7420783ba25920ffcda70291070e0a4801903fe07bc0ee81490386369c4b241ff99423d8420a40db84d6036a0f7c0191135078644f88a5060e17a20e1c0191c31052600c814882e31f844f3837913f1039e6cf8e7e803300b413d8018818723ec1e288fe8033006413b802c8033030c0168f1d0fde0db400c80c192ca25740b8896280333c74061802d0fde0bb40608e2f04da0db40e1812d03c2091427f853303de1bfc059801901ce1c6c48585b3075a08041d08c9e83df25e40fe85cc83c300b44a3894b129a173c35d880d101e1b6438680b305a6006448580e70e3506f625289c4836f0c3c0db41558a1e05520dac6c9137d06a67a6891082f30d7c13241458a161d8a098c52505b101ee7bf807a8257193c21140c9805608ca05fc34b102902de14e813080170a7400540b38166085204cc16d0979025e29881ee80f70d044fd40458d5e10d2016c901008a00b407f80c9012e02dc2f9809902f202fc48a86530e32203c386802d098612cc095852319d2041408180fd170e2edc5e6807b1cc904ae67686e9122d031e29681bc817f130c4a685f30c9a12cc67686e9017e18c420d4099812e011401680ff121e14842518099018e245409580710bb204843ef851d1e0104ae1ad84a30a421404220864d1016203c0f5870d1a5614e4090844b0fbe14744a340c7805a026404b8045121e03fc2f980b710be20fc03881210fbe147438c880b03d6201425185210bb2194c2318501108a175418182a70c6e2ca204cc097008a243c79480ff01320b9c0388129105d02de4898045016e03fc3268501019220e404b85f308aa031c26184b31991031e48784b30a4209a205bc915012f011401680ff0d560d9409586ef1ec205140d98d911a7618646eb80570cd2048404a809705620d241c180b70366375c28f80ff188a176c48284b3018e112c0a08641121d02de25988510d5606cc69d86ef0c3202541b28dd71b22015c15883490706192c1398353016e084435581b31a761bbc30c809506ca375c6c882b106920e0c62285c5013a08943ad8d07072502de43980b710dd051602280c9025605140168f6101aa1bbc0d48dff14a629542598bb909860d4c377836503aa27f413980571196233c108828d049a0de46cf832e83530114064812b028a00b47b080d50dde20bc78b84b3177220dc2618858828b03fc04c412b922605e422a80ff005a03240a2890505c634ec04e8d91024214042598141121e245c29182190572) (q (ReplayFast.packedGroup 6 0x2e016800b00120a7400c82790d6627d449c8847124a084430089750a3a00ec3ef402d8032015c016805f126100b602b802d00be0062052c37d1379017e01d83b6805b00b402b801906ae11fc4b18051123e02944b3852500be3be44ae40a5842214ac32786011d7e257404e81c5139e26b2028c51906da071c01dc121003d00b602b8019108620f44248067109a14943328802803f118c25280508033006449e803b00ad006600f8019005a0294170867b13190296016803b986a007a016c009130a007c00c807105c200244c385e107321b8449289751bae3114052864b0b8a374c3af81eb0076364200fc02d003e24f2016c019003e00b44c48307017e1dfc6cf8651094a1a942d2853512dd007e00c801f01723654170893e803f0064170801900ae3644096812106e202a428f838d0366007c7778c44803f1aac14e847f0dc602fc3be81870856142404c897a8033006403a801e817300244cc40758da6015a038c00910b5007e00c801f00e202e4060899b003e0df400c80710172030428e87df0242350c04e8d050a4a262403a8928818314743ef812d0d9211fc0d986ab013102e600c8071003e00244cc800906fa14743ef81211a86027468285251306249403ac803094a194416a8353102e10fc26a83210fa101c600c807100ea24f400f801900e201d41db812106fa170c4bc4075853a1bc403740718012007c4e98009127200246c8812106fa170c4ba4019803e11fc00c805f0016259437685de80bf147436481b3001614d47b386f7004e3bcc04c4019853a017c03888830012282c5038535140622cc223801880e330d4005405f803e0a74005805f140e1b2429a8a0311660e8437b85f313de328a02fcd9102422574498850906a9007e00f807100ea275428e87df025a11fc0d986ab1ec2026402f40759a0a01d47b0828280e3002400f80711416283c05bccff1a0a0a12038c009003e147423f81b30d560dc40388a0d0152364405c812d0ad60024506809987fa14a427e809588d610da038c0091b2a26d2037c2ab09ed015e004891080770484365401f8012007c01d806f00ae3a9c038405786c606cc3558d3b1b22195437780d31bae015c04a82b106920e0c369805e80df00240378009013230d450640998cf6002a01dc279007501c63698a1a8077002401d806f941619ec507403b80121de42f08a0c803f007c0378071007501d60048067130901c614e8d91024201c427b80091126286450a89e913c214241a98211142e1d7c0f5863480e31b943f8406f850a007e00f803b100e017c37882aa80bf00244c3403b805a019c4ea402d8012274a00fc965001225846ca8966803327bc2f989ca801726d4004c00903ae077400c8897003e052471383390c1e002c00c800903ba0782005c01f0292006400481dd071a002c29980db115a22ac4588a4303fe34141bb88a1115e3bc444e401f9e4e006600481df003200b402f88590016213400f80d91095007e004801903be00b41c6853311b2002c426805f10b214846d781bd02a10026004806f003d002601d802d04f20064016801f037214cc46c80ff003e06e400c842d003e002400581d50032213424188868013007c004806f83723d32004c01f005a01bc0ea8019005a017c42c8507037206bc005853312062364173884d06fa09e421685f70416112442280090bce192c266406f84d600ee00f801903723c3a00fc03b1e9a00ec00f824d1e4d007e01d821b0292185c4a1860f0242389c19c801f02e6257a00fc071003d00ee00f803b00de00b41358019140a002c03a88df005a017c48785050946056413c842c80eb0064417406f807603940168d050076007c03a806f04f2091a037c02d1a0a006402f890f0a421414005806f12f6128c1038539128e1f1451380b680eb01d401d802d04f2026205bcd0704fd02660168d050032211400c8449109101d60168d050032007c02f890f0a42141400584a90a721f146838903064a3a4c447406f805a006402f8325121d00ee00c801f00de0064016805f121e1484282800b1a0a02644ae84a300ea112c01d4099803200b402f890f1a0a01d406085210a0a2574122844b09460df4103853912861f1468f8d0709c6139c4aa833e80eb0064421406f8cae20ca01dc2070a7201bc3e28d071ea1007e05b803b00ea007c6bf8075005a09e401d80b700ea195c00fc1db003e22bc00f802d04f2259200fc1db01e214cc69d851f06e2027404c80cd1ec209cc3778613003e3114723890f099217141918bcf020e227c74980fd10390336078821b0133364409080f1005a36bc682861300be3c1c487895d1286112c0a04075807602dc03a81db115e03c4016805f0a02243c4b280e5131224f479c815880eb00ec05b8075013235fc078802d085a033407fc26b1409033622a80f1005a017c46b85f70a02082a04cc075007602dc792802d04d636440d48daf024203c4016805f121e148c00582470a0212cc29c87c51a0e05041fd4075807603c4787807501e2086a03acd91024203c40168daf1a0a00b402f807512b900ee05b80cd007607ec05b80cd007603fc7b080990292208413c802c81ff02dc06681b1007700ec07f824d109503fe0aa803b8d5214cc0ff82130c263d8413986ef01fe00b401d8099003e375c414882b104e243c32584c91026) (ReplayFast.packedGroup 6 0x86e02189ee8433337467a8e1d1945044628a8111177e13bc5a5420b89ce1f0a0f4c23f0f41001e02b8083021a01f44d6827704f6042c10d80831216026402b82131726067c0d185b3021a082c03e821d01e20eb44d8890b044a07a410c89ef199e32e464d8bbb088a001a112c411088a258a10dc27700ae09ec1098b930332067c0d187a11842010c1b380b302b1086670581e9058d056603e8079016a39440ac421382161c12105c52b0e0a151208fc0570a8e06640cf810b021a145c1b785451a920ab427684ef0bca08bc04d80b5023e3c4414c865e840f01f403c8e5102e6068c0ffc4e509da07ee2a0805683f3153c79741f1898a076a0f0cdb11135077e29384c10a85077675e81ac836b06d41128a0883b7151c39d854083af0e6c5ae41d5836e2f220e2cd0b0b9106f6760872c8373145461f41b185e2028447d41498cb624842e889788283100c4bb412d85de349c0a0812d0ba605220d7c14712ad06a626280568327099c35a418f9cf2371a0c3c3d3121505ce0cb89a882b33974788415586a22c5a004c009031d0546004845882930024448414180122222099c00908bd04b60048866825700244e340ff8012115a073c84d11be074c4b340db9372030e0e788dc80df12dc03740bf897e149c5e8407f8ada0982037cc8700de35d40dd8be880df321c2df8bac80bf14647164043921e229c05f806f00fe14ac02183070186036c4e78d95121602a42d7805e81b7036c6ca87a512f1036e183832b0ba204ac0dd8328818702fc037807f00860c1c29580c3139e3654469855f0152036a061c0bf00de01fc0218615043a235428485d3094a039c26288d305ca311c38987b2808714ac1a680c301fe14544e78d950a8212844a2894d015211042d285d10752202c4068043128103fe30a821d128e029c2e984a501ce13143a4894481cf29142f785f30152339a061c52b094a030c4e78d9511e623dc2d285d10c9a3abc1d4880b101a23c4021cd9f0e260e1c02140c38c2a087447a85d3018613144798c470fd634247578d9511ed030e52288f70bde17cc125407f817e2414183807f08b61c5c3db83270cfd01fe17088ea80df02fc073806f01fe01fc0618d95131101fe29583bb0dce2c5403f8cff1b6e11bc25084ff025a242c4bc8463043104b6183872303f22044331866f0f0638c4238892e81ff03fc0968d9511f904b62958db711b903fe07388e9060e0eec3738b1500fe128427f872303f22044331866f0f0638c423888ee80df02fc07380ff00de0b8461a898c81ff02fc07380c301b2237a073c0e701fe36544a640ff919a252c1dd8cff125a1c9c4a340e781ce253461a894a81cf23344a786b306ee215440b8d090152064a05fc90f01ce02fc48a40e7920a030c46340db901612b407340c39a5e221440540bf81ca036c05f80c3020e253a061c0bf12920024488851712960f142eb826d06ee215440d8713125a251c4a285f7088a188a05fc0ff020e260405f826d127d02fe00489110a2e1acc05f877d0bae363c0c384a108b6030c47c850905c9041e0048d95122103fe00489110a2e0b8407f85d712d503fe170897d04da1694183893714461ffc05f40db9236002448880db1b2a24aa06dc9230a4a036a072c009186a244206dc1bd124500fe368803f054503360668a3b0c8631c434a8cf2819b192c39b864319c61a6c63940c18016243c6e08d96816f174c4ae40a98c9a19444d240a5971632e46fe8cce813316944db407b80ae00ee28c801f80161e84487400b801636c402b4019894a0064757400b920a00ec005805700f60edc090801f122901ee1db812d02660e0437881f519e21cf42a3403b921200ec005805705c20eec48b406f85c2262a01dc90900760b8448b403b80ae002c01d8288808f365448a403b88fe06cc1b6831905da120400a807a8017002c02b8db1125a015c005803b008e0edc09080671b6202944a740478016015c6d8894d00ae00ec033800b1b62253c0378c3500ae07d46938db10182011a037c0571b6200ec3788d050c2601ba01dc0571b62002c01d8099016e03644a740998076015c00580a9016e033402b85191b62002c23f81b3129a246c4a786ab1b2204b461a809912961c044a340cd80ae002c28c836d038e048468283751b62251c4a785090b4614d426840b79b62250a054c0571b62002c41f403b80ae36c4005803b015202dc06680db19fe0a1206dc9470e86246a066c51906da071c09080b9894a006471540b7815200ec02b8db1001602e405b89ea817336c405c874313ad02e62878db11b2a14641b681c713de048403f8d2b13da07ac2e7880b0d6902a602b8db11b2a002c4a6403b80ae14ac6d88d95001621f443a83510076218c054887919fe07144e7887b10ee17442d289ad013a374c3ae87eb133a187a054c0571b62002c43e83510076218c28786dd18820274405878903d604843f68d2a8077015c6d8800b10fa14641b68d05038e21e43f681210a1e1ae4016c4a5003307c40a2400b801600b400c86210b9500b6016867b0075017e2568e7e807700b400580190a6a0c1c32785cb1c5612941ba85bd1016039c499402d8012002c00c8e590b95002e01d800b0da600b2028c66b10fd00ee005802d0032210c498864f0076247c108860112ba33fc4b3837d0cca215201dc01900a2)))) (q (q (ReplayFast.packedGroup 6 0xb3a0eac27900ea028414880570de609f406a82a3176904ae02b86f30c7904a616781e28147073446a40a1825602841398934814309e413e86d301aa1bcc7538c351b0e07540e6889b0982032448785f302520df40ee80a101463b544ee41dd906e27c43268bc2825304a441b89f283ab1b4c47340db81b609d448940db81b609c448441b786b2359206dc0db0d560dac156800700ae09d446385d3051e073c44d830f036e07540ee81e7098a088c0b983c10eba34da156c0071201036e003892904e20ab406d889a855b09d420280070bde09c402b85d3034a16cc1e08ef51999069629484c51b1e0f640ed402d805a12620c9c1a5034e0bfc0c9428d86ba0d6c470423b8f3a0a920efc63f0ab506fe11d8e2a833b1304021404f833a015c02783b7118e0ab402b804f06220bfc483828d055e077c0df890e855f144c48a42ad809e0c4c48242ab847e244a14fc04f047e16cc02b83110346243c15586eb0b0a0a7c0b9828b19c50aae0d182978a8e015a11fc04f00ae068c6c3421b8dce11ba0f4c5270f56125a058c84503a62572027c0b1009e071e41c890903a6231a027c2ab0162015c0d18083055a013c725821b022617cc0cbc197038e32347028cc8838f0a746f18c96832f32d464081871959038e159824b191902ce2948a3c809f0ab402b8197009e0c5433e81e8809f0aac0418057033a01f41d682ad032e068c3d085470f56145c0e385f3062a1bdc05a829704ea038c05981670ffa013c2fe823f0b010ab602b81970346363c3d58f11016a038c38242ab80ae068c57941c79e221f3418a41739dea244a058c0570182067428c81c706661e240d180b10f5605ca154c2450fc50a9e1de85a682a30ef40a84133877a04ca152c3bd07710a8e223890a8543114c485429f895a242a14ec3c71215092e1e1890a842b144410a4145894a0512094c2f1025100061e4800084670c341254231846608c20f4c4c103d104b62e2812c83ab0c3c0ea40498792012203fc62700fd05c61b98170853336dc02b42899132015a143c6e711c50a0628c878900661d3a133c19f03461192107c57112a107ae1408007050d071625c890a81f307145e580f916f507160828a488363083c6a4406b80d6242a0a2c9bd028a1934285831f03d62022064c057186a015c1af83130de60e7419d8db101e203240d8802901e2015c6d880d50a8e07140cf8ebc838b03f407c8b3281931bcc237835f06260e7419d8267121609cc12c81f91eae03220d8c0f101aa0e9c5cb4181954e0712094c1b113bd022e4728129133d00560d68181113500460088015011509fe51983ee840f081c09a427b8b32056213bc40f1cdd09be15b890a84db1ebc02b42698b66056207fc1cf119d00262bb80f4800303fc00487a90002385a028c05110b1099e3ea8f5283e30fdc0f8890a84c30ddc1304265818a2e842058ba284c3149433584af1a1d085e18484af0cd6149410b425184c233d41288d0084c30984345869719dd098667b868d19c909463488cec849b346402b40a38146380a014c3a70051092e147837f13b108161af840684031bb424e41fd8de611ba0b9c07902e507c60f8820103fa08145b74247920a04a446342458aa60a820c9c4a10325090e28b8056829314541fe845c828305240a0423f8c5217ba0d8c21d03620ed2119c17f02ea2f52118cb4702de2d42044c3ab1c2a0222115cae71b7501161568d49008a1f3a113c375120508866378c5f081e2e92103c3f10b65081610083c9170908060f881fd07be0f1c5b841fd87c60f8410241f1879a2de41f283cf1951071620483b082b30fcc48580c9819219cc1ea878a800f001c02b41538516219208fc8db039e258a088c3ed0f7d031662a8c61081a2e9a04cc95d039e2352003c82d000e09dc120406f921616cc110406d89d62b9a003c06d00ae363c037806d000e0fdc1f8857114ee2b9a04bc5290d4607c2037c09900ae20b4463806d12162bcc6c78517012e25e422283a100dd025e13b806d12162bcc6c7890909fe001c13d826d012e07f42d982210b9a13c44a340978402025a036c057098a0264036827b0b66001c08f80c5078a13c42d280c8818b015c260882d0221026613d8912812f11142e781c480db09dc484827b1226047c2d2805704ee20b42608043053a09ec262811f01321bdc29e85b3000e05b410e80f102a61d142788405018a01b404b8ad7145901b60028baf16f60084036415384f6015c262811f0b66001c064409786ce356c04b85b7045e137204cc099023f15f402b4099800e015c2628f6704f616cc260882d0132010c27883dc8133015c262827704f6001c08f85b3098220b427885f30436026467a411f898a28fa064c67301920f5c1df8b7081932d9c1e58c7c800f015c00385170f423084064811180860562064c007023e020c03e82070192067c08840c9840e015c003836f1b2a042c086808300fa01e413d826d04ee076c10584ed09e619e405a8e511cae3c440a982c107160322103c057021604340d18207041619e210ccb49075a345c2cf415984ee2422088c27b0b660dbc086822b0f96090c70584e1121624341008411088a244a003c057021604340418c2100fa09ec13b80070b661bdc2a384c10346067c0cc8111075a089433c821906ce056210cc5f304360862112c4e70fcd) (q (ReplayFast.packedGroup 6 0x258c4b3847f001a05b402b881f09960fcc0f185a10bea06f200cc0570c2e005c05e8d950f1a043400680070616244c00c892b06ee109c2d083f31de9006602b80171b2a0034185834d02a9005e02b805f0242005c05c8914802f0274003891f003226e2007c5c500ae185c006809d000e050405b8d950b120c2c489864b04c224ac2e9897a801b003400b8912801b015c00780430a76027430a81eb001a03a432e404380ae3d9c0064017801a004e1fe80570a523d9c31b86311ab6042421e400f80ae2bcc006c89b001a004c007807900fa001c025810d026a00f406b80170086056c51a404380fa010a025c07d00ae018408580890087010c04e8007009502263d5815b044606aa030c061021d01e602b85470c72069c2d9406f9212243c48a80d9122d012e472899f1366263c3d289b0801f226c009800d011201e402b84c1001e010c0cd81950096131404e806f0096015c26283ab0b7e38542bd810f012e015c29e853b098202746ca81c905320914199833103d6096c17a408991360034009804b00ae1314044853b0a7a1efc0ac88b3075616fc70a857b021e025c02b84c1013a36540e48299048a07ac12d87fa8113226c00980788107020c6f18dfd16d5020e5bb8787190901e602b8d0d04da025a037c08b04dd012e02b84c1098a128404e810d033e1e2402180a711c9004e006889b000e0a3c1878013010601e40258199033e044c45c821106d609d42f785b302e606ec6668c991bc632da025c079021a042c02b80070f56082c02580b5025e070a025c30f051e026c333833d066a3af40c88ea08027226c0068013061e015c0d58157002a04bc10580b28027226c006830f00ae078400384c51e66012c13a801302b21314187828f00de02242cb827d03f10226187828f1eae16c41988ec7032a0bca009c00704f6056410680cb0025012e7998268801f06543cf8788801b226c025800d001e015c28b81a3098a0274003831500de0dac044815882ab344c48b406f8f7e07046a5400f801e226c025800d00ae130426284a1000e0554037890d122a17544ca850f03de118c0df406f813a001c03741558342068c02b84c10336131417f821302aa235c46e83a9119d055648a850d0c9a064c0aa817304ea089a04bc057013a001c0ce89b911a2257448f8d311285003e0258057013a078418a400d80ae207c44d800d001e015c1058347013a025c3188e96801f015c725800d0096226c00780570a4e02740ed87a107b207aa007c1a500ae151c17f809d04ea08fc58a86390c6e05c409a83ab0b6a000c00789bb0cda269a0d2c05705fe02740dd8275162a05c404e8007001e01be4dc89b10baa263a007c007055a0e3c3be8d0912023abc48a400d8096226c007809d00ae0a7c2a3800d075a04d431c806e801f012c02b889b013a020c2a3800f026a18e40d2400f801e020c2b881f08427027448441a7813a015c0d2c1a503d5003e04e80570106003417b83f0801b003c00683db034e04bc18a41b5836a318205bc91f016e258a0ddc007028106d65af878718a903ae00a8d75026901f640f805680c3015c1098d8e8097226c132804b00c2042c03e8056814f0274003891f12ba250c4af81ef08c6085203ec5290e0a078c318854480c3020c086806100fa067c08980570f12001c2f785b302e603ac48980a711a903ae04e8f1917b501f604e805704262e4a030c0570a2e363c0cf810d010616cc04e81eb00fa001c0b9806106d603ac133406180ae3654341810d1a76027402181b511ca2ef40dd8bf0809709dc44d826500ae018426285b3009506c62ab854f083e06c2157c1531615012e025815884ef226c02b826500c21314025824f02b1012e1d68d750095093e02b862f0c7208aa030c05700c2151c0b5c63903e1018644d826500c205ac2d981f082d7015c28c809d07e202f45c940618356005408a816b00c2001c127810e84cb226c04e826503d6015c260852703b60f643d0426580ae13042a386310c72099400a81350ef635d2132c0570982082c2938e088307060c4ff40c5818a09dc13242ad869e0d3447040a181422e2213ec3311acd09e603885b284e7027413c8273048109e602b84c102b61cca139c51900ad088e6de82e91e750846187828f11720cc446141e798be313c1258c56823b04740b041dd897e10a20eac42500ad03b607681490b6e11a430541b78b6a16c205fcbad1666027c5d7403b80ae03c401d400b8016243a058c0b1017e25720c1c66f0cd628020a8c1510549059e376805682a31c44099412b881a0002092c189113503263888150817f0e3446a80c111360764422409d849a001c13e80bf028203242b18057055a04941ad82111896027405588c7036e2432092c761101a310448640bf800e240400380c919420a3402b89a1060a158c48b85d106fa17dc267861f1dea02fc4638725100a341c744890e81e709141c440c9849a2452053c3c1082100b6092802c8027004c087407582ce36ea038c27d00ea01c43798f6704f209f403a80710da60354379884f1062215c05380c91a4e03cc42f40c98c5609f403a80710de608aa050cb7b081e2cd203ac0570306015c0958279014201d4148827d01aa07541518b3300d6226c61a80c901521d520eac6f300ea11bc44d81cd118d04ae139827d00ae1bcc0ea812b08de) (ReplayFast.packedGroup 6 0xa5c08a809b048604d4319856d0bfe0fc42d541c380823582049c1c303920a7404941c9989e381462b41c398b231746f18c5080af015c6438c7b0566324a02bc057194e092c66340579bc63874659404b8096015a0dcc1b900ad003e0078056805b00b402b41c1916e015a0dfc6cf00ad010e0218056837b086c02b41bb83ba015a0dac1e900ad06ae0fe805681db03b402b41a78502015a0d2cabb00ad06861008056833b274402b41498292015a0c9c22b00ad06060c0805682f3089402b417791da015a0bac6db00ad05c63bd805682d3162c02b41639166015a033c06700ad055e104805682ab1cac02b414d9b0e015a0a2c5b700ad04fe3b8805682732f4402b412f8812015a096c3bb00ad049e12e805682433d9c02b411f876e015a08cc1f500ad045e6fc8056822b1e8402b410f9af6015a086cd8900ad042e6938056815702ac02b4109962a015a083c4f700ad03fe214805681fb37c402b40f9954e015a079cd8f00ad03c6362805681d3107402b40dd9ab2015a06dc52700ad036629d805681af130402b40c9897e015a062c52900ad030e3738056818314ac02b40bd8de6015a05cc6eb00ad02de2a28056816714fc02b409d8a7a015a04dc51500ad024e0c38c4c810f2bcc02b407d856619645c0407980ae14a432e825f0b6d01466ad8056804b0144012403b981232742428c7c802f005c03c8856803f17fc2c84019803200ec44d8071003e03c403e808f0b6605cc5a68b8f02ee075a03ec0f10032015c1db80870156024c03885b302e603e200cc0570a32102400c80399a1a015a00cc07100ae00ec04d80ab046a01f405b822d1a0a226c1db812100721464033801f012e03c41b181b3072a0e6c29d80b300320272059c0f1121e02d434180b917ae02cc1458c148033019400c858301ba053c13d40b79a0a0edc0558039022a058c0b28ceb02f200641f940a7848a397a04dc0570a32363c0d9836301e2025c00f805701560edc03385190076026c05380b7061a0e6c2f98a2501522e5205bc37f00e235f429d809d00ca0a3c07940a7813600ec0b2809701e2243c02b889b076e0484055803900ce007c03e8683014e14ec05a80b701730a2c5a740b782d22f5c32e40b5828e256c0a28958814f015c078807105060e0428c80a719e102ce341815301fa2f1204dc0570a32102200fc05701e2146404d801f1135026e28c806b0812146404d80a7873636ea04dc09b02da059408281750312300a04dc06b02da02ac1db851900ce025c1b181b306fe207c25f890f01360e7429d809d051e0194122876f029a0b0a04ec039027e15bc6758119022e0bcc7bf8e4509fa094c11c85c11511026e090830d0133241448a891706ae193c10b40978a3e022c6dd805681171bc402b408981920a92041c57714b901e61e0801710b901d606081c680c3015c260815b03d1012e5bb84c1196237ec041804b197a3844003803d175604046fd8cbd0ae2216403085b11bf632f42cb8595198a0a1c335886080c31ca42ca85b680972ddc6fd80831ade32f2023c0590475010e25f8794805b1bac7474025825a17bc0014019851e0c341af8f1f0409004e44d81d9121100360068012802f0a8415189c88027322c6558e0116f9003e37188b6801b00346f18dfd16d1003663f878716e5001e007890f000e015c29386b70049001e02b84bf004e001c0e880130032003404e811e8027004c003c0170032015c25f800d02da02740038047009600b44e485ef0d6601d403080430b1e0c6c06d81ea80c3015c25f8007009600b46fa806102b101d602b8007009600b43ab85ee805b012c0238057001a05b404e86370059012e03080570a4e01d401285190a8a012c31c81588097011c012807900ae149c28c8545036600340b6809d0dee012c1b4831b0e9a29bc12b81ea8097012c0234079801a05b404e8ea5063901d602b84bf001a05b404e80430481018602b84bf1166009202fcb31081e2dca025c00d02da027418e404780ae12fc0238d6f02263ccc6ba83ab1c2a16fc2bd804b0442017c5ac865918ad017e6fd8b2f081e2d7a025c00d1346049c3288bdc808f006402b84bf0a4e012c627804703de003404e80608097003404e804b00be0186021809880bf0434085800d013a001c02b80c500be18dc315807480bf047c69d85ee80972434489800d02da027402b82410a32151431c8637036a102c5ab8dfb18a5006604e8615003207aa023cb59189e380462b4043801a05b402b810d00220a0200cc057097e3bd400c402d863609cc61b4019802e015c30a84bf0b6600340b6809d0032317c120831d0c2e04e448681ef1911006602b84bf078203a47ae83fd1219005e04e890906160032007c057000e0274006800f04ea084c009804308fe05b4016801711da3c640b2831b180e051c07f40178032005a016c6e70dda00b40614043801e004c1098275001a001c02b867b186a2454016c3510616344c495893f062e25ea012c00d013a05b4120401986160ab4689400f804a003c006809d000e00644dc88d1051a00b200cc00f0032231a012c213001e0034003830b055a344c00c810711bd00660e7800c802f073c46f400f801e241402b8213001e001c006830b002e245c02384a70019005e17080251a25003e02b809d0c2e1e34084810d001e005c6ca80bd0032))) (q (q (ReplayFast.packedGroup 6 0x1ba002c009000a185414b82ab02d50026013803d000a003400487f5002900260f88037075e15ec00480cc807b00f400380371cce04fa01ec00503e2061c70f4027800a0642006c0db01ae04e4013800d02c6009c00685fb01ae35bc01e80c3000e0eb409680ef04a2055436b8116807b003401383ab0bf635bc03080d70b6a094406680bd007a13c418a403d801a018401383ab0b6a001c0148027001a17ec6b780d704a202f40b385bf0226001c01e8f2b01620a8c14880be807b2ce45db809f1775009e00680d700ae035c0a68083037206840068007007e04d2006c1a9001a009c0d6803b83e20fc40208092804f06a40ff8297037a020479d815b015a05f2006c1a9036a013c0d4815b07ee06ac01f8314801309140bb8e40800b035c003890f001206a4002809b1d6a04840cd8145017a0564314863b01ce00f40288245076100161278009000e06a40ac83ab1c2a17ec6ba85bf001a001401382b31bf6040c02f8856804f003401380a10f1e2cd2013c1051bfa215c2078ba8800b06a400481590e8a039406b8007001600140138b7b199e3cfc5d78a51043e1fb40f988e0804f00240d480d7007619645bf868b004e072201dc0090352035c656868b0096009e0ed80508013033c091809d000e009c004813f0c76051402d860718ed009e0038123019e023401380c301ae01c40cc81a90336243c073803a804f027406181a9004e035c12280f5027e0ff461f814500b613ec14d408d819e048c06180e50346067c06b81a901c6091407a876f03360232071c0cf0246030c06b8007034601c448780e718ca038c6ec869d0221038e0d480d700e2243c06180e70336065a067c1230186001c0388179019e038a088c69319a1038e0eb80d7121e06a40738111032d033e0bc81d70246030c07280d70346067c0d482450ede063c046c08d019e038c34c8473191105e60eb81230186039403880d7000e06a40bc82450ede064c0c7c0d7018606a415441798352035c0918007018601c4487819901ce075c088803b82f20acc6f1803a82f3320c70e8cba824705e40038071024606a406b812103ae243c07380b103de3292091c17902460394003812101ae09143b780f500e206a40c78193836e3cac15180b0831f18bc0c94123824605e63018192824705e407280d7000e068c038890f033e06a409081d70246069c73c8263031e039c0cb41a7858e3c540ce41238242075c07280d70346243c0cc81a90be6048c07285f30242075c0d180d7035209140c98255034d048e14a868f0245069e06780e30d32334a0cdc1210f0a05120cac243025d048e6518cc31bc6337206cc1af12f902960e18c1080fb073457785b911a900d6605840b182900460088035014a001c248800b0e8a071c08782050be601f205dc0c5086d02960ca84ca80fb045405480a480a301f46688b8d1bfa32ea01ac0350022014405d80d71b8502ee01a801107b601461d68b4900a100d6003801109221d14383803d024616fc3a984210762154c50e8027034e00d472980c101b202ec0b281c10336065416380a902a6073a01ac745068606cc19b8165043215e401a41a78e8a035c246834303660cdc6f38219059200d60548115160d00460ac819905f600d445f801102c2074400882fb0062069a0e8c08d1136047c10282be811b074404641dd8152333a0e3c00b038d040e1598103166107260f081c903ba37f45c741e199a632c432c8b8283bb0acc0e440cf83ce033c6f18e1d18b5076e0618244819f314c1598c4c801b076c067800c83b7076c5b98b7d05662e220edc1db1bf637f465b41db999a19646554015841e0052067c571075615c4067805083af0fa408941d183a20acc70e8bde83a32f9c6f18be280fb01f45ba8dfb195d073e660807d19e5072665e8dfb16ed06460c88057052e18b40d241438486050a0e1cc0d1bc6305a0d3c1a70481039e00580e681c7038c0dbc1b71c3a378c65c41b799020acc64d408d811a2faa071cccf01c632b20cbccaf19a2092c64741918b66015a046cbe504962f8202bc08d00ad03b6018809b027e30fc02d8c770ada13ec07640e78cd6039a0c3c595028906060d581710102035c06d81ff02ea125c0ad817d81b607ec0ff83ef01f216d424a417181ae036c0ff81751472125a09bc0d7010d04d605881ef0be61d440548c96822b071c0388172815b18b40b8408d815a05f404640ad815a0a740c38c7c815b32247028ca8811b015c70680ad18f100fe06b80db03fe0a5c24a803f0ae218e445a403f81b6035c0ff8495052e04d4030803f1d8e16d402780c3040d00fe06d80d703fe125414b81e501060234061803f0b6607b41f8408d81b6035c0ff8495022a090c1688597026a018434086470b620fc402782c7058a0d9c046413580c2035c06d813703fe0a5c24b84950322165c04983f10b66030c0db40938ae20602041c0d7052e0454121809b03a2045404181c301ae04d406b81ff01b6020c0c884968107020c2ba81cf0392013c08a809b0486024c6d28ddc8127382c0e440838392013c06b81150136020c121829703a20fbc0cb80930d36015a0e7c0d7022a026c14b8243039e0746319801e839f04540e480d70136020c1f782430be602a40cb41c981ae045404d81c91c2a0fdc0e4857701ae0a5c0ff80db0c6622d424a41c981ae) (ReplayFast.packedGroup 6 0x47c0b683b30096001408d400782da00fc00f802d00920114019813b01c2001c03385830376000a005c00b004200b400a82d10c7e3c4c0df4021803e00b400a82430116010a00ac01f001600bc31f80150042160c7be877501d1008600f800b002a00bc0b6805d012200d41024015845200f2005c16d0016004c00f81270016000c06f824d0be5002e005802d0192126c016816d023a0052005c02d003e008402a85f301be057400f830d06be05b400c803500162f2202ac195005b05b4016403d8be61c7c1b2808b0285000e0a98002804b05b4018401f804a2422002c005003e00f200cc01900790076002801c80a70a8401e405180d600f2027c0050281001e003814e809b0e9c01e404b800a17fa024c0071449011e00380d0808b001c1bd403f800e3b4a01ac007010900c60028aef007900b6003808e805300142f74027839a00f2012c1d90079008e0e9803c804303240af849a803f01f444d401d848606c2004c00900c9006e064827e8017002c756401781923cea00ac0c91b79004600285b2801b001c03d4001800e00040a38609039a233a001c003000e003c0b7890f028e18240e688cf012e02d2001c0070d0600240b28a7f14fa003c0018019001a052423080870942243c0e6803f0262233a006c68300120594007800d005a009a006c00700e21a0c00481650006305400b8019002a00442268c1d001a00845a78bc51d1603dc5cd40158032028c0074003800e01c442e868300120594007801f003a2d3c00d809b018a29fc0018c1d07d6001c07680dc8007305430e80031c1607ec00a8bf8803f001c341800902ca3054038885d10ae004460e861d0c3600040018c250116009413581f6803b0314341800f013600a40c48c04803707142658c1880231a0c0048165182a00440008007000a2174045801f0006173c42f4011800e00140048165001e006c226869d002237dc543826b0251006e341800902ca006c0a98105169d006e34181531829004e00387b4800b01c40028007002620e2008c683139203640c180350005003e004889a8003305c09082970002003c5a88dfb0f0e307c6b78c0c801f000460880a505661fd460f400181920114606801b07da307c608800f0002102c2068c23173a00c4003823d00ee034c200819c801f30442c380c50c2a187430d8c23184e123c70580070eea2fec6008049008e2164166866f1856166c34286830022390410186d7001d006e5a880451822056400d8007003a2f1c0f180fb0c5e217200ec01b009a032c6008593020a054200dc615000e005c00e8c23052e01141f68c0d18222d4420585670046215c00d80fb1802032c5e3401d818a007405984e7048601fc05d401d8ada001c00b80c5008a0fb47078c0d091e2d4402a85ed047a08dc5ce801d17f5011600583e911360f9c60f8c11182e2d440828231008204842ce83b317f615dc15a861d184500fe42681cd11bd00462dd8010805f18fc07e402d87360a5a014c39b016d003e00781570bd900462ba81de8017001c03a8009809e0114003804b0352001400480c10172043401685f301520d8405b809b002e17bc0a08cd4801300bc027890f009606a4002800b001200fc2d981730022037c2f980a91836121465c4009809e012c01782450ede06a400285b300520b2c005800702e600440a28017075607740048582807f002c1bf8045000e00a402581a9005e00144cb85b302e6014a005c04b0016001c01f81a9022900fe017804b0d06001c0a98029035200140288645007e014e5868b0b00a6005c6684053818a05241fe809480a3012c0d480050b6600bc341815319a2001c02581a9000a04fc00b404f800e002c02581a9007e045401780f1021e054c341808b19ed01160038029009606a4017800506260c442d9839b07220e5c1418051048603c4085822f008a05cc02740518626012c002839b035205cc2f980a90b6633d2005c02f000e002a014c02f005209c4005402987020014014808b04d635dc0908106809f1a0c157402980f200a201fc04b035200fa014c271000a012c0d4801704d60354014404b81fe012c12f81a4809703cc0ba804b000e00140778259009e06941f78dab01f1013e6d481a4805317bc01481411761012e0f8803f000a01b4079403f800a16ca017c00502e200bc01f802f01ae060402b403f826e0604089403d800e20e2017c02f0736035c14b402f81ae021c06b80eb01ae06041fb4027980a063460c4025811602f40938024804330540068b4f07d2302c607802102562e6a010cc15001a2d3c0d48466802b303c2c38565002a2d3c1f48c0b005e00840c582a70f4e10143ec87d7173635746cc8e1b00a608746e48bc4804300545a783e91816303c01782490006161c2b2861b185630943ba8bff003600845e280530f2602bc6ae814b185100863ba8bff00b20224202840d173608f46e44015981e161c2d08069001a008403181590c2a187430d8bc5000630ac612825f0b7631a42bb8007173604041d2821d050a022c2f5400d801a2fe40138014801b01a40068c290ac237ec01382a70b0e303a013c1050fb619240998dfa802b0614607400d969e168400a82bb08662d3c6fd81a911360c74055813d0019005660e8dfb03520494602400d969e05fc5e940099d1a0562002c0050352042414481ab001a)) (q (ReplayFast.packedGroup 4 0x47c0054001800201440038005003e05b401880531dea09e45bd4001800a004400f80010172022c0098015003e000405c801300060024122828f061a001c1af808b02da3b2c3b78dad0586160c6f582eb173d00561af834509d200ac0978003061a029c0044013803e05b400c813c8023032401d400182da000409e80078032007a000c039000e0044487801f061a05b47658d6300010046090816d003e001c7658dad002209ac1198001121d0046003816d008e007c7658dad002203c408c801d0006098c0044011800a0134027802917322cdc0bd8ba68017009c4634007800e01440028011171e3bd40124007800a05b4003891902d1001e0028007008205a2003c16d1e8a005a002c16d007e007c005802d000e001409380130b52000c0b081d48027007c0058119000a049c003811f005a00540648021121d001600f800b000e047c08c8005002602a4487801b0172008615f80988037091c5fa4013800e00140b680130016243c00f811f0b52000c05c8000802b007c08f84bb001604640b68014800b007c003811f0976002c08c802d02da03240028015815201cc5f74005805a032400f817502da00fc00f8007001616a40b0835f005a001401b81cb0526006c34040058b6a05b401f8161005a032400380c7010e12ec00f800b0232) (ReplayFast.packedGroup 0 0x312120004002800d1135001601188c68007003c000c01f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24921 : (runProg 6 (evenMask 217) (s24921,get4 s24921 0) p24921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h99 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have good : Claims4 f s24921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5704,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7331 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z182,Z4855,Z182,Z182⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z6292 u64 64),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2197,(R Z7738 u99 99),Z2197,Z2197⟩,(R Z3047 u124 124)⟩,⟨⟨Z366,(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),Z366,Z366⟩,⟨(R u60 Z1417 60),(R Z6652 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7852 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3317⟩,⟨⟨(R u16 Z577 16),(R (R Z5302 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1581 93),(R Z6861 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2574,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),Z5988,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,Z7390,Z1957,Z1957⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z261,(R (R Z4924 u15 15) u79 79),Z261,Z261⟩,⟨Z1321,Z6442,Z1321,Z1321⟩,⟨Z2242,Z7761,Z2242,Z2242⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z459,(R (R Z5213 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 Z1469 29),Z6692,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2383 45),Z3357⟩,⟨⟨Z607,(R (R Z5342 u20 20) u84 84),Z607,Z607⟩,⟨(R u42 Z1723 42),Z6982,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2628,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4772 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z6064,Z1140,Z1140⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z7545 u64 64) u104 104),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z287,Z4991,Z287,Z287⟩,⟨Z1354,(R Z6536 u99 99),Z1354,Z1354⟩,⟨Z2275,(R Z7794 u99 99),Z2275,Z2275⟩,Z3205⟩,⟨⟨(R Z510 u106 106),(R (R Z5235 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1493 93),(R Z6755 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2483 u80 80) u104 104),Z3470⟩,⟨⟨Z715,(R (R Z5380 u20 20) u84 84),Z715,Z715⟩,⟨Z1820,(R Z7030 u64 64),Z1820,Z1820⟩,(R u113 Z2726 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4798 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z6178,Z1186,Z1186⟩,⟨Z2083,(R Z7707 u104 104),Z2083,Z2083⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z5073 u20 20) u84 84),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1392,(R Z6596 u99 99),Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z7820,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3292⟩,⟨⟨(R Z559 u79 79),(R (R Z5263 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1528 93),(R Z6839 u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2524 49),Z3531⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z5502,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1836,(R Z7249 u104 104),Z1836,Z1836⟩,Z2775,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5742,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1930,Z7356,Z1930,Z1930⟩,(R u103 Z2827 103)⟩,⟨⟨(R Z190 u84 84),Z4871,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z6372 u104 104),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2212,(R Z7742 u104 104),Z2212,Z2212⟩,Z3051⟩,⟨⟨(R u88 Z382 88),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u60 Z1429 60),Z6664,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 (R u42 Z2334 42) 45),Z3322⟩,⟨⟨(R u16 Z582 16),(R (R Z5308 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1594 93),Z6869,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2579 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),(R Z6000 u104 104),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z7395,Z1969,Z1969⟩,Z2868⟩,⟨⟨Z268,(R (R Z4931 u15 15) u79 79),Z268,Z268⟩,⟨Z1330,(R Z6500 u99 99),Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R (R Z7770 u99 99) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u42 Z478 42),(R (R Z5220 u15 15) u79 79),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1474 29),(R Z6705 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3380⟩,⟨⟨(R Z614 u80 80),(R (R Z5353 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1751,(R Z7003 u99 99),Z1751,Z1751⟩,Z2660,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4780 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,Z6078,Z1161,Z1161⟩,⟨Z2044,(R Z7606 u104 104),Z2044,Z2044⟩,Z2942⟩,⟨⟨Z291,(R (R Z5058 u15 15) u79 79),Z291,Z291⟩,⟨Z1358,Z6552,Z1358,Z1358⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7800 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3211⟩,⟨⟨Z532,(R (R Z5241 u15 15) u79 79),Z532,Z532⟩,⟨(R u93 Z1499 93),Z6766,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2487 u80 80) u104 104),Z3491⟩,⟨⟨(R Z721 u80 80),(R (R Z5386 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1824,(R Z7087 u104 104),Z1824,Z1824⟩,Z2737,Z3760⟩⟩,⟨⟨⟨Z141,Z4809,Z141,Z141⟩,⟨Z1200,(R Z6202 u104 104),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z7712,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u103 Z336 103),(R (R Z5084 u20 20) u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1396,(R Z6608 u104 104),Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z7825,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3299⟩,⟨⟨(R Z563 u79 79),(R (R Z5268 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1532 93),Z6843,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),Z3564⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5580,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1859,(R Z7265 u104 104),Z1859,Z1859⟩,Z2781,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z5757,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z7369 u64 64) u99 99),Z1943,Z1943⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z195 1),Z4894,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z6394,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,(R (R Z7747 u64 64) u104 104),Z2222,Z2222⟩,(R u60 Z3060 60)⟩,⟨⟨Z406,(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),Z406,Z406⟩,⟨Z1445,Z6677,Z1445,Z1445⟩,(R u45 Z2338 45),Z3333⟩,⟨⟨Z593,(R (R Z5317 u20 20) u84 84),Z593,Z593⟩,⟨(R u88 Z1637 88),Z6875,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2590 49),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4752 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,Z6017,Z1131,Z1131⟩,⟨(R Z1974 u104 104),(R Z7523 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u88 Z2875 88)⟩,⟨⟨Z275,(R (R Z4936 u15 15) u79 79),Z275,Z275⟩,⟨Z1343,Z6508,Z1343,Z1343⟩,⟨(R u42 Z2253 42),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z491,(R (R Z5224 u15 15) u79 79),Z491,Z491⟩,⟨(R u93 Z1484 93),(R Z6722 u99 99),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3417⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5364 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7011 u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R (R Z2678 u84 84) u124 124),Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4786 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),Z6094,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,Z7690,Z2048,Z2048⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨Z295,(R (R Z5062 u15 15) u79 79),Z295,Z295⟩,⟨Z1369,(R Z6568 u64 64),Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R Z7806 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3242⟩,⟨⟨(R Z537 u15 15),(R (R Z5247 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1504 29),(R Z6778 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨(R u16 Z790 16),(R (R Z5408 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1828,Z7165,Z1828,Z1828⟩,Z2749,Z3765⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4824,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1235 88),Z6216,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u42 Z2152 42),Z7720,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3012⟩,⟨⟨Z353,Z5115,Z353,Z353⟩,⟨Z1406,(R (R Z6628 u64 64) u104 104),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z7835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3306⟩,⟨⟨Z568,(R (R Z5276 u15 15) u79 79),Z568,Z568⟩,⟨(R u93 Z1536 93),(R Z6850 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2551 113),Z3572⟩,⟨⟨(R Z908 u17 17),Z5623,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1866 u99 99) u104 104),Z7281,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2785,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3883,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1088 93),Z5865,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,Z7381,Z1948,Z1948⟩,Z2843⟩,⟨⟨(R u65 Z232 65),Z4911,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z6416 u99 99),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,Z7754,Z2238,Z2238⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5208 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6683,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2359 109),Z3351⟩,⟨⟨Z600,(R (R Z5335 u20 20) u84 84),Z600,Z600⟩,⟨Z1645,Z6927,Z1645,Z1645⟩,(R u113 Z2605 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1135 88),Z6036,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z7541 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,(R u88 Z2884 88)⟩,⟨⟨Z282,(R (R Z4948 u20 20) u84 84),Z282,Z282⟩,⟨Z1347,Z6524,Z1347,Z1347⟩,⟨(R u42 Z2257 42),(R Z7784 u99 99),(R u42 Z2257 42),(R u42 Z2257 42)⟩,(R Z3181 u64 64)⟩,⟨⟨Z502,(R (R Z5230 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1488 93),Z6728,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2456 u64 64),Z3452⟩,⟨⟨Z671,(R (R Z5371 u20 20) u84 84),Z671,Z671⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7021 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2682 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4793 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1179 88),Z6128,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2052 u39 39),(R Z7698 u99 99),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z299,(R (R Z5068 u15 15) u79 79),Z299,Z299⟩,⟨Z1388,(R Z6580 u99 99),Z1388,Z1388⟩,⟨(R u45 Z2303 45),(R (R Z7811 u64 64) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3258⟩,⟨⟨Z547,(R (R Z5256 u15 15) u79 79),Z547,Z547⟩,⟨(R u29 Z1508 29),(R Z6831 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2515 113),Z3506⟩,⟨⟨(R u16 Z794 16),Z5434,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1832,Z7241,Z1832,Z1832⟩,Z2762,Z3794⟩⟩,⟨⟨⟨Z172,Z4829,Z172,Z172⟩,⟨(R u88 Z1242 88),Z6268,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u42 Z2159 42),(R (R Z7733 u99 99) u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3041⟩,⟨⟨(R u16 Z358 16),Z5156,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1410,Z6636,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z7844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u16 Z572 16),(R (R Z5283 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1564 29),(R Z6856 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2555 113),Z3613⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5662,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1870 u104 104),Z7318,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2810 u39 39),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5715,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u109 Z1917 109),(R Z7345 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2821 103)⟩,⟨⟨Z185,Z4857,Z185,Z185⟩,⟨(R u88 (R Z1250 u84 84) 88),Z6358,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2198,(R Z7739 u99 99),Z2198,Z2198⟩,(R Z3048 u124 124)⟩,⟨⟨(R u16 Z368 16),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 Z1420 60),Z6656,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2331 45),Z3318⟩,⟨⟨(R u16 Z578 16),(R (R Z5303 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1583 93),(R (R Z6862 u64 64) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2575,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4734 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z5992,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1960,(R Z7391 u64 64),Z1960,Z1960⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z262,(R (R Z4925 u15 15) u79 79),Z262,Z262⟩,⟨Z1322,(R Z6448 u64 64),Z1322,Z1322⟩,⟨(R u42 Z2243 42),(R Z7767 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u42 Z463 42),(R (R Z5216 u15 15) u79 79),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u29 Z1470 29),Z6696,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2385 45),Z3359⟩,⟨⟨Z611,(R (R Z5343 u20 20) u84 84),Z611,Z611⟩,⟨(R u42 Z1730 42),(R Z6984 u104 104),(R u42 Z1730 42),(R u42 Z1730 42)⟩,(R u60 Z2639 60),Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4773 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R Z6068 u99 99),Z1146,Z1146⟩,⟨Z2041,(R Z7551 u64 64),Z2041,Z2041⟩,(R u113 Z2928 113)⟩,⟨⟨Z288,Z5003,Z288,Z288⟩,⟨Z1355,(R Z6540 u104 104),Z1355,Z1355⟩,⟨Z2277,(R (R Z7795 u64 64) u99 99),Z2277,Z2277⟩,Z3207⟩,⟨⟨(R Z511 u106 106),(R (R Z5236 u15 15) u79 79),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1494 93),(R Z6756 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2484 u80 80),Z3471⟩,⟨⟨(R Z718 u80 80),(R (R Z5381 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1821,(R Z7035 u64 64),Z1821,Z1821⟩,Z2731,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,Z6180,Z1187,Z1187⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7708 u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z2999⟩,⟨⟨(R u103 Z330 103),(R (R Z5075 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1393,(R (R Z6600 u64 64) u99 99),Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z7821,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3293⟩,⟨⟨(R Z560 u79 79),(R (R Z5264 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1529 93),(R Z6840 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2525 49),Z3533⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z5521,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨Z1837,Z7251,Z1837,Z1837⟩,Z2777,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3876,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z984 u81 81) u84 84),Z5745,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1936,Z7360,Z1936,Z1936⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z191 u84 84),Z4872,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,Z6376,Z1254,Z1254⟩,⟨Z2218,(R Z7743 u104 104),Z2218,Z2218⟩,(R u60 Z3054 60)⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u60 Z1432 60),Z6666,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 (R u42 Z2335 42) 45),Z3326⟩,⟨⟨(R u16 Z583 16),(R (R Z5309 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1604 u79 79),Z6871,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2587 49),Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),Z6004,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1971 u104 104),(R Z7397 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u88 Z2870 88)⟩,⟨⟨Z269,(R (R Z4932 u15 15) u79 79),Z269,Z269⟩,⟨Z1335,(R Z6501 u104 104),Z1335,Z1335⟩,⟨Z2249,(R (R Z7771 u99 99) u104 104),Z2249,Z2249⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z480,(R (R Z5221 u15 15) u79 79),Z480,Z480⟩,⟨(R u29 Z1477 29),(R Z6708 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2411 109),Z3382⟩,⟨⟨(R Z616 u80 80),(R (R Z5354 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z7008 u64 64) u99 99),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R Z2675 u124 124),Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4782 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,Z6080,Z1165,Z1165⟩,⟨Z2045,Z7625,Z2045,Z2045⟩,Z2946⟩,⟨⟨Z292,(R (R Z5059 u15 15) u79 79),Z292,Z292⟩,⟨Z1359,Z6556,Z1359,Z1359⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7802 u64 64) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z533 u15 15),(R (R Z5243 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1501 29),(R Z6770 u99 99),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2490 49),Z3495⟩,⟨⟨Z722,(R (R Z5388 u20 20) u84 84),Z722,Z722⟩,⟨Z1825,(R Z7146 u104 104),Z1825,Z1825⟩,Z2742,Z3761⟩⟩,⟨⟨⟨Z159,Z4811,Z159,Z159⟩,⟨(R u88 Z1229 88),(R Z6204 u104 104),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7715,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z5087 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,(R Z6612 u104 104),Z1401,Z1401⟩,⟨(R u109 Z2317 109),Z7830,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3300⟩,⟨⟨(R Z564 u79 79),(R (R Z5271 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),(R Z6847 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2532 49),Z3566⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5599,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1860,(R Z7266 u104 104),Z1860,Z1860⟩,Z2782,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5788,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R Z7371 u104 104),Z1945,Z1945⟩,Z2835⟩,⟨⟨(R u65 Z221 65),Z4897,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z6400 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z7748,Z2225,Z2225⟩,(R u60 Z3061 60)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,Z6680,Z1451,Z1451⟩,(R u45 Z2339 45),Z3335⟩,⟨⟨Z594,(R (R Z5318 u20 20) u84 84),Z594,Z594⟩,⟨Z1639,Z6876,Z1639,Z1639⟩,(R u49 Z2591 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1132 88),(R Z6028 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1976 u104 104),(R (R Z7531 u99 99) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2877⟩,⟨⟨Z276,(R (R Z4939 u20 20) u84 84),Z276,Z276⟩,⟨Z1344,Z6510,Z1344,Z1344⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7776 u99 99),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3158⟩,⟨⟨Z496,(R (R Z5225 u15 15) u79 79),Z496,Z496⟩,⟨(R u93 Z1485 93),(R Z6723 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2435,Z3418⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5367 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7013 u104 104),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R (R Z2679 u84 84) u124 124),Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4787 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),(R Z6097 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2049,Z7691,Z2049,Z2049⟩,(R u42 Z2965 42)⟩,⟨⟨Z296,(R (R Z5063 u15 15) u79 79),Z296,Z296⟩,⟨Z1370,(R (R Z6572 u99 99) u104 104),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z7807 u64 64) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3245⟩,⟨⟨Z541,(R (R Z5249 u15 15) u79 79),Z541,Z541⟩,⟨(R u29 Z1505 29),(R Z6798 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨(R u16 Z791 16),(R (R Z5410 u20 20) u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1829,Z7186,Z1829,Z1829⟩,Z2750,Z3767⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4825,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1236 88),Z6220,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u42 Z2156 42),Z7721,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3015⟩,⟨⟨Z354,Z5117,Z354,Z354⟩,⟨Z1407,Z6630,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z7840,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3310⟩,⟨⟨Z569,(R (R Z5279 u15 15) u79 79),Z569,Z569⟩,⟨(R u29 Z1554 29),(R Z6851 u99 99),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3589⟩,⟨⟨Z927,Z5624,Z927,Z927⟩,⟨(R (R Z1867 u99 99) u104 104),Z7285,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2786,Z3831⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z1091 u81 81),Z5868,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1949,Z7385,Z1949,Z1949⟩,Z2846⟩,⟨⟨Z244,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z244,Z244⟩,⟨(R Z1304 u81 81),Z6424,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2239 u99 99),Z7756,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5209 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6684,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2363 109),Z3352⟩,⟨⟨Z601,(R (R Z5338 u20 20) u84 84),Z601,Z601⟩,⟨(R u88 Z1650 88),Z6930,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2612 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4769 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1136 88),Z6046,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z7542 u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,Z2893⟩,⟨⟨Z284,(R (R Z4950 u20 20) u84 84),Z284,Z284⟩,⟨Z1348,Z6526,Z1348,Z1348⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7785 u99 99),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z507 u106 106),(R (R Z5231 u15 15) u79 79),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1489 93),Z6742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2467,Z3454⟩,⟨⟨(R u16 Z682 16),(R (R Z5372 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1789 u33 33),Z7024,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2708 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4794 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1180 88),(R Z6138 u104 104),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2053 u39 39),(R Z7699 u99 99),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z2994 u124 124)⟩,⟨⟨Z300,(R (R Z5069 u15 15) u79 79),Z300,Z300⟩,⟨Z1389,(R Z6584 u99 99),Z1389,Z1389⟩,⟨(R u45 Z2306 45),(R Z7815 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩,⟨⟨Z548,(R (R Z5257 u15 15) u79 79),Z548,Z548⟩,⟨(R u29 Z1509 29),Z6832,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3527⟩,⟨⟨(R u16 Z795 16),Z5464,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1833,Z7242,Z1833,Z1833⟩,Z2771,Z3795⟩⟩,⟨⟨⟨Z176,Z4834,Z176,Z176⟩,⟨(R u88 Z1243 88),Z6270,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u42 Z2160 42),(R Z7734 u99 99),(R u42 Z2160 42),(R u42 Z2160 42)⟩,Z3042⟩,⟨⟨Z360,Z5164,Z360,Z360⟩,⟨Z1411,Z6644,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z7846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3314⟩,⟨⟨Z573,(R (R Z5284 u15 15) u79 79),Z573,Z573⟩,⟨(R u29 Z1566 29),(R Z6857 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2556 113),Z3614⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5670,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1871,(R Z7319 u64 64),Z1871,Z1871⟩,Z2815,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z962 u17 17),Z5721,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1924,Z7351,Z1924,Z1924⟩,Z2822⟩,⟨⟨(R Z188 u84 84),Z4859,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1251 88),Z6360,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2209,(R (R Z7740 u64 64) u99 99),Z2209,Z2209⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z371 16),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1423 60),Z6660,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2332 45),Z3319⟩,⟨⟨Z579,(R (R Z5305 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1590 93),Z6863,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4735 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R Z5996 u99 99),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z7393,Z1967,Z1967⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z263,(R (R Z4926 u15 15) u79 79),Z263,Z263⟩,⟨Z1323,Z6496,Z1323,Z1323⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7768 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u42 Z472 42),(R (R Z5217 u15 15) u79 79),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u29 Z1471 29),(R Z6700 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2394 45),Z3373⟩,⟨⟨(R Z612 u80 80),(R (R Z5350 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1735 u33 33),Z6986,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u60 Z2645 60),Z3679⟩⟩,⟨⟨⟨Z88,(R (R Z4775 u15 15) u79 79),Z88,Z88⟩,⟨Z1148,(R Z6070 u104 104),Z1148,Z1148⟩,⟨Z2042,Z7559,Z2042,Z2042⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,Z5010,Z289,Z289⟩,⟨Z1356,Z6544,Z1356,Z1356⟩,⟨Z2286,(R (R Z7796 u64 64) u99 99),Z2286,Z2286⟩,Z3208⟩,⟨⟨Z512,(R (R Z5237 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1495 93),Z6757,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2485 u80 80) u104 104),Z3488⟩,⟨⟨(R Z719 u80 80),(R (R Z5384 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1822,Z7066,Z1822,Z1822⟩,Z2734,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4804,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z6192,Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z7710 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3000 60)⟩,⟨⟨Z332,(R (R Z5077 u20 20) u84 84),Z332,Z332⟩,⟨Z1394,(R Z6604 u104 104),Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z7822 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3294⟩,⟨⟨(R Z561 u79 79),(R (R Z5266 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1530 93),Z6841,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2526 49),Z3534⟩,⟨⟨(R u16 Z803 16),Z5531,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1838,(R (R Z7257 u99 99) u104 104),Z1838,Z1838⟩,Z2778,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5746,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1937,(R Z7361 u64 64),Z1937,Z1937⟩,(R u103 Z2830 103)⟩,⟨⟨(R Z192 u84 84),Z4874,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1255 29),Z6378,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,(R Z7745 u104 104),Z2219,Z2219⟩,(R u60 Z3055 60)⟩,⟨⟨(R u88 Z391 88),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1440,Z6668,Z1440,Z1440⟩,(R u45 (R u42 Z2336 42) 45),Z3328⟩,⟨⟨(R u16 Z584 16),(R (R Z5312 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1606,Z6872,Z1606,Z1606⟩,(R u49 Z2588 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1124 88),Z6006,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1972 u104 104),(R Z7493 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2871⟩,⟨⟨Z270,(R (R Z4933 u15 15) u79 79),Z270,Z270⟩,⟨Z1336,(R Z6502 u104 104),Z1336,Z1336⟩,⟨(R u60 Z2250 60),(R (R Z7773 u99 99) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z486,(R (R Z5222 u15 15) u79 79),Z486,Z486⟩,⟨(R u29 Z1480 29),(R Z6712 u64 64),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3385⟩,⟨⟨(R Z617 u80 80),(R (R Z5357 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z7009 u104 104),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R (R Z2676 u84 84) u124 124),Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z6084,Z1167,Z1167⟩,⟨Z2046,(R Z7688 u99 99),Z2046,Z2046⟩,(R u60 (R u42 Z2958 42) 60)⟩,⟨⟨Z293,(R (R Z5060 u15 15) u79 79),Z293,Z293⟩,⟨Z1360,Z6560,Z1360,Z1360⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7803 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z534 u15 15),(R (R Z5245 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1502 29),Z6773,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3496⟩,⟨⟨(R u16 Z788 16),(R (R Z5389 u20 20) u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1826,Z7155,Z1826,Z1826⟩,Z2743,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4812,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1230 88),Z6208,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u42 Z2150 42),Z7716,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u103 Z345 103),Z5101,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,(R Z6620 u104 104),Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z7831 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3304⟩,⟨⟨Z565,(R (R Z5273 u15 15) u79 79),Z565,Z565⟩,⟨(R u93 Z1534 93),(R (R Z6848 u99 99) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2549 113),Z3569⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5604,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1864,Z7273,Z1864,Z1864⟩,Z2783,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z5810,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R Z7375 u104 104),Z1946,Z1946⟩,Z2840⟩,⟨⟨(R u65 Z226 65),Z4899,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z6408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u99 99),Z7749,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6681,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2357 109),Z3337⟩,⟨⟨Z595,(R (R Z5321 u20 20) u84 84),Z595,Z595⟩,⟨(R u88 Z1641 88),(R Z6882 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2602 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4766,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),Z6030,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2023 103),(R Z7539 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u88 Z2879 88)⟩,⟨⟨Z277,(R (R Z4942 u20 20) u84 84),Z277,Z277⟩,⟨Z1345,Z6516,Z1345,Z1345⟩,⟨(R u42 Z2255 42),(R Z7779 u99 99),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R Z3179 u64 64)⟩,⟨⟨Z497,(R (R Z5226 u15 15) u79 79),Z497,Z497⟩,⟨(R u93 Z1486 93),Z6725,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u16 Z2444 16),Z3422⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5368 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7015 u64 64) u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R Z2680 u84 84) u124 124),Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4789 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1177 88),(R Z6099 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2050,Z7692,Z2050,Z2050⟩,Z2979⟩,⟨⟨Z297,(R (R Z5064 u15 15) u79 79),Z297,Z297⟩,⟨Z1380,(R Z6576 u99 99),Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R Z7809 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3246⟩,⟨⟨Z542,(R (R Z5252 u15 15) u79 79),Z542,Z542⟩,⟨(R u29 Z1506 29),(R Z6809 u99 99),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2511 113),Z3503⟩,⟨⟨(R u16 Z792 16),(R (R Z5417 u20 20) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1830,(R Z7187 u64 64),Z1830,Z1830⟩,Z2754,Z3774⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4827,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1237 88),Z6224,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u42 Z2157 42),Z7725,(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z3018⟩,⟨⟨(R u16 Z355 16),Z5118,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,Z6632,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z7841 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u16 Z570 16),(R (R Z5280 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1555 29),(R Z6854 u99 99),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3593⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5645,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1868 u99 99),(R Z7291 u64 64),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2787,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5954,Z1095,Z1095⟩,⟨Z1950,Z7386,Z1950,Z1950⟩,Z2852⟩,⟨⟨Z247,(R (R Z4922 u15 15) u79 79),Z247,Z247⟩,⟨Z1307,Z6428,Z1307,Z1307⟩,⟨(R Z2240 u99 99),Z7757,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5210 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6685 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2364 109),Z3353⟩,⟨⟨Z605,(R (R Z5340 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1655 u80 80),(R Z6931 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2614 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4770 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1137 88),Z6058,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7543 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z285,Z4955,Z285,Z285⟩,⟨Z1349,Z6528,Z1349,Z1349⟩,⟨(R u60 Z2261 60),(R (R Z7786 u64 64) u99 99),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3183⟩,⟨⟨(R Z508 u106 106),(R (R Z5233 u15 15) u79 79),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1490 93),Z6753,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2473,Z3456⟩,⟨⟨Z696,(R (R Z5373 u20 20) u84 84),Z696,Z696⟩,⟨Z1818,Z7025,Z1818,Z1818⟩,(R u113 Z2714 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4795 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),Z6146,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2054 u39 39),(R Z7705 u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z5071 u15 15) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1390,(R Z6588 u99 99),Z1390,Z1390⟩,⟨(R u45 Z2308 45),(R (R Z7816 u64 64) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3261⟩,⟨⟨Z554,(R (R Z5259 u15 15) u79 79),Z554,Z554⟩,⟨(R u29 Z1510 29),Z6833,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2522,Z3528⟩,⟨⟨(R u16 Z796 16),Z5479,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1834,Z7245,Z1834,Z1834⟩,Z2773,Z3799⟩⟩,⟨⟨⟨Z178,Z4836,Z178,Z178⟩,⟨(R u88 Z1247 88),Z6286,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u42 Z2162 42),(R Z7735 u99 99),(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z3044⟩,⟨⟨(R u16 Z362 16),Z5188,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1412,Z6648,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z7847 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z574,(R (R Z5299 u15 15) u79 79),Z574,Z574⟩,⟨(R u29 Z1568 29),(R Z6858 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2557 113),Z3615⟩,⟨⟨(R Z934 u81 81),Z5671,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7323 u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2816 103),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z5723,Z979,Z979⟩,⟨Z1925,(R Z7352 u64 64),Z1925,Z1925⟩,(R u103 Z2823 103)⟩,⟨⟨Z189,Z4864,Z189,Z189⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z6370 u104 104),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z2210,(R Z7741 u104 104),Z2210,Z2210⟩,(R Z3050 u124 124)⟩,⟨⟨Z380,(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),Z380,Z380⟩,⟨(R u60 Z1426 60),Z6662,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2333 45),Z3320⟩,⟨⟨Z580,(R (R Z5306 u15 15) u79 79),Z580,Z580⟩,⟨(R u93 Z1592 93),Z6866,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4736,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,(R Z5998 u104 104),Z1120,Z1120⟩,⟨Z1968,(R Z7394 u64 64),Z1968,Z1968⟩,Z2867⟩,⟨⟨Z267,(R (R Z4928 u15 15) u79 79),Z267,Z267⟩,⟨Z1327,(R Z6498 u99 99),Z1327,Z1327⟩,⟨(R u42 Z2246 42),(R (R Z7769 u99 99) u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u42 Z475 42),(R (R Z5218 u15 15) u79 79),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u29 Z1473 29),Z6704,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2409 109),Z3375⟩,⟨⟨(R Z613 u80 80),(R (R Z5352 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1750,Z6987,Z1750,Z1750⟩,(R Z2651 u20 20),Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4779 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R Z6072 u104 104),Z1160,Z1160⟩,⟨Z2043,(R (R Z7597 u99 99) u104 104),Z2043,Z2043⟩,(R u113 Z2934 113)⟩,⟨⟨Z290,(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),Z290,Z290⟩,⟨Z1357,Z6548,Z1357,Z1357⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7797 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3209⟩,⟨⟨Z522,(R (R Z5238 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1497 93),(R Z6763 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2486 u80 80) u104 104),Z3489⟩,⟨⟨(R Z720 u80 80),(R (R Z5385 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1823,(R Z7067 u64 64),Z1823,Z1823⟩,Z2736,Z3759⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4808,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1193,Z6196,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z7711 u64 64) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3002 60)⟩,⟨⟨(R u103 Z333 103),(R (R Z5079 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1395,(R Z6606 u104 104),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z7824,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3298⟩,⟨⟨Z562,(R (R Z5267 u15 15) u79 79),Z562,Z562⟩,⟨(R u93 Z1531 93),Z6842,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),Z3540⟩,⟨⟨Z883,Z5541,Z883,Z883⟩,⟨Z1858,(R Z7259 u99 99),Z1858,Z1858⟩,Z2780,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5752,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1940,(R Z7368 u99 99),Z1940,Z1940⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z193 u84 84),Z4875,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1281 93),Z6392,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2221,(R Z7746 u104 104),Z2221,Z2221⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1442,(R Z6672 u64 64),Z1442,Z1442⟩,(R u45 Z2337 45),Z3331⟩,⟨⟨Z585,(R (R Z5316 u20 20) u84 84),Z585,Z585⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6873 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2589 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4751 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),Z6008,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1973 u104 104),(R Z7514 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2873 88)⟩,⟨⟨Z273,(R (R Z4935 u15 15) u79 79),Z273,Z273⟩,⟨Z1337,(R Z6504 u104 104),Z1337,Z1337⟩,⟨(R u60 Z2252 60),(R (R Z7774 u99 99) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z488,(R (R Z5223 u15 15) u79 79),Z488,Z488⟩,⟨(R u29 Z1483 29),Z6720,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2420 109),Z3413⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5359 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1761 u97 97),(R Z7010 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2677 u84 84),Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4784 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),Z6092,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2047,(R Z7689 u104 104),Z2047,Z2047⟩,(R u60 Z2959 60)⟩,⟨⟨Z294,(R (R Z5061 u15 15) u79 79),Z294,Z294⟩,⟨Z1368,Z6564,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z7805 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z536,(R (R Z5246 u15 15) u79 79),Z536,Z536⟩,⟨(R u29 Z1503 29),Z6777,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R u16 Z789 16),(R (R Z5407 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1827,(R Z7157 u64 64),Z1827,Z1827⟩,Z2748,Z3763⟩⟩,⟨⟨⟨Z163,Z4814,Z163,Z163⟩,⟨(R u88 Z1231 88),Z6210,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u42 Z2151 42),Z7718,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z347 u79 79),Z5103,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1404,(R Z6622 u104 104),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z7832 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3305⟩,⟨⟨(R u16 Z566 16),(R (R Z5275 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1535 93),(R Z6849 u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2550 113),Z3570⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5606,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1865 u99 99) u104 104),Z7275,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z2784,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5859,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,(R (R Z7376 u64 64) u104 104),Z1947,Z1947⟩,Z2841⟩,⟨⟨(R u65 Z227 65),(R (R Z4904 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z6412,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u99 99),Z7751,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u124 124),Z6682,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2358 109),Z3339⟩,⟨⟨Z599,(R (R Z5325 u20 20) u84 84),Z599,Z599⟩,⟨(R u88 Z1643 88),(R Z6900 u64 64),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2603 113),Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1134 88),Z6034,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z7540 u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,(R u88 Z2881 88)⟩,⟨⟨Z281,(R (R Z4946 u20 20) u84 84),Z281,Z281⟩,⟨Z1346,Z6520,Z1346,Z1346⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z7782 u99 99),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,(R Z3180 u64 64)⟩,⟨⟨Z499,(R (R Z5229 u15 15) u79 79),Z499,Z499⟩,⟨(R u93 Z1487 93),Z6726,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u16 Z2453 16),Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5369 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7019,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2681,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4790 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1178 88),(R Z6100 u64 64),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z2051 u39 39),(R (R Z7697 u99 99) u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2990⟩,⟨⟨Z298,(R (R Z5067 u15 15) u79 79),Z298,Z298⟩,⟨Z1381,(R Z6578 u99 99),Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z7810 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3255⟩,⟨⟨Z546,(R (R Z5254 u15 15) u79 79),Z546,Z546⟩,⟨(R u29 Z1507 29),Z6829,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2512 113),Z3505⟩,⟨⟨(R u16 Z793 16),Z5432,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1831,(R Z7207 u104 104),Z1831,Z1831⟩,Z2757,Z3793⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4828,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1241 88),Z6250,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u42 Z2158 42),Z7730,(R u42 Z2158 42),(R u42 Z2158 42)⟩,Z3037⟩,⟨⟨Z357,Z5125,Z357,Z357⟩,⟨Z1409,Z6633,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z7842 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u16 Z571 16),(R (R Z5281 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1557 29),(R (R Z6855 u64 64) u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2554 113),Z3596⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5657,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z7312 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2796,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5964,Z1114,Z1114⟩,⟨Z1956,(R Z7387 u64 64),Z1956,Z1956⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z250,(R (R Z4923 u15 15) u79 79),Z250,Z250⟩,⟨Z1309,Z6440,Z1309,Z1309⟩,⟨(R Z2241 u99 99),(R Z7758 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z455,(R (R Z5211 u15 15) u79 79),Z455,Z455⟩,⟨(R u29 Z1468 29),(R Z6688 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2365 109),Z3355⟩,⟨⟨Z606,(R (R Z5341 u20 20) u84 84),Z606,Z606⟩,⟨Z1712,(R Z6951 u104 104),Z1712,Z1712⟩,(R u113 Z2616 113),Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4771 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,Z6060,Z1138,Z1138⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z7544 u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z286,Z4981,Z286,Z286⟩,⟨Z1353,(R Z6532 u64 64),Z1353,Z1353⟩,⟨Z2273,(R Z7789 u99 99),Z2273,Z2273⟩,Z3195⟩,⟨⟨(R Z509 u106 106),(R (R Z5234 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1492 93),Z6754,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2482 u104 104),Z3458⟩,⟨⟨Z714,(R (R Z5376 u20 20) u84 84),Z714,Z714⟩,⟨Z1819,Z7029,Z1819,Z1819⟩,(R u113 Z2720 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4797 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1184 88),(R Z6168 u64 64),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2055 u39 39),(R Z7706 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z323 u39 39),(R (R Z5072 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1391,(R Z6592 u99 99),Z1391,Z1391⟩,⟨(R u45 Z2310 45),(R (R Z7817 u64 64) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩,⟨⟨Z558,(R (R Z5262 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1527 93),Z6834,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2523 49),Z3530⟩,⟨⟨(R u16 Z797 16),Z5480,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1835,(R Z7248 u99 99),Z1835,Z1835⟩,Z2774,Z3800⟩⟩,⟨⟨⟨Z180,Z4848,Z180,Z180⟩,⟨(R u88 (R Z1248 u84 84) 88),Z6288,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2189,(R Z7736 u99 99),Z2189,Z2189⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 Z364 16),Z5192,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1413,(R Z6649 u64 64),Z1413,Z1413⟩,⟨Z2329,(R Z7848 u64 64),Z2329,Z2329⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z5301 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1580 93),(R Z6860 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z3616⟩,⟨⟨Z936,Z5694,Z936,Z936⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7330,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2818,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24921 ok24921)
