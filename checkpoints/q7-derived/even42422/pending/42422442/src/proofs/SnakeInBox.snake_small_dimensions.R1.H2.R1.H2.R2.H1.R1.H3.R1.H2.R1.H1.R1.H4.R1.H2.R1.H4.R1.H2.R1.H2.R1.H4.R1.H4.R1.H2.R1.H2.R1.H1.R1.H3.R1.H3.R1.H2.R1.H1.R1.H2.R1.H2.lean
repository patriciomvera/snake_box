import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 6493893502061884063756) (lf 57349)) (node (lf 48929945346057) (lf 15033983072) (lf 108858631192646) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1130504671472320532) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13356032135) (lf 3227975) (lf 6125057700878335901710) (lf 13356032135)) (node (lf 125906229502117) (lf 9371765723749927010320) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 16375832692) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552966797) (lf 810737552788455440) (lf 134151425392676) (lf 112711552966797)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736542807803314182) (lf 139651399532616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943791) (lf 1098975076504469552) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 819749701120606252) (lf 15972810856) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 8265105201110486532124) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 16845471756) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249001717) (lf 138005219033176) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597575) (lf 3326245) (lf 108861046964236) (lf 1597575)) (node (lf 101165338640532) (lf 7379382255796850196496) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587))) (node (node (lf 13490004103) (lf 3408225) (lf 91269397528596) (lf 13490004103)) (node (lf 100617059360903) (lf 139647641436176) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 90170356072484) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 107763951239216) (lf 96217938911371)) (node (lf 61026049810471) (lf 9371954879332323426328) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874311) (lf 123159530176596) (lf 57729796874311) (lf 57729796874311)) (node (lf 140753462198480) (lf 891820488761327684) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117108257235077) (lf 918829992434565166) (lf 1153052357631524902) (lf 117108257235077)) (node (lf 64325255864341) (lf 9371729702649489375262) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 85221547245580) (lf 15101206733) (lf 15101206733)) (node (lf 208914994790460) (lf 76974940848136) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 7674638245168773726220) (lf 4630683653)) (node (lf 990895282651873428) (lf 6641539514444890226704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1414164371881738282) (lf 7084369475098456277038) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794655) (lf 85222218203158) (lf 794655) (lf 794655))) (node (node (lf 13624254603) (lf 3309933) (lf 891794097059708948) (lf 13624254603)) (node (lf 101166211170440) (lf 7526983234382605828120) (lf 101166211170440) (lf 101166211170440)) (node (lf 869299194305118384) (lf 123157516910646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 810737553593761820) (lf 134152767569976) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 7822203199355556839452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 110514274869385) (lf 10402988040) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679253) (lf 140750642962500) (lf 7852679253) (lf 7852679253))) (node (node (lf 30238650327059) (lf 1144013272338382900) (lf 1062946276331159600) (lf 30238650327059)) (node (lf 103915996881045) (lf 7896071241543333707806) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358772929) (lf 101164197019656) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 81373390077966) (lf 2617319431)) (node (lf 1368227) (lf 7379481334988652527632) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 7822338317239982850094) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 12349300792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 882787996242837526) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 8264925054926368129048) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742797) (lf 1130538757541249062) (lf 7315742797) (lf 7315742797))) (node (node (lf 936828446616682632) (lf 783715955963707422) (lf 135253218738246) (lf 936828446616682632)) (node (lf 1450159) (lf 8265006121918684200988) (lf 1450159) (lf 1450159)) (node (lf 59928551661581) (lf 85221278679048) (lf 59928551661581) (lf 59928551661581)) (node (lf 13798700558169410289718) (lf 114359611883600) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 13423370312) (lf 936849883469054008) (lf 118209782145171)) (node (lf 65424633258023) (lf 9371909846634584522782) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 1062934733740933134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 8707502790911056789516) (lf 155655)) (node (lf 48932092846101) (lf 963886879429279828) (lf 1107999865461997648) (lf 48932092846101)) (node (lf 31339772813337) (lf 7527136367765052981292) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 1130512368053829652) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 40133315338247) (lf 3457357) (lf 1153018271159943182) (lf 40133315338247)) (node (lf 30239724199943) (lf 8265006115321614434320) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 2097307) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 900799095143686160) (lf 101166210285606) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 9371846792941266337816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023044231) (lf 9371954905720602493000) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773452463) (lf 882806692436803640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 918828892922937388) (lf 130857722298476) (lf 46732801187861)) (node (lf 12282388627) (lf 7084324430306089467934) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1130494775330652172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17181884660) (lf 138004682096744) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 1335443) (lf 3260711) (lf 129751768203276) (lf 1335443)) (node (lf 1286299) (lf 5829873768000938803216) (lf 1286299) (lf 1286299)) (node (lf 1515701) (lf 139649520484396) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395))) (node (node (lf 10268778629) (lf 3162467) (lf 114359142055956) (lf 10268778629)) (node (lf 12416508069) (lf 5829873772398985314328) (lf 12416508069) (lf 12416508069)) (node (lf 17114325175) (lf 7379562420672666271798) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1062939682415673380) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 819744752580083736) (lf 11812012080) (lf 783705509597364358)) (node (lf 91277957943850287122169894) (lf 8264852999531353325596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 139653010145376) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753461969072) (lf 107762542116932) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 117110136348821) (lf 963865988708352046) (lf 828759095439196208) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 1071941932861472780) (lf 14027399313) (lf 14027399313)) (node (lf 141304358953199) (lf 6493893499862860808200) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 7305793435686459179020) (lf 11074084997)) (node (lf 1288063580368977934) (lf 7526983229984559317008) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548443) (lf 7822239238048180518958) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130533258909286422) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3342703) (lf 96767089967126) (lf 1155085)) (node (lf 3154485291) (lf 9371657641756916432920) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 9371900852629469298742) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750796) (lf 918823944650850332) (lf 114362363281476) (lf 10035389090457605750796)) (node (lf 1450033) (lf 7379508363183486566428) (lf 1450033) (lf 1450033)) (node (lf 936859236700815496) (lf 747682759421771784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13724904574675183108148) (lf 108862053744710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279848181766) (lf 1008913531129298998) (lf 1062946276331290672) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 7822320294045380313118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531272257522401300) (lf 792718756098211854) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17248821441) (lf 9127526408) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 96766553096206) (lf 2617434119)) (node (lf 55528894341157) (lf 7895990169053459496976) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 13288824902) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3539325) (lf 82470352125974) (lf 95118293049483)) (node (lf 59927477723173) (lf 7822230218754297856024) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713432342661) (lf 8265096213702441074752) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726093) (lf 891809493645049904) (lf 15906726093) (lf 15906726093))) (node (node (lf 936845489248239752) (lf 900806791725080606) (lf 129756331606096) (lf 936845489248239752)) (node (lf 11879686289) (lf 8265042150715703230492) (lf 11879686289) (lf 11879686289)) (node (lf 12249124497688531337228) (lf 1130533257969762312) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577880247) (lf 1062963871671484496) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145159) (lf 1144024267454660680) (lf 1153051259327840312) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1098963530759962638) (lf 65426915254295) (lf 65426915254295)) (node (lf 3244301) (lf 1153029265873731592) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 6493929530858903093260) (lf 1106053)) (node (lf 10330573028832560988168) (lf 1144031964036055126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 9371810775139363586092) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 137998642118676) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9740205138888510980100) (lf 3391829) (lf 78072305614862) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 7822320286348798918672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309039) (lf 9371846808334429126708) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 792723704772952100) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 9664225296) (lf 11140792358) (lf 25840603766799)) (node (lf 26941189349415) (lf 116558433779736) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486466154191170060422) (lf 139651667968076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960177) (lf 936849887965347896) (lf 16040960177) (lf 16040960177))) (node (node (lf 117108257235091) (lf 954857689941966892) (lf 135255903092846) (lf 117108257235091)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 882790748511567884) (lf 1712209) (lf 1712209)) (node (lf 17181884600) (lf 138005219033192) (lf 17181884600) (lf 17181884600)))) (node (node (node (lf 872488965) (lf 3375405) (lf 7305649320498383061004) (lf 872488965)) (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 8265105209906579554348) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 792718756635082774) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3211625) (lf 134150351650836) (lf 110511187435657)) (node (lf 12416508041) (lf 85772107743256) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1098968479434702884) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 954852741401444376) (lf 135251742343216) (lf 1187857)) (node (lf 131403519221903) (lf 7527046286976412385308) (lf 131403519221903) (lf 131403519221903)) (node (lf 57730333745221) (lf 9371954913417183887446) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986896947) (lf 1062957274601717828) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822230220957885309074) (lf 819754099167117364) (lf 7305793455477668479024) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 7084369466302363254814) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1107970729880502284) (lf 16309199059) (lf 16309199059)) (node (lf 1153061709118619838) (lf 6493920521460625080328) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 1153029266142167052) (lf 13221601413)) (node (lf 104464276209806) (lf 6641602564839673528336) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564827) (lf 105564793733166) (lf 1564827) (lf 1564827)) (node (lf 15101296848) (lf 1130538756467507222) (lf 15101296848) (lf 15101296848))) (node (node (lf 15944059559941) (lf 3252619) (lf 114359276273686) (lf 15944059559941)) (node (lf 11611234443) (lf 7895981166252251250712) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 7527172407557188288576) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 137999850209318) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015053) (lf 954852741669879836) (lf 130855037943876) (lf 97316511015053)) (node (lf 35737416605713) (lf 100066027552796) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772262603) (lf 828747552714588168) (lf 15772262603) (lf 15772262603)) (node (lf 16443547829) (lf 1062958374113345606) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301511) (lf 12886237248) (lf 140749300367408) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 8265060166213724373022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 891797947900542990) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227907) (lf 134149546344456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 114358739402766) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 7527082309176361648144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499765) (lf 9371900848231422787630) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 1269848) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 734170311808974864) (lf 101166076067876) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 100065759117336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747289221) (lf 9371954901322555981888) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 96767425839152) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 954852741804097566) (lf 17181573200) (lf 14161191059)) (node (lf 11879686289) (lf 8265060165114212745244) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 1130537656016338952) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 1130537660848177232) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 954875282128011340) (lf 936856480538820676) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 9371729710346070769708) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 16845537300) (lf 135804116164759) (lf 135804116164759)) (node (lf 3457297) (lf 1153030365385375752) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 91268860657676) (lf 1597573)) (node (lf 101715094462601) (lf 6346364587667236257808) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 112161729380396) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210304249880) (lf 1130533258775068692) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 84122371432583) (lf 3211609) (lf 82473304375316) (lf 84122371432583)) (node (lf 15503581351) (lf 8265060158517142978576) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 882795697320525860) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 963849490866397200) (lf 134151559610406) (lf 96216999387275)) (node (lf 26941189316623) (lf 7896161310237346398232) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 8265105227498765598796) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248919761) (lf 1071957876786708536) (lf 17248919761) (lf 17248919761))) (node (node (lf 86321931657349) (lf 1144008874291871788) (lf 8781397866791225835556) (lf 86321931657349)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 936833944040112140) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056427) (lf 1130537662861443182) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 747674509863337996) (lf 1409392645)) (node (lf 103914386137229) (lf 8264843985735028801552) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 7379508373079091216430) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3342697) (lf 792714904183635988) (lf 1138699)) (node (lf 12416589961) (lf 9371648634557661675544) (lf 12416589961) (lf 12416589961)) (node (lf 1441187619047702576) (lf 8265060179407863906358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 792724804284579878) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 711654507528044572) (lf 114361557975096) (lf 26939175854089)) (node (lf 131403384938639) (lf 8264916049926136627228) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933703852041) (lf 1130481580922486792) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880275) (lf 1098986071620747332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 12080930868) (lf 891809489148756016) (lf 1237015)) (node (lf 103916265447573) (lf 9371765731446508404766) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 698140415144149006) (lf 16309182611) (lf 16309182611)) (node (lf 17249067233) (lf 7305586267904576503816) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 1153030365653811212) (lf 7231862348606289805445)) (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 7527172397661583638574) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 11141341222) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3187075) (lf 17181098006) (lf 42334217707533)) (node (lf 15771984011) (lf 6715398552731947221016) (lf 15771984011) (lf 15771984011)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 1130534359494672422) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 1008895937198424092) (lf 13288276038) (lf 114910844559503)) (node (lf 106114751783085) (lf 9371765730346996776988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 891797947497889800) (lf 1679437) (lf 1679437)) (node (lf 69826975260727) (lf 1130537660177088582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118207768879239) (lf 918844286085726280) (lf 882806687940509752) (lf 118207768879239)) (node (lf 31339772698647) (lf 139648580960286) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 85221681332238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 6789194527430081380360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 130851414065166) (lf 11208351879)) (node (lf 12148056197) (lf 9371756716550672252944) (lf 12148056197) (lf 12148056197)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 774708755769425936) (lf 11006574628) (lf 112711552868493)) (node (lf 130304007577765) (lf 9371765728147973521432) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 9371864833728054919240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324271) (lf 1062946279485440048) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 16375513176) (lf 1220629)) (node (lf 12953460881) (lf 123155772080156) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301325) (lf 698139315498287116) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805995245751) (lf 138004547862616) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 14362894422) (lf 140750642413636) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254360342678) (lf 1130494775867523092) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277079) (lf 74773770731528) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 7305550241306580729868) (lf 90117)) (node (lf 48932092846103) (lf 17046986878) (lf 140750776631366) (lf 48932092846103)) (node (lf 9076653868811560468630) (lf 7896026213243641315372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 882790749048438804) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7305658333200028598407) (lf 3260743) (lf 1153012773601722382) (lf 7305658333200028598407)) (node (lf 125905692565637) (lf 7379562399781945344016) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 16846323828) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 135250937036836) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 7896161336625625464904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 1130537658700693552) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 864785697394393132) (lf 16375513192) (lf 46731190542357)) (node (lf 12282405043) (lf 9371909845535072895004) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 738675560435449868) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896633) (lf 129752774836328) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1204363) (lf 3162407) (lf 114358605185036) (lf 1204363)) (node (lf 828746454143238280) (lf 83572547584016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 116559775957036) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 140754333892628) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3490145) (lf 96766955749396) (lf 84122371432581)) (node (lf 127005875364007) (lf 8265096187314162008080) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114341567) (lf 9371900851529957670964) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 137999715860516) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 774708756306296856) (lf 108863462883376) (lf 96217938911367)) (node (lf 34637770711055) (lf 6346391615862070296604) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120453641) (lf 139652204838996) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753462198448) (lf 1130512371275055172) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 117110136316053) (lf 918841538044854318) (lf 7231952435987167510576) (lf 117110136316053)) (node (lf 64325524299813) (lf 6715425577628246376478) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085556881) (lf 137998105378828) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 6493884492663606050824) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 792710506137124876) (lf 4630814725)) (node (lf 990895282651873420) (lf 6715326490739862650896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 1040471) (lf 137998776336406) (lf 1040471) (lf 1040471))) (node (node (lf 11476787339) (lf 3342701) (lf 81370840498196) (lf 11476787339)) (node (lf 101166882275464) (lf 86871619387416) (lf 101166882275464) (lf 101166882275464)) (node (lf 1153027620231151800) (lf 139650191573046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 891803996086911014) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 44533509398541) (lf 819744752848519196) (lf 135252279214136) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 7895990175650529263644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 16845438984) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679221) (lf 140754334285892) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 1071953475720118320) (lf 47832447049751)) (node (lf 134702859460773) (lf 8265006123018195828766) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 1130493675953225742) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105569) (lf 107761266884616) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 82472901722126) (lf 4764803079)) (node (lf 1400995) (lf 7527055287578597376016) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 16845832248) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3441021) (lf 891795195497594902) (lf 86321394720907)) (node (lf 26941055082509) (lf 9371729699350954491928) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 123158187999296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742765) (lf 1130504673351368752) (lf 7315742765) (lf 7315742765))) (node (node (lf 7674638247921714299016) (lf 810737553727979550) (lf 17181491270) (lf 7674638247921714299016)) (node (lf 12953460911) (lf 9371810766343270563868) (lf 12953460911) (lf 12953460911)) (node (lf 1495254455284244548) (lf 137997836812296) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 13798732086115580952630) (lf 138002668650576) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615985488007) (lf 954873083104755784) (lf 8707800052675719594040) (lf 100615985488007)) (node (lf 65425170161703) (lf 9371954882630858309662) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7674728314962298044424) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 81373255860236) (lf 286727)) (node (lf 48932092846089) (lf 1008922875703066708) (lf 140751447851088) (lf 48932092846089)) (node (lf 35737953558553) (lf 105564659515436) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 936833944576983060) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 40133852274697) (lf 3490125) (lf 882783598196326414) (lf 40133852274697)) (node (lf 56628540203047) (lf 9371810759746200797200) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 2097403) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 918823943845543952) (lf 107763280150566) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 112160387203096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789314) (lf 116561923440716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144045712696983726) (lf 1130511270958104632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980732527781374738436) (lf 918841537910636588) (lf 134156257230956) (lf 83418980732527781374738436)) (node (lf 16308953267) (lf 7379472335485979164702) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 792718755963994124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753999134904) (lf 134150821412968) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1597587) (lf 3309863) (lf 134149814779916) (lf 1597587)) (node (lf 1302683) (lf 6346382602065745772560) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 7896161321232462676012) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130493676490096662) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 3195235) (lf 9932832788) (lf 110511187370117)) (node (lf 11208532105) (lf 6346382606463792283672) (lf 11208532105) (lf 11208532105)) (node (lf 12819226783) (lf 105565330604086) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 1130533259848810532) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206245908618) (lf 864780748853870616) (lf 129754184122416) (lf 783713206245908618)) (node (lf 91277957943850287122169870) (lf 9371657643955939688476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933703852101) (lf 8265105231896812109908) (lf 48933703852101) (lf 48933703852101)) (node (lf 140753327751344) (lf 138001863344196) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 117110136283269) (lf 1008901984982138926) (lf 8707691961886615994416) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 7822230222052832739358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 1130534357749841932) (lf 15101206673) (lf 15101206673)) (node (lf 140204310388927) (lf 7674485120582419595272) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 882782498684698636) (lf 13221568645)) (node (lf 855771350710796430) (lf 86871082516496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056381) (lf 7896026214343152943150) (lf 2056381) (lf 2056381)) (node (lf 193520556769360) (lf 1130534358420930582) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 15944059559947) (lf 3482023) (lf 101165136543766) (lf 15944059559947)) (node (lf 7181033515) (lf 6641602569237720039448) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 197919140266056) (lf 91269867700262) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10035389090457605750792) (lf 918841536836894748) (lf 13154058308) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 7527082315773431414812) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514207752328) (lf 1130494775062216712) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662549) (lf 138001997561926) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301523) (lf 1144014371850010678) (lf 1071953475720249392) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650886656020) (lf 1130504671069667342) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3162371) (lf 9127657480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 101164599672846) (lf 4764917767)) (node (lf 10773348927599370608674) (lf 8264925050528321617936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532541) (lf 139649654702126) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 16845946950) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3359103) (lf 140747555405846) (lf 112710479093899)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726061) (lf 1130512369932877872) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 918823944785068062) (lf 130855843250256) (lf 1543675923)) (node (lf 1450157) (lf 9371846795140289593372) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 1071941932593037320) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 1130533262801600592) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 13691543628) (lf 1153052358839484472) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 7822203208151649861676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1107970730014720014) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7674737322161552801800) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 675616915825278988) (lf 1138821)) (node (lf 10330573028832560971784) (lf 1144037461594194016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639157) (lf 7527172396562072010796) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565960) (lf 85222084116500) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 9740205143286557491204) (lf 3424597) (lf 140747018534926) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 7896107262643771342864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309023) (lf 8265060178308352278580) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1130500274499485732) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 954852740864573456) (lf 11140923430) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 117657945423896) (lf 26941189349391) (lf 26941189349391)) (node (lf 1035945575395639430) (lf 7896161338824648720460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248936145) (lf 138001058037816) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516339626131) (lf 963864889196724268) (lf 17181818990) (lf 99516339626131)) (node (lf 31339638579237) (lf 9371720695450234617886) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1130511268005314572) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181868216) (lf 1130534364192292972) (lf 17181868216) (lf 17181868216)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 1279055281468375052) (lf 7379400270195359711248) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1515673) (lf 9371909854331165917228) (lf 1515673) (lf 1515673)) (node (lf 15101304989) (lf 1130500273559961622) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490069641) (lf 3228009) (lf 135249863294996) (lf 13490069641)) (node (lf 12416589989) (lf 7822122132363240767512) (lf 12416589989) (lf 12416589989)) (node (lf 11806208975238779568176) (lf 9371846809433940754486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 17181311024) (lf 9346855575561)) (node (lf 96218744414351) (lf 94568469331996) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933166948361) (lf 698134917183275016) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577896691) (lf 1130533261996294212) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 864790095440904244) (lf 882802289893998640) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130538755796418572) (lf 14295916691) (lf 14295916691)) (node (lf 1153061709118554302) (lf 82472499068936) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 891789697939456012) (lf 11074183301)) (node (lf 855771350710796430) (lf 7084324422609508073488) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056383) (lf 7896071250339426730030) (lf 2056383) (lf 2056383)) (node (lf 17181712604) (lf 140754333909014) (lf 17181712604) (lf 17181712604))) (node (node (lf 24740152582149) (lf 3277175) (lf 10067050518) (lf 24740152582149)) (node (lf 15772000427) (lf 8264916047727113371672) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 1062940781927301158) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 954848888547205148) (lf 135253084520516) (lf 114908697059469)) (node (lf 1369129474381430828) (lf 7822239228152575868956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758980235) (lf 1130504670667014152) (lf 13758980235) (lf 13758980235)) (node (lf 16443416757) (lf 1130533262130511942) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985504407) (lf 12885450816) (lf 9076870037741356564528) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 116558836432926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1130512367651176462) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 135249057988616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 9530179598) (lf 11208302727)) (node (lf 12148121765) (lf 98965710602256) (lf 12148121765) (lf 12148121765)) (node (lf 4094009373) (lf 8265105211006091182126) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 2056280) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 684626312694005776) (lf 107763145932836) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 7822239225953552613400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 138000521166896) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 852056) (lf 12013723795)) (node (lf 12953460881) (lf 9371864809538799108124) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301381) (lf 1107970729612066824) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781943) (lf 1130538760359821392) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 954875276826345539) (lf 936856481612562500) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 7379508371979579588652) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 738675560972320788) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490065) (lf 936823495189987336) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 96766418878476) (lf 1138823)) (node (lf 101715094446217) (lf 6420151563962208682000) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643))) (node (node (lf 9731907719) (lf 3277145) (lf 6493929535256949604372) (lf 9731907719)) (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 1130511269615927332) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 1144003925214478352) (lf 135251071254566) (lf 87420906365063)) (node (lf 61026184060967) (lf 8265096191712208519192) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 9371909871923351961676) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248919729) (lf 1130534360702631992) (lf 17248919729) (lf 17248919729))) (node (node (lf 99516339658901) (lf 810743601377476654) (lf 1153012775078117412) (lf 99516339658901)) (node (lf 64324987412501) (lf 95668115193886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513254010118275088) (lf 1130517865075179532) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 208914994790460) (lf 1130538762373087342) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 8707610877302113878028) (lf 2483134469)) (node (lf 121506572181645) (lf 9371648630159615164432) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 1008927826794610844) (lf 891797948437413910) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1006739467) (lf 3506539) (lf 1153018271562596372) (lf 1006739467)) (node (lf 828759099600830600) (lf 6346391613663047041048) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1441187619047669808) (lf 9371864823832450269238) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 12348751928) (lf 44531361898505)) (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 57729796874249) (lf 698139315229851656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 954862087988478004) (lf 891809490222497840) (lf 30238650343447)) (node (lf 101716973625493) (lf 7379562407478526738462) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249067201) (lf 90169080578056) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1105927) (lf 3359035) (lf 76972793987084) (lf 1105927)) (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 16845684774) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3219847) (lf 738672808166719510) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 8265060184905422045248) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943787) (lf 1098969578946330662) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697043081) (lf 1008913529384468508) (lf 13288407110) (lf 114908697043081)) (node (lf 11879702701) (lf 7527136358968959959068) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 65428660084791) (lf 1107994370387132486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782161559) (lf 918844288233209928) (lf 882806689014251576) (lf 118209782161559)) (node (lf 65424767508519) (lf 8265096195010743402526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 137998239465486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 7674638242969750470664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 134149948997646) (lf 13355835527)) (node (lf 15369412773) (lf 7379517363785671557136) (lf 15369412773) (lf 15369412773)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 16846258284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 774698305241579536) (lf 11006705700) (lf 95118293049477)) (node (lf 103915728511117) (lf 7379562404179991855128) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538450182190) (lf 1130533260654116912) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 16509747288) (lf 15944596496403)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1130484879725854732) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204310323415) (lf 130852286480472) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301653) (lf 15033172003) (lf 140750642544708) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254360244374) (lf 792718756500865044) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293463) (lf 140746615881736) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 7674485122781442850828) (lf 155653)) (node (lf 31337759285257) (lf 17046683715) (lf 140750776762438) (lf 31337759285257)) (node (lf 1515577) (lf 8264961094718503436332) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1130511268542185492) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1122313) (lf 3293511) (lf 7674638246268285353998) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864795044384964764) (lf 9371810779537410097204) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 16510050422) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 864780748316999696) (lf 17181212708) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 9371810764144247308312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 8265096218100487585864) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 1107982275759226928) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029701) (lf 900814494413422636) (lf 16509747304) (lf 29138736029701)) (node (lf 12148170899) (lf 9371954881531346681884) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1130493675819008012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17249001657) (lf 138004547862632) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335435) (lf 3211559) (lf 9395961868) (lf 1335435)) (node (lf 101165338640520) (lf 7822104113566684741648) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 117659287601196) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 10403102742) (lf 2056403) (lf 2056403))) (node (node (lf 9731907717) (lf 3514795) (lf 101165002326036) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 9371900831738748370960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 90170356203556) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 783715955561054232) (lf 114361021104176) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745223) (lf 123159664394326) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857723101360) (lf 936856485035114564) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 99516339626117) (lf 11678277678) (lf 7674674293757002055728) (lf 99516339626117)) (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 1062934733606715404) (lf 14027432081) (lf 14027432081)) (node (lf 69826975227967) (lf 7674476113383164837896) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 792710507210866700) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 7084261372214724771856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 712735) (lf 85222218334230) (lf 712735) (lf 712735))) (node (node (lf 13624270987) (lf 3162479) (lf 90170020102166) (lf 13624270987)) (node (lf 101166882259080) (lf 7822131139562495524888) (lf 101166882259080) (lf 101166882259080)) (node (lf 1153027620231151792) (lf 7896161326730020814902) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 197919140266084) (lf 1130512369261789222) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44533509398537) (lf 864780749122306076) (lf 17181376568) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 8264925057125391384604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 738675560167014408) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564533) (lf 936857584546742342) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546408279848181778) (lf 954863187500105782) (lf 1107982273275953200) (lf 84023517546408279848181778)) (node (lf 134702859460757) (lf 9371810767442782191646) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105537) (lf 108860778528776) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 90169483231246) (lf 2617368583)) (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 13154607172) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3473789) (lf 891795196571336726) (lf 95117487743115)) (node (lf 59926672416805) (lf 7379508360984463310872) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 882802294390292528) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 819744752982736926) (lf 13959364688) (lf 936845489248256140)) (node (lf 11879702673) (lf 109961632350236) (lf 11879702673) (lf 11879702673)) (node (lf 1495239061920055308) (lf 137997836943368) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114783987) (lf 114359612014672) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 101162049798200) (lf 118208171532423)) (node (lf 65424633159703) (lf 7379481350381815316524) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1071941932995690510) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326217) (lf 882780299661443080) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3522845) (lf 1153002877862707212) (lf 548871)) (node (lf 10330428896601853558792) (lf 1144030864524427348) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 7896071249239915102252) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 1130517865612050452) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9739988966106397196292) (lf 3244369) (lf 882783599270068238) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 7527172381168909221904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592287) (lf 7896107282434980642868) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 918841536031588368) (lf 108862791794726) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 7896125281440327368728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963880284776317062) (lf 117661435084876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248936173) (lf 891813891691561016) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321931657363) (lf 11544059948) (lf 135255768875116) (lf 86321931657363)) (node (lf 16308920467) (lf 7527046288075924013086) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753999134904) (lf 138005084799080) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 135249326424076) (lf 7158066364012550996100)) (node (lf 1269907) (lf 6641530507245635469328) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 8265096202707324796972) (lf 12953526425) (lf 12953526425)) (node (lf 1126020867216195738) (lf 747682760361295894) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 13490004101) (lf 3309923) (lf 9932963860) (lf 13490004101)) (node (lf 12416589991) (lf 6420169582758764707864) (lf 12416589991) (lf 12416589991)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 1071946881670430756) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908614) (lf 900809545872900120) (lf 130853695766576) (lf 783713206245908614)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 9371909876321398472788) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 107762542248004) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 1008913530592428078) (lf 8781478938181588418608) (lf 6641530511650192507012)) (node (lf 93091568025196665124454420) (lf 8264952079822667284510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008921229187940496) (lf 1098963530625744908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153061709118619886) (lf 639585919782993928) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 882782499758440460) (lf 10000375941)) (node (lf 87421510402190) (lf 7822131135164449013776) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 1098963531296833558) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 3277173) (lf 107762206408726) (lf 24740957888523)) (node (lf 90068884478223274941366282) (lf 94568200896536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 9371909859828724056118) (lf 581699) (lf 581699)) (node (lf 197919140249672) (lf 137999850078246) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10035389090457605734408) (lf 10940022812) (lf 13154189380) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 8264952078723155656732) (lf 26941189365777) (lf 26941189365777)) (node (lf 114362699792520) (lf 792718755695558664) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443662517) (lf 108862053875782) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 900825489529700416) (lf 1098975073887125552) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 882790748645785614) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 129751499767816) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 107761669537806) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 9371729694952907980816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 13959913552) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3383707) (lf 91270471270436) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 9371756720948718764056) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 8265105220901695832128) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307900154029) (lf 936845489918836784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 10940039198) (lf 134154378182736) (lf 10134659219)) (node (lf 106114751766673) (lf 112160655638556) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 1130534357481406472) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783959) (lf 1071971070926241872) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 13690830915) (lf 891820484265033796) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 7895990184446622285868) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1130538755930636302) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 891787498916200456) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1153003977374351372) (lf 1204357)) (node (lf 84122774184073) (lf 5756068777307456864272) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 109962706092076) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 137998642249748) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9740205143287027277830) (lf 3473749) (lf 140747018665998) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 112159850332176) (lf 12282355879) (lf 12282355879)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 828752501791981604) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 954842291477438480) (lf 129753513033766) (lf 9961448974183116652550)) (node (lf 61026184060971) (lf 123155503644696) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 17248936113) (lf 138001058168888) (lf 17248936113) (lf 17248936113))) (node (node (lf 117108525670547) (lf 1008900885470511148) (lf 135256305746036) (lf 117108525670547)) (node (lf 31339638579221) (lf 6715398556030482104350) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 891797947766325260) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089211) (lf 1099008061853302892) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 6494001588452941152268) (lf 2483101701)) (node (lf 156134677913620) (lf 85771570872336) (lf 156134677913620) (lf 156134677913620)) (node (lf 516157) (lf 9371954890327439704108) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490135177) (lf 3260777) (lf 17181081620) (lf 13490135177)) (node (lf 11879620745) (lf 7895909108658213191704) (lf 11879620745) (lf 11879620745)) (node (lf 11806208975238779568176) (lf 112162400469046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1107975678689460260) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 1144003925751349272) (lf 107764488110136) (lf 26939175854093)) (node (lf 131403384971407) (lf 7822194192156302082076) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259970569) (lf 1130480481410842632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 1071964473856475204) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 900818892459933748) (lf 882802290967740464) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 100066161770526) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 1148555360443678910) (lf 6124994647185017716744) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 891789699013197836) (lf 13221666949)) (node (lf 1335331) (lf 7379472327789397770256) (lf 1335331) (lf 1335331)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 140752589652176) (lf 11007123492) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 24740957921293) (lf 3342711) (lf 10067181590) (lf 24740957921293)) (node (lf 11745452171) (lf 9371720692151699734552) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 1630363545496281130) (lf 1130533259983028262) (lf 1630363545496281130) (lf 1630363545496281130))) (node (node (lf 97316511015049) (lf 963859940924637212) (lf 17181474884) (lf 97316511015049)) (node (lf 1369121227842879504) (lf 7896026204447548293148) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15772246155) (lf 882790748243132424) (lf 15772246155) (lf 15772246155)) (node (lf 1103514964915290292) (lf 1071965573368102982) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 954868685058244672) (lf 1153052358302613552) (lf 118208171548823)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 3285391) (lf 17180983304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 9530310670) (lf 13355786375)) (node (lf 11611185285) (lf 7822230214356251344912) (lf 11611185285) (lf 11611185285)) (node (lf 499757) (lf 9371909855430677545006) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 1269864) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 734172510832263184) (lf 108862657576996) (lf 95118293082253)) (node (lf 97318390292621) (lf 7896026202248525037592) (lf 97318390292621) (lf 97318390292621)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1067481769849749676) (lf 96767425970224) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 15838576728) (lf 14161207443)) (node (lf 1581233) (lf 116558702215196) (lf 1581233) (lf 1581233)) (node (lf 130306155323589) (lf 1130538755527983112) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577650871) (lf 10402725976) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 963882481382768716) (lf 1153035866970128452) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 7527082324569524437036) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254360342726) (lf 1130493676355878932) (lf 135254360342726) (lf 135254360342726)) (node (lf 3522833) (lf 936823496263729160) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 101164465455116) (lf 1204359)) (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 7896125292435443646508) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 1130534358286712852) (lf 1810635) (lf 1810635))) (node (node (lf 10268778631) (lf 3293529) (lf 6789077440436839301140) (lf 10268778631)) (node (lf 15503646887) (lf 117657408552976) (lf 15503646887) (lf 15503646887)) (node (lf 12953575607) (lf 139650057355316) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 891802896575283236) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 734172511369134104) (lf 17181229094) (lf 96216999387271)) (node (lf 61026184060943) (lf 9371900836136794882072) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 9371954907919625748556) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906513073) (lf 1130537659237564472) (lf 15906513073) (lf 15906513073))) (node (node (lf 117108525703317) (lf 819750800632234030) (lf 1153018272770555942) (lf 117108525703317)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 85221547114508) (lf 14027432137) (lf 14027432137)) (node (lf 25502318652) (lf 1130538762775740532) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 1153012773467504652) (lf 4630618117)) (node (lf 846763051944411276) (lf 6346391609265000529936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 8264952088618760306734) (lf 516139) (lf 516139)) (node (lf 794711) (lf 1130512368188047382) (lf 794711) (lf 794711))) (node (node (lf 2885787659) (lf 3195245) (lf 882786896731209748) (lf 2885787659)) (node (lf 101166882275492) (lf 6420178589958019465240) (lf 101166882275492) (lf 101166882275492)) (node (lf 1441187618913452080) (lf 116560447045686) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 878296495806578716) (lf 12348883000) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 7527055294175667142684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57730333745161) (lf 1130484879457419272) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 1107993270875504708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836387863) (lf 963869287243235380) (lf 1153030368069730352) (lf 47830836387863)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 10403037198) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 91268592222216) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 140746884317196) (lf 1006706695)) (node (lf 417827) (lf 9371720687753653223440) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 8265042160611307880494) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 11812429872) (lf 942183) (lf 942183))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 7305658333195195957270) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 95667712540696) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 9371864829330008408128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234301610) (lf 1130537658029604902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559501) (lf 1144003926019784732) (lf 129755660517446) (lf 114910844559501)) (node (lf 12953460911) (lf 105563585773596) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826975031351) (lf 1130538759688732742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 13423108168) (lf 891813887195267128) (lf 100615985488019)) (node (lf 65424767508503) (lf 9371900839435329765406) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 85221681463310) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 792708307113869320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 135249460641806) (lf 11208417415)) (node (lf 15369281669) (lf 100065222246416) (lf 15369281669) (lf 15369281669)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 15973179502) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 878296495001272336) (lf 129753378816036) (lf 112710479093893)) (node (lf 130304007577741) (lf 105563317338136) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (node (lf 1648378493627318318) (lf 1071953478740197424) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 29139004465171) (lf 783720897659125804) (lf 2097240) (lf 29139004465171)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 698140415009931276) (lf 130306960629957) (lf 130306960629957)) (node (lf 140204310192311) (lf 138004682096728) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 15033720928) (lf 936857580050448454) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 1130500273425743892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408153) (lf 140746616012808) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 639588118806249484) (lf 90119)) (node (lf 48929945329673) (lf 17047249022) (lf 114356189331536) (lf 48929945329673)) (node (lf 35737953558581) (lf 9371765739143089799212) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 891797948303196180) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13745036271623) (lf 3342663) (lf 792711605648752654) (lf 13745036271623)) (node (lf 1368103) (lf 105562780467216) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 7527172400960118521908) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 16846340214) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 900809545336029200) (lf 96768163708966) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 7822320290746845429784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 9371900862525073948744) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114718383) (lf 1130538758212337712) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 2097256) (lf 46732801155093)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 747682759690207244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248985273) (lf 130852286480488) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1597579) (lf 3227943) (lf 9396092940) (lf 1597579)) (node (lf 101165338624136) (lf 9371630615761105649680) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416622745) (lf 123156845821996) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 16845553686) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499205) (lf 3539297) (lf 107762072190996) (lf 110510650499205)) (node (lf 11879637157) (lf 9371954874934276915216) (lf 11879637157) (lf 11879637157)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 137999715991588) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 810737553325326360) (lf 11811881008) (lf 711647915559436422)) (node (lf 91276186993368266130636814) (lf 86871887822876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933166964745) (lf 139652339056726) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153052362329948336) (lf 1130517868833275972) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 117108525670533) (lf 13087653934) (lf 828759094365454384) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 7527082316872943042590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 1130533258238197772) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640382) (lf 78074452492296) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 8707655913298387664908) (lf 10000343173)) (node (lf 1302559) (lf 7379409277394614468624) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 100067235512366) (lf 1548459) (lf 1548459)) (node (lf 1040415) (lf 137998776467478) (lf 1040415) (lf 1040415))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 91269531746326) (lf 7453250302387237781643)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 8265096208204882935862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621353597059760200) (lf 936839992360697894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035244958226898321416) (lf 900805692213452828) (lf 108864805060676) (lf 10035244958226898321416)) (node (lf 8781505959233624260750) (lf 9371729701549977747484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114362699792580) (lf 1130493675550572552) (lf 114362699792580) (lf 114362699792580)) (node (lf 7852433461) (lf 1130517868967493702) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 963870386754863158) (lf 140749300236336) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650886656068) (lf 1130494775464869902) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 17248821441) (lf 114358336749576) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 91268994875406) (lf 4764852231)) (node (lf 1351717) (lf 7822203192758487072784) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 16845930564) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3506557) (lf 936831191771381782) (lf 112709673787531)) (node (lf 59926672416781) (lf 98966247473176) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 7896161332227578953792) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429720636300764741676) (lf 1130511270421233712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936845489248256136) (lf 864780749256523806) (lf 13959495760) (lf 936845489248256136)) (node (lf 12953460909) (lf 7822320292945868685340) (lf 12953460909) (lf 12953460909)) (node (lf 1495254455284244492) (lf 1062934733338279944) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 16577880279) (lf 138002668781648) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 963880282359513160) (lf 140749837238328) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1130534357884059662) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 882780300735184904) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 82472767504396) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 1008923977362178134) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1405154423445291032) (lf 8265006130714777223212) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48933972287513) (lf 85222083985428) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 1153029266276384782) (lf 79791760533807327459983364)) (node (lf 10847144912193109418018) (lf 109960827043856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523358271) (lf 8265042163909842763828) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 10939924496) (lf 114360350015526) (lf 1171471)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 1035937878814244998) (lf 123158993305676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960209) (lf 1130512370469748792) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190675) (lf 13087637548) (lf 17181802604) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1130504670935449612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16510779576) (lf 135250333057128) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 1089541) (lf 3326251) (lf 17181016076) (lf 1089541)) (node (lf 1269899) (lf 6715317483540607893520) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 9371900847131911159852) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268844169) (lf 3178857) (lf 129752305074196) (lf 10268844169)) (node (lf 11879637129) (lf 7379400274593406222360) (lf 11879637129) (lf 11879637129)) (node (lf 17114325151) (lf 9371810780636921724982) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 1130534359360454692) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 918823944382414872) (lf 134152230699056) (lf 783713206178758790)) (node (lf 131403519221927) (lf 7084324429206577840156) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 9371954912317672259668) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 138001863475268) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822122132367603810436) (lf 1144009973803499566) (lf 1153022671488221232) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 9371756724247253647390) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130537656284774412) (lf 14430150867) (lf 14430150867)) (node (lf 9445881521099734106302) (lf 81372987424776) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 8707745985290935238668) (lf 11074117765)) (node (lf 104464276209814) (lf 9371657637358869921808) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 140752589652176) (lf 1130537656955863062) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42333143932939) (lf 3162487) (lf 108861718052886) (lf 42333143932939)) (node (lf 11745468587) (lf 7822194189957278826520) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 91269867831334) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 10469531676) (lf 129755526299716) (lf 79724190736521)) (node (lf 35737416622097) (lf 7527091322972686172188) (lf 35737416622097) (lf 35737416622097)) (node (lf 114362699776136) (lf 1130500272620437512) (lf 114362699776136) (lf 114362699776136)) (node (lf 16443547861) (lf 138001997692998) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879251) (lf 918839888039215168) (lf 1107982273276084272) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7896125284738862252062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130511268139532302) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 108861181181966) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 7084360451406527102992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074909) (lf 8265096203806836424750) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 16846028880) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 1335363) (lf 96768029491236) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 7379517368183718068248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 9371909865326282195008) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 1130517867491098672) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 10603749406) (lf 135253889826896) (lf 12013707411)) (node (lf 12953460909) (lf 7896125283639350624284) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871749) (lf 1098963530357309448) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783927) (lf 1130534362313244752) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 13691805772) (lf 1153030369411907652) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 698140415546802196) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 891787499989942280) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 90169349013516) (lf 1335429)) (node (lf 101715094462613) (lf 5829855753602429288464) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 9371846803936382615596) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438467608) (lf 1062934734143586324) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9740205143287027277828) (lf 3539285) (lf 1153052356020912142) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 7822338300747308433424) (lf 11745419399) (lf 11745419399)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 1130504672546062372) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 963859940119330832) (lf 130853024677926) (lf 87420906365067)) (node (lf 34637904994343) (lf 139648178307096) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120453701) (lf 9371900864724097204300) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040730801) (lf 1130533261190987832) (lf 16040730801) (lf 16040730801))) (node (node (lf 117110136283283) (lf 1008913530458210348) (lf 17181868148) (lf 117110136283283)) (node (lf 64325255864371) (lf 7084333437505344225310) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 1130512367516958732) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056435) (lf 1130537662727225452) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 7305658327697637818380) (lf 4630585349)) (node (lf 156134677913612) (lf 7822122127965194256400) (lf 156134677913612) (lf 156134677913612)) (node (lf 499763) (lf 6715425586424339398702) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 882790749182656534) (lf 14832803997) (lf 14832803997))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 6789194534027151147028) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 8264843990133075312664) (lf 12416491657) (lf 12416491657)) (node (lf 1441187619047702584) (lf 7896125297933001785398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1130538757407031332) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 108863999754296) (lf 44531361898509)) (node (lf 131404458746023) (lf 7895981168451274506268) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333810761) (lf 698136016694919176) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 918833290969448500) (lf 1153029268558086192) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 8264961087021922041886) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130484879860072462) (lf 14430134419) (lf 14430134419)) (node (lf 2105599) (lf 6493929528659879837704) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 8707754992490189996044) (lf 13221798021)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 9371810776238875213870) (lf 1466523) (lf 1466523)) (node (lf 17181712592) (lf 16845668388) (lf 17181712592) (lf 17181712592))) (node (node (lf 42333143965709) (lf 3449251) (lf 135249997512726) (lf 42333143965709)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 9371846814931498893376) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 963856087936163868) (lf 114362497499206) (lf 114908697059465)) (node (lf 11879702701) (lf 8264961085922410414108) (lf 11879702701) (lf 11879702701)) (node (lf 1053954476615417994) (lf 1130511267736879112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 1144019869408149568) (lf 7305793459875714990136) (lf 100615582834823)) (node (lf 31339772796967) (lf 123155906297886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 1130517865209397262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 129751902421006) (lf 10134610055)) (node (lf 15369347237) (lf 8264952072126085890064) (lf 15369347237) (lf 15369347237)) (node (lf 499741) (lf 9371954891426951331886) (lf 499741) (lf 499741)) (node (lf 1925283) (lf 2056296) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 711647910458277904) (lf 114360215797796) (lf 112710479126669)) (node (lf 97318390243469) (lf 8264961083723387158552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 7896125307828606435400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 138000521297968) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 15972810840) (lf 7748434236364146507923)) (node (lf 1450129) (lf 117658213859356) (lf 1450129) (lf 1450129)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310421719) (lf 16845176920) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 1144026466477916236) (lf 107759119564868) (lf 1253401)) (node (lf 135801968320663) (lf 98967589650476) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211594469526) (lf 747682760227078164) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195157) (lf 1153035862943596552) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 107761535320076) (lf 1335431)) (node (lf 84122707067016) (lf 7084234350616960499728) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515703) (lf 8265060173910305767468) (lf 1515703) (lf 1515703)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3318163) (lf 90169885884436) (lf 110511187370119)) (node (lf 15503515783) (lf 123154966773776) (lf 15503515783) (lf 15503515783)) (node (lf 12953575599) (lf 7896161325630509187124) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820014244) (lf 1130512369127571492) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 96217938927759) (lf 702645109250031640) (lf 101166881374256) (lf 96217938927759)) (node (lf 25841409253391) (lf 9371909843336049639448) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852103) (lf 117661971955796) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248690353) (lf 1130538758749208632) (lf 17248690353) (lf 17248690353))) (node (node (lf 99516071190661) (lf 864786796906020910) (lf 936839987864404006) (lf 99516071190661)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 137998105247756) (lf 114912724066449) (lf 114912724066449)) (node (lf 25502253116) (lf 5239505895649074839560) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 7305703363693911605260) (lf 2483200005)) (node (lf 990878240020267148) (lf 6420178585559972954128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 9371756733043346669614) (lf 417835) (lf 417835)) (node (lf 1040481) (lf 1130517865746268182) (lf 1040481) (lf 1040481))) (node (node (lf 9597722763) (lf 3244397) (lf 891794095985967124) (lf 9597722763)) (node (lf 96768164659336) (lf 7084261376612771282968) (lf 96768164659336) (lf 96768164659336)) (node (lf 141300197695665) (lf 117659958689846) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 783715955829489692) (lf 130854232637496) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 95667980976156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 1130485978969063432) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007157) (lf 1130538759554515012) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 96764003287088) (lf 47832447000599)) (node (lf 134702591025301) (lf 7822284265248361283614) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249067201) (lf 96766150443016) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1153051256375050252) (lf 1543577607)) (node (lf 1351843) (lf 6715398548333900709904) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 9371846805035894243374) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 16845766704) (lf 843843) (lf 843843))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 792716003695263766) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 7822203197156533583896) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 116561118134336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1107976778201088038) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 774708756708950046) (lf 130855172161606) (lf 792713258540826760)) (node (lf 11879702673) (lf 7896071240443822080028) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162573) (lf 1130517864806744072) (lf 59928820162573) (lf 59928820162573)) (node (lf 13798732086116386258998) (lf 140754334302278) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532435) (lf 13422362691) (lf 891813888269008952) (lf 118208171532435)) (node (lf 30239992635415) (lf 8265105202209998159902) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 137998239596558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 1153018270757289992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 17181032462) (lf 13355901063)) (node (lf 99517413499013) (lf 8264961079325340647440) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 16846274670) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 783715955024183312) (lf 130852890460196) (lf 112711552835717)) (node (lf 103915460010125) (lf 7822284261949826400280) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504451858498) (lf 123158724870216) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 17114718443) (lf 1130534360165761072) (lf 17114718443) (lf 17114718443))) (node (node (lf 15944596496389) (lf 810742501865848876) (lf 15838576744) (lf 15944596496389)) (node (lf 7717953587) (lf 9371900838335818137628) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 10403020812) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372058511608756486326) (lf 138005084799064) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759301641) (lf 15033172035) (lf 936857581124190278) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 828747553519894548) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424537) (lf 78074720927756) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4631a84e50b0d4b3e3ca877d0f614b362ce872aa583128c3ca87650f761ec295ec48b25814a6623a86e50f3d4a5e45188a510d9093e115824ea5071e543e0915d89461eca264c62104a106de1b18722836306c400a81b6898f132422184c6a18f015427a402b8b6e00ac00e85f90bee1af42874e258db2155a0c5c07f03151ffe3ca87650f611fde46b87fe831713442f986bd0a2504b625687b481131a8c365400b80be0184031805d0112050409f812d22ae41bc8679123221a0cb40c586a100151f3e342826c8017456c0058001054e4a5a0c5c05b22b609840058001054a0a9c1fb90f522c21a14352915c825b04fc098805f00c2017402d818b1c4a418c86390c9065a04b493c84a7049d062e268813f028204c4030805d00b6062c3e7912520e2443c3fb86c1257a49e23e7c18b027e0224098806100ba016c3e787f72506445c35c9299254614fc885528380b64b3438b90788fef1fdc8338331222d1fde197832d20f11f3e8349107225a0ce4966418b827e0504044806100ba016c005800103164494838910f065a49e48b383ef07ee0a9c35190f70d0a1b2445887cf103209b417591690f9b1c6c3c8418b8262018402e805b03161f3488987f7259a41d23fbc32d20e91f360c584d10f9a021c044813100c2017402d92830fee419c94c812d221614fc28681e703aa2bba3fbc13100b61b043fb92cda4f21b0426892bd825a079c289528383160224030805d25061c7c88e5283865a1b0402d87f7a54614fc83687f7054e41920c5c4d1027e021c044806100c6016c88386c10a264a8c89491270bc614fc35191210fee13740c590ef0b7a16fc851912f02da014c1e381b3257a076c94152cb89521eba2e8c5cd0ba218b226ec00d00021372964c38b08c14b1e31a858aa58b1d4c3c752c380aa06ca960c46b0971215e95688569137236445747d58faa226c30a52bf82da07c23dac7950f69216646388588f9b04fc02f806100ba016c1ea92bf0f9a418c86390c9065a49e295fc3d5027e0504044806100c6017402d800b0002455c8379123221a0cb413082a50d420a9c8ad9297a1ea1a148aec6c911621f3c40c826d05d61c748ae47cd827e0504044813100c2017402d84d1257e443c72c9067220e396c3e681290026031494c910b0a7e4a8c28686630bde13dc2b9862c8f9b4afc030805b0282443c02e9067222604fc8838089061e0cc488b9299252e14fc951871d0d7a44543e6911aa533016c88984d12582144c35e9298a583444c2f99299a2364a642b0871d22294afe1ea813f0282017402d9279257e44941969070a57f016c1ea92790d8204fc030805d257e4a5c29f92a2a57f0f5402d92790112017495e832f065a0a9c83c90750fee419295ec6c109a204fc044805d00b641a419c8513225a44a42f99131253215843fb912b21de0aa438c8790a577133c12f805700594ae62d7862ca56f4aa430a52b58b7a1852959d2af0d91231646c88c4a563379c6f2862ca55f4ab445848a98d3a015c27b47cd8d560034005867f0d9e1b2445787cd1152231433087590df521e644f887883171704004800103154ab646d8818a557170458348bf82de1182410c053078e06ca3fbc6a30d06002c00088bf0d92036445c826d0faf1f5c41040c7845e031a26ec6830d92499c270418b8c2a137444c88db01ae1fdc0c552a9916a4a9e463889aa3a71a8c35291d2a54b134428652a389a2143a950c6b90d820cfa949c4d125254a7e9328dc8a53b09d4016529b8666118294cc6a524d54a5e8369121065a442a94ac795054a1aec35f87b4a5271b04287529184c20a92947c16d03d5485e3199216a51b0b3c1ab8342a517120c1205289834e06540165287832206840165285859e0d0a941d12324f2441a120c63704814a0631a85d8a4ff0664016527d89a2144a93dc4d10d82144a93cc2610d820a9293bc47d098921de43b87e991a21fa245fc6a324d5212e46888be8fb71f6c425527591b621d2939c00d00021a2437384df117e234443b5271900a2282419c8e1106549be43c889f103d1376006800109ba185443a88db1131486631c9218a4db212446b88068f5f1e543d7526b801a000434184df24d31b24933c87511b622c2932c22b045e049a92cc35d24b1498e42488d711c54986167833ea4bf484c473525d81921b7c929525b835613c42f05259885a1302211c4232439495e07e8242a4ab098c1328460a4a70b3c184522f891248ba928d23b096d493e433880591c220123f9d23b09691f663ec87f2a49b09cc23f8302a497048c12852498756491e433884791c2211a922c4d309aa18b2921c1790e7e176a920c4d10d7201fc287523f870648f6167847f08c148ee46f8866a473120491bc19b097548d6121823f090206ca919c48b0912310a918c32b087e0faa917c37d07d548b620e8224a45708ac0e9824ea4531a6427c5227902e489646c8822825704ac00d812c90df1f6c4374839919620e241bc8ed106d488e0b6802ca44308ac128521f8b5e176a46fc8e111bd203e476880e91d723b4475521d88f2130290dc47f060948661148101242f120c1215215891611a41a584b901aa21b411b92138fb2202a3f7c149097b201447087ee848308a40ce8240897708a41204435897a10d425d521188d208d2907c0b5044d483620584890975) (ReplayFast.packedGroup 6 0x4e1e22a844f07f513fe35384cd270e13faa0cc1cb0059505e08b802ca80714c4a0154158c6e06caa09c7330efd4e4e34182938d5209649ff8292861b05b49c94307860e111c18654118a824a8aa07c07524f948a629892288a1b13442f1850c8a271344289411581760452a06c04124514e5603a923f8d724a8a44dd3950a01208e353882311364d6a2bfc6950afd2186252923e9017202c22088a510c150260b69408a8170e440d9482d90c620b243ec61b0be9208e12c84cd104621f4149850307aa178c0f8540987ee07c226fc03d01b2137a981c25901120c6c981530584b20c6c982540783e250160118128a807010496b92672451500604b93ffa6021b229fec01302514fee34186a726854d8631c936091232384448522989961a0c91453f984c20b029fbc0610d924f6c9f553e9a49e12ca9aac4cd27d149ee040927a8ba7174c9aa44e1899613829fac25905254efe12c86a9277d4fce3538500a73309649d8832527314fc618793a6a7df1a9c9c553ed82660242998c07d04c20fdc99853eb8066081c04953e98bce140a9c1c25927054f9e354939ca7cb030431653e380f649f29f0c6830d461b1a9efc13f01214f76340935aa68f1f949a386c6a7b74d1c3f253d989a201fc2f9851082d701a40b553d78c6a176a287c4d100ea143a9d4c0610d664ea245ec8db11794f561ed8855012d1fae46c87eaa7a70b9c344856127754f4641d83549193008c09746fd8dfa20b443188c8a79f1ef432a485b91da216c22053cd89461efc262539d84b24e729e3c5e7099a1ad49e393cb87b24e7a9d4c0970e5a1d849d4882c8bc31dd41ff45dd8bba186c2f053bd80da4ef29e4c7750bf513e626784f8a78f4e4428153c58a021fb608a87ed11014f0e31b823ea783188c2fa483b9076208a9dfc3d9052515fe26780510afd0ee61dc83b108c14ef63589391012d4c1e0318899a60e024a04bc259012d21d643a85c111b6226430c53bb8d9e1b9a9dcc3bf03614ede338867300594ed61878128a76713341f29377273e4e469c888848aff160427b45718afe15c431645ed8bda18b29d8c6ad0a014ebe46d887527014eb63b2867aa757018c35853a990c62352455c8db11561982467c8d9119d144e3ba8512a74f02fc0a88128a633096403080978d664c6204ac0950002025a9d2c4cb006e1382983c7e510c6221c98a4763842e4afa3afd30710e919763b1865d0ebd4e8e01b9380a743096435983e505254e7e12c86b505254c3612c81ff07b24c3404a539d86320a429cdc30f025d4e66442939105214e5e02692d28d63133435885e50a054da6257824e917322e441642fb8d520f649b4930127190bd617d82f508c14e5693a887ea7270efc0d95391913e20aa9c7c2fd0b02041a9c6c67f0d914e2e3f28863110e14029c4c6b70efe19d438553878d924e1697288aea7070c6c148538189961a342df84e0a5eb13442a092f4a6ff0204949537d8b5e17e29bdc7330d3219ea914c5c109c1071e2679228800b017c0e3800501254de61f293689173218c45c86c4a6ef1ac42f58502a6eb4d6c03188b701261f8e44f87e288031af403a851087ff0ffc2268400a6e701140a79336a5b3095c96c536984b24da29b8c25907b60a4c98086caa6df1c2c3db87b08fdb23443f6536d802a00440f5536b802207b29b4c6a900d20a4a285c4d10a1505ae12c816b03f60f6414981c710521fe646387f887a701ec28741ab84f206ac1e7c3d3088a0f3a9b3c1d50bf14d960ce86370bb507ce0f990a5040e44ea0f9c205041642aa0f7c1f3003a07ba965c76f25954d8e0b681aca697169c9a55361804603ac91a535f81b24a6437282f126bb239441ac8cb10694d6e35386c8a6b30b2419553578d3a0a129aac5cf0c594d4e05f8102a6a31c2c39242518892110c12842a5894e12ac152534f899e1a741428193035200b407584faa69b12941fc534b8f86195a9a4c16d03d94d1e43188b8a68b1aa403693438d924d0645788d910fa1402136c25700760bac136533f82da06ca99ec7c50e554cee05f8128a67302fc0925337817e041a977c44125de237299ac19526514cce13093318d7e0a92997c7c70cad4cb621784c690a3235c428532b899e1a6427d86370baa12ea994c63709754c9e182830d05a20412121c22904854c9621784c0a6470adc3c75321817e041298fc22f045204122d8c5b10e794c7605f8126a637098c168802ca5ff018c97f531987b60a4a98bc01f0cf54c5635a8501899a1402989c4cd00da140a988c81d119b231c466530f84c21aec33d530d85264c2e91287dca613024440cc819260f236c3ef48b3916620fe468883ea60b1b1c981c29126034894457483b91b220ea97fc4cd0a02024497ec87d11b21f7297dc01d0046049a97cc53b0a42356a97bcf1d073a387a2e3c5c711c6224e46b8892a5eb012c27c52f38cf61e5c39c862ca5e3110443292ef91da216a976c48b09694bae26584dea5d3133427f52e7902e4b9646c887ca5c718843158586a5c3095c13652df857a0b1414b80b68e6b1e5c39a52dd89961a0c29684dea5b71fa440d47358e6a18b296cc39d0d0a00fc13752d78d0614c43644855881e208c46c8854a5ab4b540a1813520e14b567ff813d20454b4e0b681ae84a70754129410d895e1eca084c10900260432915c4a72455)) (q (ReplayFast.packedGroup 6 0x5426049800b01291106354806127964fd41be8491065620e422055078d52541634286c6aa0701ec91f550180664fac3af92288d1b171434654ff806e4d3aa7ec6a90d9153ee35492d6a9f3178c28543238d0a00d4354805d0fbe1f7495692250f9e09bc46893cb27ea0df4236831f064620c642d883105e153de0198533291d53d629d8658a9a71a74a69540b8d22502aa79c167021153c602684cf0baa00b427d80eb036953be42c840ea9db014427a54eb806608149a754e980625382a73c685294d539634e805709f5538ea498094a9c30244a49c7e32925537e3538529006a537634294cea9b700c497f46db8db60b6aa6cc0370125535e34286a32566529a9f6c03100ba4fb2a6ac16d077606caa69c05709f1534601886a30282533e9a38090865b0cb49d354cd864a4f2aa65c20b01294c169828102a99314fc46c54c783f2024aa62c6a32685071e02a81c691b3014446c54c38d1e529a9c1c6af2705530635788c6a97b0e7ca5e54bf8d224baaa58c6af006204cca5854bd8d1e09ba356c6ad0062050497f54bb8aa21b72a5cc38307f9215e42b840ea96f01dc44054898b825222a5ac6af052152ce3578061027652c619294af81224c2c148408f80ba4ec497e808ea7fb4ff405b54ad8a421b1aa55d26925d552a6037814f017e2202a53c03b05c64b82a52c041073a09baa51c06907b24fd2a50c06d0d521a0c28d9342a92f010c28d949704dd527ea3f88b091670d544598658a93b198c951549b88fe494aa4cc1cf02ed525e95688b126b552563609410a92722dc32c549180861a44a47839d10f61f5c137548f8b821382a46c0430d0a49a4270548b8a62522634892e124de1382523ca93144206f45235487889e0c223ead3550bce1f5444154858d52520e96c94818d0a4acaa3fd2ad04dd51f61ec9392a8f7066c24094798c7212eaa3bc0430d0a1b1c4589275255a4bac970855905ba4dcaa05c04309c209bc2de940aa7cf1aa49f354758fa6213c1f5458f80c24faa2c4c5890c3a163aa1bd22511024e7c011943691031ad40369225276a0a42417c6f30e49166e35385210a022204972882f115e166aa39c33928e31aec948541782da505c9a4546f805a0774092546da8024ecaa35c6a72681514ea2992e8a6ab01ac9aa5469906a11023f6c06727620c743f6546785ae19eaa32d2670cb1518e0bb802ca8c3175427d545f89421312a2ec7530bad21de34480bb007a0b9c06f887725d5516e2eb81b2a8b3156c96e545789521182a2ac1bb197d514e9538882a77f01a49df487590ea21c2a28c6b924f94f9e9f393d4a89f1b2c98a5441a8824f52a26c8af28974b9498a5449915e511e28a8658a88b4c5497288af278d510e25792208d974b943655441a44a1b2aa1fc3d5052550f6457935aa8771b5c45d5439a4ea22c496b543787aa07c2a1ac20921f150ce0cb8176a8631a0436453b3807a4eca346c68d09c150be0df8502a85722bc91293f48b37166c3638559285550b63419294a85719f427b5423a84643d2a14c38502ed509e31c823ea84b176431185868d9b13dc27a86990bb51b2e45786598d9a19643655423a1f2179c86241c78baa071aa0dc075254950362a980c6a8133a7474f862ca803499c9e353e7a6024f1a9eed3c70d060104458927509c14f5603293e6a7971aa414853c78d061b1a9c8d31527224e7a9d9c55d25b94ea63c987330f21221e0338886a7331a5427b537b8f8a131a9bbc0e300594dd63e384c6910f4c5435a8319110e20b414853718d8214429afc6a926e14d3e2949374a60b097c9a75235845248d294ac6a92609137e26584dea4b71aa498152578d525002925c6ad273148be03093d491db01b49e348e188ea4d7a46dc26125292366267941a91af01f4a0448d38a4a4f72468c05d27cd232e1ed93a8918f01849ce48bb899e4dea456c06d276522962669376914701b49e547cf84ae1f3a44fc63524b5227631c925684d7095c135427184ae09c2137c25704dd136e26584da89c7132c271488d880e48ba146c2590519140e266850285230964148428f84b20a3a445c4ab249521c6298940c901b21c440647f590e21fd2444c8a51145218e452888a9003229440042cd90c60b323f2c8630fc9221644f889c90bf227c44247fb913e1fea42ec8cb11111fc646587f09093235c42447d391c21f4a426c8ed10990e0646383809087231c469482f91a222323f3c8db0fcd1f2e46c87ca8dab22ec36a4661915a1982220c85f08811f4e42e84408703210c1c042cd905e0b32007c7d3001d1f463e8800e8f971f2c00753c384524f0aa10c6b90a154ec603393b0a73f01b49cf440189a210029d5c52727550f4e26883d2854b0984152535784be4d5a2d8c7970b6109b6345826ca62b01b498a42538456094a712c4d31c49431e26790c6a2bb1e548ae52178452485a0bbc22d02ed1cf63cb873c85b7098c16d47ad8f2a1eb23d8c7950f611ece3ca87b28aaf134c2ab423d845208f211fc229047d09161148244850b097c14244f5899e13d227dc4cf09f51b763cc86dc8a231344288438f84ca0e3a2ddc4d50b750936115824c849708ac125541f88ee1e7227bc4cf09ed13ce26784f2a7b31af49ec52cf89524b3a086c795021949e604092789153133c454541d8d52500a840c06700da4202a0dc57709ed) (q (ReplayFast.packedGroup 6 0x146c77a48fd9d7e0c646e646698cd2112422d830911fa18ac1168621045e3da417282e71b06097c95d802d0b1a268c76989ee93470b9c2688d95045e08b41728d8325763644310862b0b1a361c22d845127360cf46bb83190dca268a9cdc06d0d6a378469980370a3a3e56117822b025e49941878131295d3e0e98580909ed3112422d8309131d3d4624684b69e6308b41178989131600b2769ced30abe156c6c84ed39b321584792498f845a08bc4c6898f0059385e267898d005937860ab92648cd3112422d8309045a08bc6d28669005a097c75482e31319261e2a082be8cd3112422d830911fa3b4c6d2822f0456133c2688f311ea200f435a806d0cd23aa4171869125c2378440b46698cd20a144c38f829bc348949ce8291273637824c3ced309a23d4403686b5099e3cc428d8683130e385c42f85009c2f01b435a822f045620ac45b93d5052252b46f0830f1ed2359e0ab8124930f133c79884d11ea2146c769806d007a359c161813f07760ef40488e171f2a1f7c93a868c91fb18ac1168621045e098401684cf09a21634b128da51e623d4401e88fd1d520aac6b38f83027e14d403186a7127b1a0ca6748fd899e3cc401e822905c6262c49e80d71f0623f42688f51099e3cc428d87cf130e207c05987e31ace58ae0318090ac4b188431584cf0b1a1344b1282e50d16262cb158d911b2a010c6d086a70a3658b695987ceac57133c01d85611e5a0b9426884cf1e421a2c35396298f9e589e95688b10d89589626884cf04525894173898b127a15842af80d71e4a3a6479088fd0556355479685290b52261ab12c22d045236446ca8d830d120aa41558d8d1a66368401b853500c61a9c36388b1116e49d43f184e1012616f40fb8205035e35e2b11c2e51b0558860989264ac3f08bc11692bb1b2200bc02480531a6635e429a86c7116e1f8cb0e820505523632b0ec22f04560254a8d8131024e35dab0dc5a924c9586614b829924f9585e06d8236ac2b0a5420e82c2ac2710cc111805305891ba637486ef0cf55846928879eac1f1dd40f385f8ac1b12241f384b72c17214443456098f321b6431656078c6e031405f862d0896090a274c59d09d2153ab02c1df03ca00b2b01c5af0bb158061e395e0abff0b541a155fd894e079c1274cef8c7a18fc67755fb894e074c12555f983aa0932afbc1d5049d57d625381e304951fd63fa88a6abe703f412255f18c4617e2af4c3612bd157be23980d5046d57b631f8641178957ae297852d1ff947d68fa8fe90a7647eaaf4c2950681579e30185caab2702bc1bb9592abcb066c1e755e3815e0ddc0b455e18d360a12aefc76d0f21577625683458eda1ec21a0c345089e0d02aedc19d278556e624095b8abb30a541ff55d78f7a574638395d0ab7b1df4ade55d5833a1762ae9c1d90449574625687b2ab9f18cc91c55cd81ee08fa1a3c343055a0d1aae5c7c30ca5572641b8326ab8f0b241a688e0885b10b4adf55c5831a570e2db8176ab831f14a9955bf86ea4dea92cc49f24b1569e21895a689830d7426048939126238aadec1db07f956ee06482ecab73066c11e55b782f25582adac3ef00fa4a3aad9c425098556c62178372ab5f1dbc3d855ad8fa6213c1f35263a4c60ea29e7c5a10c624f3aad5c179047956a614a833eab4f11f426155a586ea131aad1c49f06c61312ad0c3ab10b62112acfc6e50f4156763dc8652ab371d1caa155998d361e3a93fc0af086608940af822702da01dc08c927eab2f1edc38392caab2b10ec1d5559388660b12449c8930b955646150934cab1f1bc4375867aa6eb10c49ba553b8f8a54eaac6c4710e8e1e72328c36f2799168e2d186310ca156260789588ab1709cc1e4558981ca00b2ac3d23b0f39561634a84f88fe71fcc3ce558385360fe2ac0c4b52aff48ec3cf55598f865562abec0f902d155e63199578aaf71ef4aac5579a42e12ec02680e9031a00b2aa1c4712a861e72abbc69909ed55d638384ad067e01e41a15571890655c2ab9c5b302ed55c63199522aadf10b4ab6c09d044955ae23b95698dbe1e7aab3c19b0799559613983caaac716bc2fb55618e7e0f32aafc0f5047955761b7955b8f8a5542aacc5ab0cad555e0bc83ceaaab01e40165553813a0b12aa8c431098d214e41c8852aa9f10bc9bd554d8de603e4184441b893a106c26042efa6ba0bbaaa5c49d0836130aaa4c4ab2a6d551e35e850aaa8b060411a5543a4c60eaaaa0c455060954fe2d785d6aa7b06a425d553b884a131aa9cc7c72a6954ae1be885a85e70e641794565aa561592a9bc11f244154d63178652aa6710b41b9c373098d54c61b9952f8f8e4cb2a96c11f068554ae42e8808aa531af4287552790c6239aa92c8e510ba159aa91c0f504855446029951088231274208921ca1bb0a5419e4fd78c66090a7dcc07f25493ed686e8fb900da01ac7da4fb9a1ba3f5c0348fb8a1bb017c030806321b9548603085270d6a024c97e8502aa3f1a44a535349842a4d22a8ed4bd073e215aa8dc05d02720232a52c205294a206404a5519808652f49379380a44701dc911551782da4aeaa8ac6b50521544ea53813f261105be0b7838ea8e701e4a3948c980ee23240fa551182e206b2a87c685006a1f7c3ee92ad244a1f3c13793cb08da0b24220550d806a04fc98494e6aa1751cc19c81e7025d) (ReplayFast.packedGroup 6 0x7dc116822f04c20aa469d8e0700b23da269dc229045634ea6a4c2291af236b41df81b103ee085c049805f1af934eeada81b1077e39321f8cf311a66354469d86a10d461a943548d6b1ae635241f8929128e60aa41878d371a8a04d417188b29a7700f4341822d04521b24a0188b11a7649d495684e12702547c2de8d6f1a8a0efc02981b49e631a0c116822924521b24a0188b1116e49d495687e31e6234cc69d803d2a3e13849c08d450b7a35bc02992b3878e06d2914d22924e722c432c52298d521a9c116822f24ea4ab44388659116e1f8c7988d331ab2352469d951f04c235140298f6989a200b2798c03704165424b0e4ef984be098415e4ed38d2a306a709c6830d0a3b9402b8e909bc31a943644d4d84fe0c0a60dc57509ed2f9e0318a578416024a47dc22d045e4eda37ec66d0de919a647d826c819f033c72e40dd8286157452b40cf819e39e2046c05f03f20232067c6690892116c184862b0c42189c37e80cf01ba0b9c5f3804b008e16342ec8ef9014e306c6a68f291bc23c94769814314ad37862a18f2d1c263c8260dc2e70ac2306c52b8f69026a050c6da8de11c153be631386210096011c2ec862b0b1a03741738f310ac2306c7b48e0f1df248fc7034f698b8239c2798c04b1cc9384e34586a70a4a384a78cc0bb026a037a77cc62b0c42135c28c858d1825384e959826c97cf033c6a049a39cd2146c73a47e1814a295c0a18e6c81bb00bc699804b0092011c6c889a31b0635e46d087cf103e21e49148d9c819f35fc37e8669005e112422d8309027e033c5f3806301ba095c6ee894b061e0ce476786b505223e54412851d255a3cb413680571d49095e031867f0a521a9ca6740dd80c6133409f82e7005e02ec77c87e11e5a015c02a8ea51c26095c13688171036207c3e587e90fc603740bd808c8fc304fc28e87e09df319fc29486a7268e4fb25f3c02f17ce04fc1738f4d1df21f7c412883d06aa0c3c78c80551c0e252c6e893d52a363b0c0fc82050d764a4471d83ef1e193c6631586210b1a3c842b0853514ae16a46094ef98cfe18ac11686210c4e08bc93a92ad04da502495d8f211b4b158429a92ea97cf04fc31586210d724a8c28a853f0b1a2f9cb0d82e71b9a15842d48a5697cf04fc3f08f2d10ef524c9f640cf827e0b9c0428669005e112422d83090c5618842c588770abe3b4c7b2805721ee095ca7388171036207c41f87e306aa0c3c4a581631baa0174067951a90ef18ac310858b027e0b9c042844908b60c2443b48fb903e1f8ca84487782d2295a067c02f0452295c51588fb0abe3b4c06780550f9605ec705475fa5d61d7c0484841845e08ac19c812e8fc3158443b46fd88b6114437e8343061e19a42248309045e08ac3f08841005e2f9c6d28d33009601246c889a31b061a241aa92e11c2f4ab441e4da585ce0d5441e88bd255a4f4c1368d4d9a9a015c0258d449a9b35540248e9897cf18ac3108da91ad60b9c025858d1e6a15840528a568fc3116c22886fd067e0d0c1878669005e1f844d18be70d164b8440d883f06aa116c228962106851f8622d84510dfa0cfc1a18669045e08ac3f088418262049a3f0c053045e08b495d830f005e08ac6a68da50fc2385c1738355107a210445e87e327a6023470181f703f2081471b8f091d530fbc9b64e179b22147470b47e1845e08b495d87e1012136961878da91e6a0b9c7c3853511653536117822d257635346d280950fc31f7c3f09275107e0d541738d911af21a24a7b8d9c9b4b08bc11692bb1b4a0aa475482050416383a754c6cf1b1a3c24173856124e5369670d820505523c626a6c0630a2a385c6d28d4d1ea9385e28a8d4d1b2936961738355107a22f49e98f211a9b1b041e94be7805e18ac31086271346360c756813f17ce0d5441e8841117a1f8c9e98e9900aa37cc6b39509011a14540318d4c9acf08b411581f7040a07e474a8e2910770fbc0f546fd8dfa20ec72a4d4d87a650225f3c6a10d823a7475280630cfe14a4a67483b90761bf473e89a304da206c41f88c1045e08ac0978dbc907720ec33486fd1cfa268c6998d830d1600bc97092ad1162368435186c70a7a367241dcd7f0c4218ac334804b0b1a112422d83090dfa39f436789a3045e08ac41d868b04da206c425883f27a61b9c76988c11ace3732460c31d026a0d5241dc04b045e08ac74c856117ce0c7405281251b811bf673e86210c5608bc11692bb0b1a19a4224845b0612014c024822f045a4aec01782790dfa0b9c4608d551c0604fc6a68ebf06361abc030835510760a426a6c22f045a4aec1548f091e5a08143518d4d271a4f6ca844d4d8a7a3ca2460c2e70452158434493d316622fd4460887925d6138c0c48d3b0a6a384a37ec6cf009208bc11692bb1b2234cc34486fd1b0e3684351961e8dfb0c6c35780610dfa0a424f7d3db278d268e4d196231b49268e17182e71d51262e4c5831d06323b5a4c5c62b0c42189c6e2831b2561252e117822b025d19a6224845b061218ac1168621045e19a477c8d8b12963a44175898b1c2e16324c5ce9105d608b41178f310abe15847768ee5099e00b4130866b09ee151415f494b9b163be4224845b061218ac11682290c4208bc12f92bb005a163477284d10ac21a2401e8ee91316252c06a890d1346276c97580b310f635343f2962a9347)))) (q (q (ReplayFast.packedGroup 6 0x49d491288b727664de47728f05117650c478052b58aea22a2714cec706323752441c695099e3a8429e82610c5608b43108627045e015478c802d281201f43538e290402179c9aa8883254e4ad4ac284fb0aea15329cdc1db04414c262bd931ea5c721ec3f28094a5b717549594a71840e4d3a0e0c03127da02ec0e087dc94a3294406d8a70a527489c970522980a215dc98f444988b61124114822f020a04240278304a10314742804f19845a08bc130808100593c4634880431cdb4c249704e41866204aa70bc1ff0129383e03080908f971abc32fc52d28d9070612c87eb244a0a4414681130cbe07043e54d998a761aa4a6e494b80f6252a49ecd55127a3c926c8c4770f3d306e0b4812a965b16a40954a559dea14a47744a2b8a761a14a6849eb931629924d3c609037a39024d1d4e71c2e0d52356c5230d59263e18d93d1270524363b685f48b0f08042f3952088af006472e8d7f026a04fc6de806f1a81033e02186911b22547a00cc0cf00321c6474440dd8d2a012c2a28c1a80b3268c732401981ba3d9402c801904c227ac06e8f250d06366431586210b0e397422d822d089208bc15882ab0606263c87b94a7255a22c422b802d09a23d143f0c51b0d4e4f1a22bd0f71e2211241148457008e029470583c90fc20e7459680d714a10376315862100b2006413089eb0b0e397422d822d089208a422b822f1afe050c15882ab0606269c268802d008e029405680a90792295406e852d121a380c5158a190302294206ecf2d1d4a0b8c06e49a7934e3cb47528f4d0aba00f4171869125c2145c6c8d26f25d5269e31586210c4e269c6c893b328da21ec35387d729ce50226c8cf211d321a9c4edd48129cd269e290852d1e41263e6cc82e321ed24367078d90814f10840ed877507f9006605389a7014e006493248798a82540a00cc0a71cba0164486844908b60c0c00c887911fa02cca8148fd8c5618843138d9505c6502243cc0a5131d029e00c844908b624341818e6d00b2397406780a713b637fc01d82e31ef6539c40d881f0fd221e478c93b311f93c660a18695009627ac47c80b309ee156478c8dd1009623eca084f7b9bba0c647674dff9d1a0c646e049db9cba029c228845b067a0064224890d0606016411489db0ce625ec49f82e301b63a744d0941125c5357674693d51d49276e7368e5d014e050c228845b067a006402c822d045e37fc4ed49eb845a08bc267804b0059029e228845b067a006473680591cba36546c38d77027a0c64268822d045e029c47d802d254602cc47f40a7814a299200cce6d00b2397422d822d08a208bc00c8d5d067a029c6c38d77027a0c644d289db94ca029401640a788a2116c6ae833d0c560064224890d060639b402c8e5d0c42276c91485871ef615744f5908105c6304c05380dca103050c74690811b821ad405d8319278927ae116822f13d600b2914c9db028608b4117804b005a2774059890e9ef73a646e68ebf05c60c645f44d5d8032112422d890d060639b402c8e5d0c5618846bf8f7b0b0e357429085171e5935760a182291aba02b40528a55951a28cc06d8a549abb08b41178d5d00593dee116822f009600b44ed8d5d9aba02cc9324d5d930a0b8c72a49db8a42147c7ba49a788b611446ae40199cda133c00c8d911b0e145c35a94451b4100664d3844908b62434181862b0c42133c2c380191cda016472e822f0456049c4c789db1c1f0b8c74c49db8aba145c4ed49a788b6133c7368e5d08a20cf470789a71ef63b3c75f86a70a4251b27bdc6b50632373428b946d1bb9383e6c38d770632269a486ce6d045e08b495d862b0c42161c12f8059009200b46ff8e5d1afe08bc116825f009200b495d8e650286157428b890d13b702cc4ed4dff89a239a26c1c7e701bd35ae707820b1bfd3586048930b2705016602c8e749abb0cfc4a54d59a5b6037a6a2c0350062360a69bc0532c0123062f183f080b3033c460870f00b134ce29e85351e51016606788c10dae016428a8e5d08b608b4224822f1aaa1a5495d83031ac234cc6a28d5d05c600eca738521103635643f495031a6e3c642ac86f49ac33da402c48c180b208b41178d6111824aec6aacd550a6a14ec7924d559aba14b46aa48c19ac2016472e822f04563da46998d6b1a8a357417194e70286206c41f88c106aa34dc187816902493da629e853b1ec1358602c85151cba35847b4853d0a5236747388f418c56188431394091e823d527b4cd611cba34cc6b58d451e831a8c342962729cd358602c822d045e4aec7a08d550a6235827a0c22f045a4aec06785350e323d02798cf7b27c23ca274ac05d1bb139c694982be9cc30fbc1624e4d9e4235cc74c4d798d4e4bfa6b9c06329bd35be04880631cd1016602c8e709a7701b494a483b817604d43f640599cba08b41178059107634cc6aa92bb1a76351241dce651cba08b4114822f257620ec6c18685006a196445888b7255a1f8c137961d072207dc10082071afa35e46a8c05526c520ee69d813f045e08b495d9493006208b41159509012207dc105820100c23a54714883b1d1935269578de09a77539c956927280b3016472e43f180c6140a02cd49307e23cc4a3280370d06135c43884e1270216f47308d49027e542404881f700b201841148edb277237da02ccd49027e024403195090402) (ReplayFast.packedGroup 6 0x13ec2ea8ea111063ac46ae930111a51f5e73c8229045e35846b78d790262041498481031b1a0b74180887b0fae43da6bccd6f1ac235e46c34d8d8ab220ec0b14d879cf208a41178f450af64c240a9810b1ba20b74180805d1d3a024440c87ce9adf35840a28d870fbe35ba6c3c1451cf218ac11486210c4e08bc93a92ad1b0e399496e855902160b7418087cf1af250226c3c591010a39e46bec54d0afd358673c801100a201340278d871ac215640798d7d24ea20ec79081631d32362e0a28d729b0f013c026801105ba03c46be92ad0f9e39526becd7d045a08ac3ef887f0122024c09c81f71cd21a9c28185e324ca07b46da81f91b7135f6117822b00c6018402e8ec31ba20ce40924d61809e01340288229045604240988d610fbe024404a806300c2017c0fb8f211c0e3a747618e3b0d0652947548f0c9ac3393493a8d791c0e21c47a4429f9cf208a41178ee900c60a7c44d80910fbe1f8c93a92ad116e22b452a810b1c264d6a52ac5590af6160477692dd1dc922b673c82dd06021f3c748489b845208bc456429f80c639e4114822f02620a7c0178037020a1604772429f826239e4114822f053e041498481030ab2160477682dd06023b9496e8e9110f61f5e3eb87ce853f04c43538229009e3a4452a80511dca384c353855911364baa001c0831cf2000c098829f1dd23bf40318d611aef08a411781050de6040a6b0ce132989295608482dd1ac10a7e0988e790c5618843138139028a0a7c52a92b11eda4c2400892649ac31f3c973850094ab1a9c73c822914aa058c98f8109005e014402782dd1d321a14b164a558d4e018c9a093e0853f39e41148f551e8a15ec9849229021200bc0278f2105ba3a749f092af0f9d000e041822d045208ac14f826114aa000c6bc8f550d4635849f08683116222dc93a87e309c2024404a85bd00b6017c0fb8e3b03d60fbc7868205272e381a6b0ce79045a08bc79084cf00a200b447e805b29b935160b18229045e306c082810b02a61fb618090f682c715ec2c08f248007098473c822d045e00040178003006e00d40198d4511fa1fb460d8079005a133c7268e03060258040b18f3891fb18ac11486210c4e08bca0488fd1e413516114822f1e6a23f47564c1b845208bc6e688fd1b8129560418e79045208bc76988ad805e295243bc15324c90a7e0418e79045208bc14f80610d5221dc7748efd2496372445692ff14ab00dc01a8ee51d2223f62c08301021522b60308011005e3e5243bc29f1cfa1aa40309302853f020c0428e791d863b5c0318d731d1a1a5c180804f05860a141de8edb02c71a04a6240839cf2006422b805b02c6020c03c8077053e21dc45688fd1b0e3b0c71680310d4e02443ee92e526aa3b2a47ec019010601e414f8e7902c621dc456807700b6115c35488fd0062362c6ca8d7d183636a469d930d0d0236343c18dac91fb1aa400c805b08ae02443ee9225279623f418d92ff1dd123f6354845725fe3d52456c01900b6115c77a8da11d9e3e1c0188d6090ef295478088fd1e990a7e73c86d70032020c03b807902c6016c22b870f115a351414f8877061e3c0422b801900b6058c041807900ee0a7c6bb8da11b0e306c35393cb0e6648946d688af286135de00c805b08ae00c404887dd244a0064041807900b639d49e58e589a8b00640418079003e00840428e790cf61a5c15f48ad9cf21c3c35b88ad1e9a36547618e3b1e8a3d6c018853b1f064de2456cc1b006235147808ecf1c8a22b47c74d458a52538260dcda11afa361c6d88529115921de0418e790e1e02141158c1a853f3d346ca8f45006214eca70408382c639e414f80831e9a37446ca887711fb14ec7a285150a6a4ad479040838032016c22b80830a521a9ca6d86a70a5235dc9c58f0490771a0c97540838032016c22b8ef51b4237740188f0101221f7491280831c8a01f476781158d6a231a041ce791dea37746d080191e0220ec7c386d708ae016c01880910fba4b9414f869702c6008404281b9114a020c7c786bb261e045418787650e150456780805b006202443ee87eb02290a7e0b1801900b6115c73c8d4514aa02443ef92ad053e3d3477488fd0f9e3a7214fc4571a8a39e40b18a551af2006404282bf053e01f422b805b1a8a39e40b18a5501221f7497287df255a007c77a8ea51b423774722951f2a2620ec4528f2d0d1e3e1c7c7943b1f15295652a8f011e9a365429d8f450e1e3d02780c5290a4e3dd2769ca551dd23bd477e86a325fd058e00c80850102058c15f4de58a7e3b4a4f5cef50a6a3b920b1c01900f6020402d8e7902c61c3c69989eb1dfa3b9475c8dc91dea362c29a94b093d727ac7808de51bba3714a168dcc9e033c143ee87e3244a22dc6f488d129823e1a6f4cecf1dae4f8475f4d338a7e4ad24f5ce790a2a4ad469981c19e5a14cc7ba4163810a0064040845100f6116c19e845702c63c040e08f691eca14e47ba41c180f601fc040805b13d636847228ddd1d9e3dec0e049eb810201ec4f5801f1cf21b5c34b80210d7219ec03d807f0102016c9db8dc51b7235dc354803101221f743f19225116e4de43638deb0d021ccc6f453b781023c143ee922527aa3962782d3ed1afd3c0600c807b010201fc00f8e791d72372477a8d8b1c623bb435480310a7652cc9f68efd0fbe1f743f186d70d72)) (q (ReplayFast.packedGroup 6 0x8da50dc4ad0e0e1eba4f5c76b2759269e257810d0f621c0c9d6498b80e602da4a5c4af049524f621f848909660f5c193457d809e0c04142456f8ade15f431648fd806e1a0c9a786a70d064d6c01b88b1115e49d497284e10c060fc247dc6c1054a093a468c0350d0a4d3a463c0612795220e3419269274521ee93a92ad281521de02a9460853f01c40b6821503e108be116822f053d21061d2826e8fdb01b4a6247d7a7fe0a42315c3d90525189e03b81f488a31a0c29892948007000c6a084511cf2189c04d85150fda006447d862b0afe4a8c3eb8f491e8a14ac79047d78fae3ca428f8f248faf146428b8f608c4f11443f6809b01662102228ce790fda11446bb801888a3028473c845b08a2189c43b801908ae01d4039806f00e20cf42fb887b11063bd47748e311de21f5c2f38a92910721dc00c845708a201cc22d806f067a21ec03a862700e217dc73c822b1ef61f5c441809d148d220e71683191b711f5e02c80dd0fae148429b8f4890f701d431380710bee08ac5308a69147e02744d38a1a83831a440e048778fda35dc73c4841845a08bc4ee89e100591fb600880450031070602181c08fcb01b492547d79c523bb2315c15b26111886021869125c10c8e37981048043008498b41c1a5d649bc9704163840e4aaa041c083143a060c51640838312061c50a4003810a39e404180030a2a15fc4f581c10a5214ec29a8d5502c63c841918011009e39c2191c4d11cf208a41178f192612042c75f815305ba0c043548dcd1d32231c01a92270f9d070600180831cf214542bf81c0853f097c027802c800739d404180851cf208a4117800309a21f5c191802f006e00d40198f1902c60a7c08588770fd90c8e3eb8003010639e431083230c56220c73c84d11e3201443878f248c57020c00187d70c420c8c268862b1e320144026804f1dca21ec098813924ca3732315c08300061f5c31083231cf208b4117862b257621dc87b8f6d1dda3b1c34288408c573afc3f280611dca373409c862b012121de34a94c88c573b944c58876864739e40b180c9045208bc008805b010201ec085931f11a20c040988de51d32024475f83231b9918863eb8003010639e4114822f09ae18ac310801100b601ec468857b0e1e4c24085813105ba0c040488f111d2237fc43b48d19dda234476346218c561f5c73c862111071c3c763806111fa1aa44418f9511a3375409c8f8311a123f673c870f1dd91886315868309ae1f5c00184d1010602143108eb91dda018447e804f057d23f673c857b045a08a41179309005a042c098825f05ba3c4474846218fca262c310805d10ee22b609c809090ef1f743f19225116e4f2c6f446219b8a1884420c06125291f96042810f24ca188409881530d463b1c030893c8c571f5c00184d10106020478c804d0fca04c472e81390c5649946da462b908204c42688f19009e020434181390c4218ac35188b1116e4f7495687e30b82252c04992651d2921062688f19009e0134040884110ee22b477681391ba922b60988e79045215ec08482dd115a017409c95011de122b66e094891bb121de6fd81391b691f96041800309a23c64027804d0d061f5c73c8a550fca382c9f0870f1c351f9600184d11e32020c026804f0d06295404087d7010a39e411487e50fbe49d49568d8d10e221dc420888321ee1f3c16e94f291071c3c73c487789ae3cc23f2c4d11e320134027868314aa0204048809500ba081c74a88410c574f84310c62b0c42189c95888771ed91f5e00180830fae220c0088051009a013c45688fd0fca210443d86830cb22956008822b116222dc93a92ad0fc61384048809500be07dc4a58def1d5235aa4a5cc1b1acd21ee1158e991c061a1479a86a30d8e22c445b92ad0fc64b6404a808d1e1207dc7548e368fcb004402888fd009e01342688e790fca3a647018dcd0d0a017404887df0fc64ab445b826f0d8e0e9435286a31e723cf44a58f348fcb004447e804f009a164426880851cf208a43f292dd0ab2059c08482dd10f61f7c3f192ad116e1f3c9f093c71be61a943468a5490f7024402e8dbc8fcb08ac43d92750fca22c40488095278e017402f81f70d4a36e46f583f726d9306e0c3826e94ab3ab475a8eb112971b5c3998693261d23f61158131028a04ec98e8dc8915b220c00888ad0262051409d929e915b020c441804d0fae22b4048809500c237dc1038eca915b020c441804f009a014400b87d700061f8c45b88ad11fa01846cc48fd8fc622dc3ef927509a239e475f8de91bee1b5c35c868d278e3b6c35286931dbe1ccc33d48ad9d323a3444dc68329f9220e3eb800309a2020c73c822d045e3c6444185590b02226c45688fd01221f7c3ee9275244a295496e8e991d7e097c468802d00f6306a47ec22d045e016c030802d04be3a32456c00309a23c640428267057d226e73c8229045e04c40a28103115a49bc52a48838006134478c8083010a39e4114822f02160c0415f47d78006134404180851cf208a4117802f006e00d4019889b1e32051414f858102160b741808e8d288222cc60d830f12950a7e74c8e030d2e0c0414283bb0585000e04180851cf2000c14f87d7005e00dc01a803311fa220c2c88d450b0239926a2c229045e042c1808d7d1d31220e0428e79045208bc0b18d4502160c0474c8df30d2a) (q (ReplayFast.packedGroup 6 0x307c0bc873f0dbe52ec1e7827b27394b2e3db92caa27f35dc7c193652a8a44faaaac3c90c72099cadd8244aa8b4ac486e846b09725514235886711be1ed4226954da72e3932aa2c76d1aee55065eb953d8c8a349289fd365227e3134602921516ad44fe9b28d77227e1edc3d6513f98d24ac486e913f0eda54f4401950aaa7b11ac41b893d10b60b245c88645186144fe95890dd08d62194433880f106e2014a9182490c8a44fc1ec83270eda0b24618513f909a1d5c835913f14aa53c488483df87be216aa91cb912bde2ca2a8ac1cb2ae5542e61395ef16f14d9609883910f464aac9b283490f6e1c8c39486f30b594d960988d771f064d923cdc3c9079e351439f86df0f3554261b582732a02554c999550186d609cc15e536582560dac83452c78b5e4d92461c0c9258d0b3636882cd11861b9aa79c86710ca37041bd885aa9e310fc19083e8a9bf237c3cf54dda442013c99b54dba8f6336aa68c22d070a48f2a66c477298b501c11a53c582464f12a60c1a52be5501e92f941ea5574aac64d8d29280e3d9476b87b70f261e4405a920f044a34dc99882c0a97f525cadc54b396ae287465c54b1968a287463154ad8b3a20baa53c27f2641519e0868027895e519c0134f65a80e34a47b294a59f0604ac3db907e9ecb34a4955940728823d929ced39d0cf60b244d65497a44202fc7bd548f86161c6c18140278e061bfc23f84af045648847bd8027017e522a7b2c7b71ec9522e23f86f105020c2aa44c48b257a0b24ae48864a90318ec316546d88c2519e910946181863deaa22c193034a00b2a20c7b728771dbc3c8542da49e12e279ec3611e79503e2728588a80f34a49fdc7b72ba13e563838d79059e3e54aba931d24994f9e245848d173d236e46d807924414f4e6ae876f1ec94f466e08b7888b71154223845b25cd4f2e22a844707954f16090802ca773063c01653b795ee332c0de8bb6a75b06fc86553a3870e1cf29cec995132e19ea400c80110d9139e13d84e6a72f1cfc3ce538f8eda04b29b8c35706094d861c2802c9a8311fc6a053578ab645c29a4c47f247a49541c3867a9e0b18d42728f050bad4c7e19383df04914c5e31c8244a607120431c9255248a19ec1c3873908c24c0c316530d8e7e0f42984c29702460d02982c19300591f663ec886ca60715442a982daa60301442a7529f89764a7c12152e7a4aa519c23052d5891a12245db52b1869e0d445f750dd89164372955c42919354a7e0268106a50b493c21a526f91be201494c8a1d167149961a88f10a49709cc15f5227a5aa406c892813720d143762448c4ca103050480d4f95895a4a12013c795095e48847bd9255004e030c33d8f8f870e11827c5c63704893e1e230925505a619ea7c1cc6902222f5a7bdc24f24423dd603b81289edb1edc8994f6980a213ea7b2c4af1aba093c910876d00ee501a7b0c02303e13d6e45892ad04d5252e037894a9eab153ca0785469e9b13942c24f49875e11827a2c4af0f693d061a792bc9b9318dc6e44f3d852a02d41614edf8dca3b7a79cc2d329753cd624492509e6321bc25b4f2d890604041844f2982223c960dd82489e431c1c78cc35b0e453c46235929911c223a421e886f09713c3625384609e130b4c36e4de9890237a2782c6230b093c060d185dc9dfb0d8488f4ef58192090a549c36b15253bc61b08ecb0e45139e273869e9ddb19ec77482a307f51d063a088aa9dd31da43b9867a9dcb0d6c718844d1b513b7e06c82f09daf0dac76b4edb890212ea76bc0b51da709cc1624ecf88fe0d6c14082cf06093b2e38087050cf53b1e34c94f09d87015c98248fd8a3623f2441c53d11051fb629087ec82c714cc0b14ebf8d524e3275cc2292c0d3ad6235961094af018452b4be78a4e2f9a334c03b0cd13ac629895009d5b01f4a854ea98086522a752c52129893a8634894969d3b1a9ca564e998a5a4f9a43ac53110e93a5629893929d23146c9fd4e8d80264d826cac35b1b290db6250836c91f7020447d4e758d023782420c68f108139c603190809cd312a4ade4e598b5e5752046c0330119393624095669c8b11bcaa24e3b8062542271bc3712a9938c623f95648b1f14f42c74e2d80c25332020c041291d38a6028938e9c3701949ce438184ba0e02166c25b059937461ab8dd09c2711ccb0b4e0b88ee08da196c0790659381e0ac8e409c07010ca5f4dff80da54526fdc53327451a36020868c9bef085cada4df380e24d226f7c4752b3d37ae24195229bd318dca9e48a580d622926f2c4a124412276114889c911708ac445457d8d2e15f243bc69910ed377604093709bb3015c9ab4dd5894257da6e8c4ad0e120a649304dcd896e493cb0b4dc98976090c05f92889b8b069c1224dc188ee201446f82352b6e507a6dcc477046936d614a934c8c9f18c42d0864e9b63119c1a884b29b5b120cabc4da99b2a19ec3cb83872479366607a95b89b2b0a6438292608e6f066c21383cf07921cdc1c2867b0e0a306a6c6c7bf22b9361e07b95da9afb1dbc1fe4d798e0e35de3db810c9adf367c6ce862c9ad7113c221836906090db61b684c49acf1f2432a4d61894a43726aec4af0f6135560e984a707f1351622a84451a8309cc1824c1b867e0d0c05f9554952711fc21482732a825592534c76d0f19295603c9332948f18e41214a1d81ae) (ReplayFast.packedGroup 6 0x64cac7931b06090ebe130836b075e1e6c94881a5032619c4016931b29b91de6013839102623d921d7c41307060eba1d8c55f0f3d02f605e83490762222c3bc486187064e7443087971dd9222e1398413052a0af23bcc383069e11fc5a28273082611ac1e593d107910ec601380bd06920ec43bc888b059e0d246a0488b88d61b7c379879f11ce23a4909886f296620b6244840b096d1de623582cf08fe2adc139924d060a032436f8f94876302f41a78349004e43745708c4d081611ac1398b4508fe12dc433880511be52c41d886f31a8919762149144876308d4a0f8179261904b60f2824c817b10a405e812d0706123c23584b910ce237c1d7d3971c6104b601380bd091e555443388df100a11ac1b5879b223e05e411a954c817b34a4a3380bd025a12b43ca82dd07223974899923d0f0a1e1c1d883af2252449c898912f214643bc34085c30e5a00fc13893110e9104b61ab9466817b34a4a3384ad0cba0e0c05e876f025a0cbc1fd465da8ce1e5425694d1004e197496a955510ce1de4aa68357223d1de623587788cbb12b4187888b049e48840f881210bc64e3c3b68ead066244c4883911f07b6197435988d5105a0a3a46dc4af11b555861c2816d0791555621a84b908d2553655b840b16ad519e0988d290f6e3e0c3db9466a46304346ae824f24421bdc3ab81b9021e48c2aa2c46b0f39542e3be87b49f0704c40958f8320fd54263238b90a9e353c43d354f387921134a4b4eed8706218425287991dd910e621c84b2a9bb03a492654c583aa08820d1c75303460f3aa5fc6b70efd3b96ac7874d1dc95296064948984e60dac18354198ea209ec1e7531f8de60c1a4d3c10d0dfe269a98bd42d143948de13c83c8a27f099c1e54f6d816a16b24cbc4691439009e2158026932b0d6c89944c9895e52fa1efc06f00ee087a013c131004e0f7c4ca89972832066c26480a9044d39363a68e4c89931204255947b2b7248dc99b84c898bb076428385fa932f009c1ef89951a52066c24083610e0e31746138f111a1e18e412287b70e5215ec391499587be26544cb8c5d86a2309a59cd4d3141f186c311858c932f123c89f4995804e26541c182951b6a35540eb89970e0e34a24cbc295094a0d8409895e9067e0b54093499587be11ac4ca8ccf18ba30d42448977900a0d444bb4995804e0d841ef846b0e0e283c1a88b39132a2034474879f0dbe1edc391499586a226544cb8707095a0d842358a1d183e1edc3ff8a1b0e461dac3744a0f804e0d847b6497790ce12e24adc26526c11cde383810c87bf0f7c013895b03360d6c167847f04e64934af28305079203ec34986eb04ca113439b86470c8625dcafb8a0e92b70d6c167847f08d609cc926830501921b7c37586f100061e7c47392131c16256c4ac86471b5212ac59440bd9cbe02f23bcc3570ef13e563cf8dc1a4be382a3bcc8df100a382c3cf80c90dbe526a1efcd29004e0d6c0988f94817b39744304027804e0f7c05e92b1070611ac98f848f0972219c4029317256211ac24784b910ce237c1c1954d091e4ac423584b90c8e219c4029523256211ac24784b910ca23ac1c184a71aaa074c143826107fa1d5c35f87a70c861bdc125810f291230c43bc8dc0a63f4ac42358c77186a4af478882c910ce3474402883318ba12040cd9554817b0f7c1c1847f017a0b360cd958a817b0f7c1c1802708d64c7c63b8b45091e02f425c8349059a38c49e8c1790e7e531298fd31f07bd0b4e3cc82d308c14e7623f82810ea20f2a98fc48b069e11fc1c1846b09724f444334b81901e20dc98f885a87bf2e0495890dd08d612e4433880507be4c5e5f78f112bde318ca3d8b4487bf43745c092b108d612e443388df004e04c498b939d1f06437495883df2833191c5eb43df88d612e4432880f199e30d41ef8be2a73b51ecadc879d0e7e3934af2844d29b94c5e5c090dd256244fa62ecc352bde2e123ecc7d902952e060138b8118ba49be63b8647173d3176235834f257a219c46f8c5d03361e6a62ecb81004e0d3c95e8867100a11ac9378179046a2e143238b28970331740878b81135626b498b95b901d203ec126936583a2506298bd0dd08d62d1405e84b9026a54249b28e0a97033174087847f08d60d3c95e886711be2e040cd92210f3a1134ab04b81869e4af4433880518ba043c013846b24de05e411a8b850c8657e45c04c5d88fe43742359317033651ec94595b901924e746318c6f294a0d241398ed70f360f2462e88e51a8a165426c885d0dbe15a2a52c46b097221ac3f88147010a089a9cec19b24dd4c5e86e846b262e2d1405e84b9069254241668179046a4d963c7880d11d24e5a166c27308fe1e6c1e488e71a8a484c37994b0817b11fc16e886729e6201446f8e0b143a507c3cf80bd0d0e0b3298bc46b069e4af443388df272e1e7c36f8a92a4df0d3c95e886711be11ac3cdc47f06d609cc3cd43df84920b241ef9488a27f11ac9b284b89cd3040498b4027804e44fc1c18e692a8144fe254838303a635f2013d26f21ba009c958913f0dee04c425794bf198231a4235950b184e200c40282c9106e216c433832907ae12ca9b2c867100a542a013c02724df04c4a524027a27e04c4013513fa59644fa6e0d2b108d6122ca4492bd167221944338837100a237c6e0926f064e08d43ce879f088e))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc39b55578e9616c205ec4ef0179503e2ce940eaaab48dc31192d0aa4f201446f82350742507aa91c4ef0d3d5426446960b096553761d2941ea9b71d3c3c954c188de062411a54b18312566aa24c8672667122425b525d88ee201446f8e0b24ba1e7a982c1cb071d201e4038849074d4c0e93683aaa5df4bbca0f51e38e9e19ea77ec4772666382a6f9c025002e04122efc13b1f7d0bc623382f089830f3402983ca8847011c15d441186860cfc03c931c8663510c25583310989009e2148026817b18d42c686230bbd009e01383612aca108c2608351004e02f41c1841123c60f541878131052a441c89482bd05861aa41478279016e4894a2444c18982338a198c331021902f621180bd184e009c1b084c11be6130488f835119c537ce6608ce308162c52211c4c1296110462118417004e108cacb8411004e108c2528383017a0a546da836107f656dc5c88be317860d4477e91330eea12043c082c31be60f3277ec64717222f0ca9184751df91046211802706ba1042211c42908453bf6927958a8847108c9fd80268ad315a4a9392988847009c05e842309824c0c5db8b9117862b1c1a8840b1df94c0e66080bd0846130401383612606191c982546d8e7e1e3a982ccf116420d44a6e53038c8e30d2260c02708f2127c2604423a9624c0c013836308454c0e013849f29614ae616a80eb28194ac639f9556a55706fc0dd8bdea4df16bc91bc4e52501478e0f19590a34b098c130833ea27f0a641a050418b5e18d427285d69f53078c0ee802c9f4718d490f4f8f8f2e3e3a7c1c04d009e0f3a788c04d246d3c3631a92b89deb589c1374edb895e525a697c0110251009e21480268db7030c36d4bef9f463ea4099813b2081252e31c8481298123862db862c912b119c25c41499bd21204114863928f622747468894804f05243db8026912b4c1476d4149829234a2338c4a70ce105266349565112a561424c834d0592238423a848119c6343c95e863910ce090c46f80c90f3a1cfc0a441a98ea618dc0d448958f8a009a043c4a92b5d009ead28895004e021c3ca87a3017a051cac2848104520e440988f83095e04346ae86ff0e06559469788db25562fbc31c930304f60b044a594c1016d2fbe09892ab17dd34be11484810f2a12bc1c1946c97df04c42d68cc11a5e2c54687840b0e222fbc8d24d2f826216b46608b151a1e102c37291e317df165467f49ad8e7e1e4a445c4a707f5021e6948087112a009c8a2888b16292256ad28ce29117102c660878b0eea218e3218d24810f34a404380bd2b4a051c431873f08ea575467148638e7e303c2e5c46b2b0e4af2043c087017a56940a39585090208a462a89ab135a2fbc0138ae11e22318c31c8de9228a3a3444e84bb0816064c626802d0706129c445432787063c32043c0bd2b4a051cac2926f2aaa542416480872b6e12045e18be308ea562c788886717a2052431c8ef4829320cc89f87d2828f4ac4acf8c54810f569439f80bd2be6567ca848087178657945f14087817a569439f958529b657ccacf95552a120b240889601010e56ec40a87f110720cac37b81470c72218a0a3c0bd0e7e57cc088959f2a120b242408243019205242c887210dbe5722043c0bd2b4a1cfca6d95852be65804acf95090592021c31c86471bde3472043c3d52aaa02f4ad2959f2b0a37a439f8481026212ec12181791a6e0324095811120d641d48328685010e205444a8647049234bc10185ca810f1fc441c8147064e021c0458292aa13542461a56018c8e2c82af9cc5517de31dc95895e588ce5756ac3958aa9b7561405e802718aa303cacf82c91bde536a0d4c1a9243d572623a82f1106a23943d055bd857a0b140399290ab77191c7948cceab6f191c69455b5859237ba431c2c91bde343a2b3c8630acd567e1a7834d181d56165bc958518d24854ab2558b891e12e2ac2d5bf19c5560e03b81eaa9e31244475884d29e2216aabcc7bb0f3544fe1bd913f05d955d691d84b8aad348eca0f535d8ab6380a6f7c4751bde4d7476f556783ce092a90ec4a12439559605e8c26a80f501caf75333901a4ccaaaac49709322f8aaa6c7030f5d5376205911ea967493c25b5371859e4dc225ec4bd029952c60138ce2a8e311a4a33c18304694f4627d94e500a20c0a772c47f04fe3b92261c4a109854e8e23b8a1c817b02f4671842506ce4dea9cbc5b50ece1d349d1494b80e2252a7b2c0c91ec94cce47487a086470c8c1815085849e01dc910500188fe069407d823c9fb7441c834832522593ea67d49001028242127d1cfa91f4604dc7ed531188aa0c22986c045016d4b7e2dd862ca47b382c25e814687670ecc2304f95909a200a7b2d2131c153bb603881f09dcb011418147fd91221ff2767c5150d913ab616282bd139301cc999493380e651c246ac047079d222e0f195828f371dbc6ae43af8de23b3a05ec3af06b60b3c05e822908fe009c1c8813108d609cc445924d060a03ec37886eb0852540496f826105324aac247879b11d221bc25b88d513923b9246ac2cf06b611fc13983050dd61bc4205864712662b1c2558da88f3709cc23f956906091de607d83028ce31dd40f383fc875f02f423f802708d609cc1b58779091e10a4a8082c504c201cc1d788e910de3d0425b8ae1135a102c6268383053a38c41e4874d034a) (ReplayFast.packedGroup 6 0x5b8ab15c22d2c555a76244969c9a07181c308860d1a055bb6247848b0912313ab75d1ed23fa3f967f2852d1ff15ba60e383c8adcf11cc11b53c983b64f22b72d3310f1d537e23594de834710ac0d156e3a96608daa4cc18f29315b8631f86410c7a2f82b6fc63f0c82293ab64d25f25313e965f78139026a04f47d24f9f828a050c7cf56858d8219ea892d685224a3e9c09f8ffead5b014427b4f698b023da2510d6c91441177e2ef96ad1f4e051483842d985b21b72b6ec07f04995b6e311861d0bb55b661a7835117e15b5e226844307955b560118015020d5b4e0b881aead9b097cb6654a788fe0c14a538308a86722a42ee4f839f064c828f8c5b32865373629a91f0864f08ac1934a9188e63732510ca9114415b46a2284baad9f11a411b51eda3da47dc28e9200ad9b098c18251ed8a5214d48f6558b88d6562ab65d4d30b115b26308860b14495b1e0318e90ad8b3e0c99b56c38dbe000aa4cc5b729315b0645484f3218e1a641e756979e96367c6b18f792d2e3ddab5fc60d18e1339eb5f8aff0c0e339ab5fc60d0bfe2c02b5ec48f2ae9297652e8a6d06962a2ab52ca170c1a2932840d6a521015aee3c383d0ad7312044ad83cd0796097ca2256b786ee059ab5ac46b1ea14fe612f93f89647035c59156b389ee005c33d56b1ad6223fc1a588f8ad630d441a7897a81e703cc0165433870a50cab57c66b0cee1bd2a4cc38529311bf633186fcad5b177c09c813d1f8d33462cb8cd09f0f11fc7c356aba24e4594888917320e63a648a556a988861ed29dcc04d277147f68fe92070a523fcaa31c69509e53da634a8f68a24b04e409a8fa0a0474494b5496ab2045086e10d821928c55aae0998fc6ad5304dc09d8fa0a24b41c47ff81411f4d3d268bb902522e6535c89345dfa0d2177c8924b2581b2035459243b7876e3d22a2bc7950706515ab53c0690c555a96b529023027e3f1ab52c143028a3e82840d12521023efa597c0d7165d314e1a68c52ad4712041149361a4aa4d842305117863a0c6488b56a18e7e55d623595752a895a7e07b8a46ad3b102c75a569b91be4a62b4cc0bf008a041ab4bc031027e095a85cc61b02ed3f767ec8fdd040a42e2b4ad0df1fba07e485c4fd9a34e3f6410390b69523183454856938696469a3ecc7d908693d8600d8f60ad2318dc6f5568f803a00440da431f892e0c7a8f1c74b23c55a36709924f112958f6115862704954ede943822687cf11dc40288df1c161e7c064963c85eb0bd4a2f431f901e213442d8249063e0f9a0ebc1d705420ffa955d2ab276d396631b8e589033024c40c92e0ad1718dc1215387883e0a549c38d60ad131a5c142462787ea1182092c1250c4d506621494188ef309d43bc568781f6066411e567d895e1e6c1a281f0aa13590cb3c43f587ea59f21f9c4892a110bd66ae847d098612bc12783f3210a510c08682290f2a59f4230833505ea08f41a28762ad0b406c7df813320d134be0098d2ead070864127568180260044093412580460074092567f84ca00a400f81ed080559f60b99678acf732845758603194959e639d838eacef10cc11256758d261d52b36c639033259b26d8c1cd1b6159ce23584072b1a48ee91d92ec87270764037822485db0e4c17682329cd3120c73455a583765692b38d58d1a41371631b848301f637125bec18116f94c0e1be9302acdf0c948ce56678e7e599ab36c0fd047d36d61c48db4acd730f42038c4cacd311ac3cf56678eae1e22b30c7672cc159963b385b50be9598e3b387712b1d59863b886e8acbf0c441f352f38d7a4bcab2ec5950299579e0c395e6acb70b2423687d2a8bf11f4a2f4f2d8de63cb2b2cc3752659595e23887a0acab198c34b95bc9b6b107c6da565388120eaab05c40d250a3912955d2ab16290fa61be84892666582c1f4565184ee0c0ab27c41d1aa9537687894dd0469593613b8306aa13101ca84564b84ee0af2a91c74f2a4559261a79132ac8f10cc161530388de4c0ca605645804a007c09256438046007409456418eda4df2b1fc40907d5194623d8650ac7b1b7c183552b892254aa936d26d1c8958ee722849106fa202a403c46f0302201c7225639809a06b2b1bc407198158d61c583faac670df41d4473d86ae0a5425292608b7316e439e5631a03a44e40a1911eac1b0df4b0654eb8cfe53aaa09c79128261e4ab17c5d90bb61d3c27b560d880e5832b15c797071a118298bc023002a04120e4c747030e550a0e2c469262d00260e480090389572611a941f02f257225bec18716f95896a60925f2b19588e20694b31c89588613a80a90589587ea938f30ac3b09dc3aa443f8eea1e42194c43f06f60ca2981c1892605586e13a80ff060d585e0228104ac2311ec99243fd87120ff2667c489091e333ab03c41f07f50b86170885aac0306248055585857a561416155f38c8a34c2af2c3752799542e254950aaacf0d341ba901aa8d3129cab342ed873a0e54a3482ec872711b41c9559fab3e3582aeac4a90ede1eec3d855c98e7e487aaddc3752a9d56be36f8722ab4b124c426880f07ce0924143810f0679567e22a8db4a6f70dd420cc41926f556463db879aab0f101c667552788ee549a6d8c3891b691b6e2448db0866b0cd436d43939006202442d88350725561602495e086530fec1438328872710fc1c982ecaacb)) (q (ReplayFast.packedGroup 6 0x310c19f8f8920861abc18d828f0d2e0f6c9798f908d2f1a5c3924c438316413a280c7990f2a01a4a5183d927061a8414690331f1102e681e9225056e0ad4155879908a61e5422c903f0cb222c493a80b907f2140435493d518861e5c3ca86251c6a36ec721806f1e36394471f8e3d0bee01b43bf93830d6e392a71fc7990c52117c30f825f09a21af497985bf0d2e1a6c71c8e491c9e136c71f854307a53c6e72186250eae0f6c9de85f9051e38f418d94511c95310e03494a326f20a449c18f1b1e3e0c3c81c45018556396a05cc2ab0cb222c493a80b90d421aa482c901481730aac15a82b7207a40fc91287970f2a310c05c93f507aa044c28090518d7a1fae2f9877e8a034b94912938327ea0f54148830f0f2e1e54280877f0d6e4c547ab45018f321e542f1850320ad044e15b8e63207a489404b8e868173310c155903d25ca02e42808ec481730aac15b8ebd18860ad481e903f0cb222d495388b124ea1fac024845308b2097c82883fb20b2198c05c8df902263b042a092f50b7a3ee42f18ecd04121852089d4031d9902e635c8ed909a201c414f8215251e58142828247017202dc09881171b8e0c7408950598556134402487990f2e187c312825f0b7e19ec760869b04f63b743468df9042a05b4a2d505189a21e64314845f0c3e097c35e93d925e616fc76685430d2e1a6c7608ec91daa136c76e4c439886062c8285057a0723d5a828c2ab208d310e1558c43208f39ac0368e5a98870aac15b8c43208e396a827c2b709a21e643cb825f0d72566433d50479cc60f6c743504380e2055c2a1812b016e57dc7dc4c4388b2114c15582b707f60ad481e903f244a1e6422e879520860cf4621904727aa0c6c8228de6a08f1e643ca8dc7063a411476c4c43851e310c6e3854301663b2409e8a5ea0870aac81e922520860a3c72d504385560ad415b903d207e1e643ca830f20863b8418d8f9b208b1ae438550438556396c15582b5056e40f481f831b061e116422983fb00e2233c82180b5016613443cc87970f2a097c0948f610bc614143b0867b0e161cb434d8f98a0870aac15b845908a60fec658503fa44a114c22c8ebb1dc61aa49df8e330cb222c493a903f07f63c1c1ed8097273e3bac77990431dce1504658504380020124a0184dd270237f42de8f03078e085499f503fa44a3b8c32c88b124ea4efc71992e50f3218a422f861f04be3bcc98a8eeb09a21af49ec92f30b7e150c34b869b1dce3bbc77d84db1e0540f6457903b8cb239da81cc6b70e1516fe3cc879704be133c34e867a89b71a1c2df855b09b540ce187870aa02b1a9c3548ec4a01b3d4c06e8f46a0073de406e8f629f433b3477993d51bb538967a78f2f0a3a35926cec6830d023cea30bce250c2e16ac2d081091b3a3e826d0c06d0fad36762d585a102121c3c38985a7272a36746d0905f021240cc03790030cfe416481e90510d4e01b43eb86c7061e22c4457812924ea4b9400980b720ba01049aa900d042a4052819d003206540de02482bca06319fc45c500985ca4b82801c04b2a6a13d26d0cd9d0b4e4e542d585a1021236843879009200640cc02584f7206219f482b903b0d4e401a819d0210a36407a818c67f272a40c481b86a9200d40c635385252072401e45c93d4a007400c2929006a01316ac2d081090b4e40c43429033202240a48045033a05240ea818c5a10b4e40c481d9009206640444548683209d40c633f9031206e400c808c065202140c67ff867f00ce4064808c3190fad36762d393950b5616840848da10e1e1c4c6ce82ab202240c480b86a702121a1436388af25ca30541729009206b019c9f950318556415c818902985ca3052808d0290a4a14c48089048a053408428d904b2023012c27b869905621e4a6d0c717203536760399473067204ac91593fc8c2f16ac2d081090e1e1c5c2d393431b3a411481a90470c2e14f482146178c923afc45a92a71b4240fc35c923f0a1601fc2f190112086080430b4da1a89a3afa6ced3430b561684084870f0b4e36740318da11c4a2a3c81490190cfe1f5c1a68c149c4b16842d58109204d368629490269b3b16ac2d081090b4e5c2c81086b9247e142c00d80111c4a36746d18da120b614ccb87904c9b3b14d429e904b1b3e3674b87c4f509ee174cb86c6992de95c2e2d585a10212169c54781392042540c7ff53438b56168408485a726fe40842d085ab0e1e042481385290d4e018c814867f26855c2623e823cae0f1aec15f47d78d521f5a18fc48d08ca0df4259831f10c95c1623d836f09895ade05796b6ae071284127481985ca206242ac855273d5c0607b8588adff01bc05b53df80624f7ab7ec03501215bee02f8092a6271ad49894271808609c2a16d42d24215be6311861d0bad5bde31a85d6adeb18bc90f5297a52e192ab79c40709695bc625687ae912756343a38892ac2710cc3c95441882e5102a80c4292a013cf620e8f3c97cf00d45f34e8d84523a326d8c41d1b61218e31f8862898711f4261551583225452420c03f10810db623d836c8b730e342dc538b80da4e2a411c06d10455236354948ca86f01dca1b4c1ba34a306aa0bc077282d51be03b946ea88b02a4b094cd5890251144ad83d095ff51cc15f497392e6181c4904afb95fe33543068afa95ff18443058afeaddf125462056e388d2) (q (ReplayFast.packedGroup 6 0x117c30f825f081e352c6ad92f31aea0f6c2808d630f1e16fc35080b906d61c6c6ec8d371ad20e4469e8f1b041253bc45a45018d3a097c267861f0f3218a422f92f30f21103e2df80b90586103c2808ec51ea6018417c86fd0e3a16047a38d970a760504a744501881e398c05c82c30d3a133c3cc862908be187c12f92f30f9a3b548c68f7900c214f49af440f9cc602e416180050a0216fc35c869d04be133c30f87990c52117c979807f0cfe1a842b0840f1cb5158633f85bf0d423b847cd8f8100c214f4105938d0fae22dc19287e31bda163c71d80951c4215846d945018cfe398c05c82c30b7e1a840028ec5081e3d7435b8f570a0222bc45b92250fc638b46e980771e9614f4105858f1c7602547048d970ac304c417b80bf1d8514062df86a11e35103e45c931887bb14f452b400581721dcc0028d531d7a3c5471a80610d520f7478f840f0a023c2c9e388b70fc618ac1008f128a0302e46a98f15081e01843cc862908be187c12f84cf0d3a4bcc787946b0172354c78a840f0d52143478e850105f24e3478b450d8d5250c2280c25f099e187c3cc862908be1a749798f0f1a6e380401985871e25103e29a85291e163c3c35e85be87bb02e40028d531d7a018471a8f1526f220ac91287e3115e0f74207853d1e25103e73a8f1d1a6e380401994c687bb1dcc0028f151d7a38d49bc9225115e1aa417c8f1b1e2d0a16018867f1b4905ae2b092ea800b1dcc05c80050a020f747688e4700c21acc98c81ff10561f8c2078f2f006e024c28a8e25245e0e440b5836b2bc20a147c6866329f2232a0b5c01100a63854286816a881f3b440ff836b1bb20e4491743dd8ee60014352850106d60f7432c86c50a7614d4294867f081e1fe4793871f1e851fe66ec8391245e07fc729440f9d923b047628d331da90f7645788b5116e489442c87e3263238bc02f83dd03fe103c31583911bb23b0232dcf4b1e563df435c85be8a0302e46b28d4b1a7e4de491288af1052210c1ed86a901721b1432d87610bd2358a002c773017200142808d651a9634fc6ba86a9277e1af491285bf115e355c96b8d628a0313443cc862908be187c12f85011da238bc770805f03fe1af497985bf0d363b0476e862b1d9a1fe43ef450180c2140435086bd1f2239449df81ff105648943f188af1c7e14f47c0462b8a6a5362280c06109a21e643cb825f0b7e19ec33e869b0a02228c35480610c561b2471c8e4f1c861fe445848a38a02391c7978f8d03fe00dc04987df1eee1fe693a8dfa8a03140479785331eed140629e85351e55001622c845307f202e470d85bf0a023ed43fc80051aca352ca3e8d56800b1fe40028f5e8ff31e5c3ca8e471ca238f471c90150efe178c28193850fc100161ec81ff000a228c9df8f4e800b1e5c3ca882910561fe43f180050126178c01b877f1e7d3d7e7688e2f1d8a3b040ff868329fd386e05c8fb50ee61a8470d8ed11a9638bc76285291f3a3d7c3ee4f9d83fe14a471d80931b1200cc17b8df91a6e3b74a1888af1ebf4b949aa8ecc9c371a8405c8fb50ee6386c35b8f911aea39447ae8529277e07fc41592250fc622bc71fce3b012650c46d980331f3a0bdc69b8e209c371a8405c8fb50ee61b0c71f83d91a7e391c71e852928d6386a729c20b1c8538fe35093f5244a22bc71f8e529e3719fc3624e538d4202e47a78e5328623d7c3c08f589ca7356c29e8f4a9c7f1a849fa9225115e20ac3f1882910b2198c05c8e1b06d638fc7298d650a4a310a729c0b903fe14a42078e250722376271fc0b90cb235940ff840f01260e4401782849c3734fc72385292862394c3c08e4e98873ddc2948d628ee702e416145018a02358c7a5851d1e5514062808d570a4e3c8a280c5190a66356a05cc2ab056a0adc05c85151cee14043b99529188520be4178f2b0a5a3d8a621c45908a60fe428a804908ba1e5c3ca8625202a17dc34b877f0d3a13dc35b833f1b76310c7758ec51c7a3d5c7a583d9063614dc6258f470b4218146264c438a4a148476690032062310a6ddcf130a4a3c3a621c06d114638cc9c18e4a8ee7140473b80b9056e0aac62190150a2a1a5c3b98f4b29a63c3c7628e3d1eba17a40b58e090baa1e3a621c5010172145431285f9283520be29885371e4d1fae73985371cdd14063f580b90a2a14049ec84d11cee0adc15a82ab0f321e5c12f878f0d3619ec35086b9105e14c4733482f9d9a3bcc7898f811efa3cac1ed831b0d0622e414747eb88ba0ad428085bf0d7202e428a80490d3a13dc97a82b727b2112c41780dd11b20c243f5482f905e1fae96282848a030ad415582b7017239dc28086970b7e18943b885f48a03140480a86971cd61dce29285211d9a3c4c7c0900300da40c404b45018d2e14042df46978d2e146c2928f2a8d2f3d2c2988f228a031454024845d0896187c31286630a023d2c29885370ee63c8c7a3829f29a6037446c85db06121d4c14245018a4a39ca089c0dd1f2d02e605c81130a023d3a089c0b9207a48941558ed1056a3bdc972879500da37fc9cf931327060c3c1ea81130bc64e247c44501817240f491282b71e2a0aac76882b51dee140472387970f2a1a5c6ef831900ca386c14680970d420f543f58f908d2f0aac15a82b701723bdc268903d244a3c5476885011c8e01243cc845d0c52117c229861f04be) (ReplayFast.packedGroup 6 0x2e4002825f0dc11d0605c8e6a8dc31a7473586d58f321e5c2689684817302e46a18e770a52196429486a700c64d0232dc037116222dc93a87e3107602442ac8131027e04e46c793371b95159e1e3857c881f1e5c3ca86bf07ee1dfa1eec05329a9001672d800507b702e46a143bd9abe14dc6b140059cee0f6c91288af000a14a481d400587b64894457882b0fc6209493a8e770d5200143cb83dd081e135c34e8567077a1d542ea87870daa3d8c32d853b01111b562c78e228acf1b14a7a856687bb0f74207c40f0f2e0ef434d87550b7a1e1c7a185bf8d0614d49d243dd87ba19fc32c85150a7a4ad47bc440f8d52367436243db80c239dc00282b307b614f429a8529081d159e33f86811f2e3dc46998f58881f3bcc9c1865a87b739dc00283db0ace1e1c7a18037081d159e73b83db0b7e1b542b38e828dab018400282b31cee0f6c72f88b70fc64f7c45792e527064f5435493f507aa231c1878f371b9e364c05f86d526f238e403b86e11e464c4c44085e302621d8c04880331c091b863cc879520891b5679b87990f2a40e479f45679cee0f6c2df88b124ea3674354825909964e943a08005056639dc1ed8e5f0b7e22dc3f180371c1e0514458927500c220ec9ef88c706224e0c37085670da916fe6ce94fc881f1a0c3cb83bd0d361d542de84e124ce53f21edc0050566397c0308e770d5200149c183db081e3dbc0a285bf077a0eec7cc8e1d0d0200cc346c6c727b6383a2dfc06127064f546f3869d099e1aa49fa87990c52117c30f825f0b7e3e6c9798f5729264f7c04a8dab0afa3e4c75f88af25ca4c4c0df8e4b00ee1a322dfc06127064f546f385bf0eae4de43618e4b00f61a346d5949327bd1a36030857d017e3e4c95d8ebf02da22dc70e87e300660242207ce770cb239dc00286a900c24fd49ea83db0b7e1adc34688c7061e524c3b0937907aa22bc9729313081e178c73b80050566390c7d082b30172114c03b88c90ec61dcc098949721011dce04880331c211d8603093df07aa37b47b98db3028a024404a803303ee38841dd857d231a3afc45792e52626178c0df8e5100ee4afa346c5bf0d6e1ae49ea8dd31eba3d1c9bc81451c7a524c03b806127be02446cb8033017e545c70443db80c24e0c73b93d50b7e231c18786a9207622bc45b87e327be0f6c35c86b70d1a374c7ae8d9726f2054c05f8f751c791a362df8e770d524f540309383207622bc45b87e327be0f6c35b86b925ca4fd41ea800501721c3c20793d51f025a5c6ed937902a602fca5b8e42881f4c4c2f186a926aa163c9d58e511c4237b403b876287b74b9434e8de71b5653240a980bf1efa3d5c440935500ee392a17cc6b91e9d0a163cc845d08a61e5435c9503067a1c2a002ce771cc6001405c845308b20b0c17c82851a96355c35486832942356c207800100ca34e40c583fb1aea0f6c36280b91aea1a0c3548797116222bc93a9225119e0a3c187868d0bc61d846b1872d0a62500c6b884e11a7a1a6c3b9468d80fe1a0c05c844b0c3e1a346af81591f724e9c12181290a2a1e3c00980231ec2138411385bd25651a3605c865f25ba34d42ac8587809e0bdc2b0c151266d103e05c94a11ab61aa43cb8795081e22bc912809727ea35d41ea9050881f1a0c1eec6a90d890a1617c828500c63a44733428585f2398c002825f050a3b0403083dd26be14f479543dd9e461e5c3ca8f3f081e17cc35e93d90cfa1dfc28a943e850b398c00286830a6a0a142c383dd24ea22c436494fd202a062c77043dd9cc60a1429a868307ba1f8c45b94fd0ac10f7673182850a6a0f743e68edd0d1a37e23e6c0610ff218aa1eec683006e14d49d285bd000a398c142858704be014c0b6856100c20f7431581f7036609ec73587990c52117c30f84d125e63e022c3c5350d061a9436488b1115e49d491293190ac33b746fd8ecc850b14d434180370f321e5c34d85610d4a1b2445888af116e49d491287e3274a4bac98c85bd0ab21d5413c8273078e1bd46fc8ed5040a0a1404980951b12017409893371b8d158634d85350d061e64314879708be187c12f858709a219ec97986a10d9222c445b92750fc64e942b087738b7a0f1c3aa45878a6a1a0c01b8ec529fa22dc3f183dd1e9515867708e2100c20814315440f8f3218a422f861f1e7e3c8c26892f285f3398c05c82c3081e15843e680050b0e05b429482f90ee600c43f286811efe524c52b47e5806214a4a7e934f116e07dc10587e310464fb403b8dda8f9b161c2ea88288ee702e416187730b7e19fc3408daf1f2e0bdc2c086fc8ee7398c05c82c3081e15842c382f90a524d1217cc52900c616fc766820b05f200c46c482f71bb234dc76e868111a622bc45b92e50fc64eac04a8ee102621adc76c93b11d4a371c76485772d890be6766820b0f9a4d3c17c86811a6e3b722c3c52900c6161c7668df929264faa2c3c7f90a52018c27e85bf01721dcc2a688990a5200cc2c38e111c1a15fc9de8e191c4219fc35b87ed1c391dce3fc85290b7e015c3b980330b0e38440ae82f70aee4ef499b8e211b6e1adc3f28e1c905313f434e8057017213eca69859d0a991fe610582051c211f367668ed5041619fc9a747738a524c1a2c3c031006635ea2b0c40f0172352c05c8d630a4a513a280c05725b5103e34e84cf01720b0c73187990c52)))) (q (q (ReplayFast.packedGroup 6 0x1a2c29188ce8d5b35cc1a48dcf0afe1c347978f671aca368c7a786ad1f113cbe32d8c149ae700146b9857f0e1a3cbc87b8d471d3e36143568eae9e5f0b8c6d18d9b1a6a362c6cb4d73869200147938f2f028a3dd47558f851ae63d4a7bacf2f028a3a6c028800505ca3a9c74f80630b353dae3cc87950d760ce43854f2f800a351c1728d689e4f3dd47b54ec1a6fe1a2274dc0051d364aec7554e9b85ca0b8c6d34dcf800a117422583030afe280217cce7705f23a2c00287991b9e43dc79380430e1a3dbc3518e9b105e3e442ac86f50d263dc43a08f629d37001487b8f2700860b743e792ad116220bc9f04dcf85f23a2c733870d1b9d086e02c804508b218940a780bf043602da6e7ce7f1b261a8c29686830f323e44a82855911624ab431082dd0dea1a4c9598e829b27001472b46898692161600282be89b702dcb41933885f33a2c00282f909b61e1c34f44db9e5e20bc02c8f2f000a3a6c79982e50d163c9c30f86290b0a11741a4844b060a1e643cb8c13130a157c392867b2e0e364c98793731d8240446e742f98c3e18a42c283491d16001495f868925b61a7c96e82f909b643dc7ba80432c51136e17c80050a5a4b5c75984db1d450be602c800508ba0d2422583050f321e5c7538f6705ca156c60989890a2e1c9417c867aa5bb016430f86290b0a001422e834908960c143cc87970d4219ec96e8ea71ece0b942ad8988a5bb0984354882f1d92156c4ec52db8f0e3a2a96bc68900860b94b1652bf9ed63e14296878700b23e1400287990f2e1a7c7cb92bf0d421aa433d82611da94afe0028eab00861d047bc52bb85ce3612959c04324ea4ab444c874704dd4a762f284fea52f4e1446952718d321b52934c15b2619499e09a80f2a4bf001415e5251808e01c410a80b6a49f22c4a7e524580b20c2418280bf2539268e22a8447079103ce17189a281cf016407380f2a3db0164077937699cf038c0d6422f99ce47b200cc059045e0062917c01526d547b66748ced0c062c0a88bcc2f0c1a2b522e2d14f0b8a462a2f5c5eb22b142261a88894a0bb0b3c82850599c72165c94b505788ca103425b5051895654b2791c7751e45413e04282c49bcf11a46f3503b821e40ea822d0892cde4752821c49f06b2498281fd11b23220c9483e503d88f6496281dd1171fb540e62509704a06703d418150318b521ca2804c47328cd3fa63e2945e9eeb001487b82e51ddd280622e8f748cab1f0c32a490d830e224a02cc90d00b22802464c7c511913ed608f94689f3b02bcb234e2f9c5e39127cdc7170e264cb27c9c6490b593e367f48f8d1fe1070617281c09f231a0c02194aa9f1b146c7fe4f7d891612e27bac00506093dceaf591f49ebf11cc17382369e87001422e844b06b20c1279fc11f28853c8e20f95d89e2b1eeca994f01acfa4da2771c4af06893b7623c95e49d871d4c7804ebd8e8e42c2736c1bb2131399631c80f70489394e25795f69c9718e4ae64d7d870612a46be4e47895e3dea3f9c46b0fe538fe92782349c7311ac4164e35894256ca717d2710c9517068be91550b8242d2716c8df2b1938963aa87929c4717a48694e1d886602da70dc6330ca5385617286209c1f12acafb4da5a3da135629384d493c314642928fe689ab14cc8a344d3a296456428e8fc889a31e042fa44cf8956488202cc0592696278202cc4d1099e369426a805909a513562688e6b0a3639da269ce0f09a6134445144d389a61354326862c9c1f369426891630a3245f26d2cda509a2133c8a385212299383629585191fd5376e6ed8db89c0b5b247094dfb86b6526a503c4ab049d27e61b48273060d159606b8564921b134426a863d0c7e27e44868a069b4b37ec6d284cf0c9a399c73292449bf7133c8a44df9895e1efc1bc84c588f213126f3c48f096d0ec623b880511be0ec47054ddba4be36426e5c73f02f253326e3c6df1b8303246dbcdc11b21369626791549b3f032477e4021804204a26cec0452601206634588189b1f4ecc29692689af71a94a014d4380ba04ec29d80909197017c4654d3da44a4b94a1793f4919f018c01a8e6c919700d40ff8092919311f4ad140cf8aba033a0b5c68902d5228e451917322ca14848ac45e99192433c2f491609193179c2f290d691731a2c80448a39146459c2929156914714dc28f915a9133010c27048598d7e1e3a421d3551c6920a623b92511b211a3635481450d19136e26d927511624e323fcc0610fad1f9618788c68fab0c6c46347cd827e0184a5740b9a6fe02e23a0d439270105ae01e816a8407080c3ea46e180c600cc10280928d371d64455465ba5f2357c2948f4687b704f4532428580ca263a05cc7170509001600280b90a2a4dfc3a040b98e821b841ed8005054e097c36a869b04ee09f432d80b88ee7017c0ff862a8ec319649ed862a8cb739dc09880370cb604fc09c8e83006e19644589275107637ec2ac8d9f266e376a32dcf030cb23bcc9d788b08173097c00286d504f609f434d86e101720f6c15482a70c3e189432d8ef71dc61f342eb87728cb7097c00286d504f609f413b869b0dc202e41ed82a90ec239dc3e68e3500be196c32c47cd8cb222dc3f18e171c4d1d8630f86250bae1dcc01b8f151f1a3ddc3b092e327011dce01b87731e3a3c4ca3293808ee7538c3b0c1f7267e1fe2370ce670173) (q (ReplayFast.packedGroup 6 0x3ada092c0b9077a0d2422e8453067e001435286c51162049495682f91d1d0496352845d0692112c002830300ea0ef405c88b1115e4ab491293790e323a6c09283db29ce4b846d5800127050f6e12c80051d5e3acc18d86cf0e5a25f4455435380ea10cc9344125800a3924755821929ce49a46d340e1801a0b2c1a480071d1604941a98787077a038434b9015000a012c1ed8e9f1d8a1b1445888af255a4894a7393d51b2e374c0ad8577266d0f6e34b804b202a0d2400286290c3e18942928ea31d9a1b1445888af255a4894a738dff1f4235bc187806f09b50c860028ea305ca0c821a9cdcf0d2d0c868018696824b003416580071d16405400284530c4a1e1c3c283bd0bea0d4c45888af255a489497283211aea3b8475b8f811eba4f546ff939f29ce4d546f6830f07aa36cc7288157292e0492190c6890c4a17d40028353116222bc956922506423a7c76294e727aa4de46cb8dd31c7a056c022806f043202da190d2e5244a0d2445283211d9a3e847218157043250da190c0050bca1ac4989805b08663a3c93482f9a9ce3622165ce8b000a1e14158937f0596351c6ba8d5b0d0a1a94070935b1ac622bc2f292e525d10b2e9bf82cb1d161e140028e571d0e39ac739868527564e146f040e181c2356a165c53d0a523d2a070c5251ac5003672f8e8b0e3e001e7458e77000e1e1c1de4007801a3a2c07082f91cee1a2c72d8061080a001400394fd116222bc45b92ad244a1f8c46384910f0a3adc01a826f0f9e024c1be965b109e0fac1008f80800f39dc07082f91cb6493c19080071cee038472d86a904b24ab416588aa86430be44ef40079d16001c07083db05f239dc006868b1cb60f841f186a9080a1e5439687590d9222bc3c3842f244a3e6466b88c7064211ac25fd2f109690b2e745800701c20f6c17c8e77001a1a2c72d83e30b0a1014002879505960afc25f8cd708d612d443388df0d360dac60b469b8dc61e7a165c6a9000a1b2445788b7244a1f8c46386f905963dbc757803504de1f3c6a1846d08811a2e0068e7705f23a2c00380e107b600143458eaf1db21a1403082928d17003473b82f91d16001434d80610d160a243c28eb68d37038472d468b8d46001403093f5244a22bc73a82890f0e3aca144c6850525003602c85851cee0be4745800701c20f6c20280051a9e357c6a58d6d1a8e12fc12c86a90d0a54143f688b1115e356c93a92ad244a23141928d3900f61a2c06480bf02a21ab4006800100d209bc3e78d3f08da4f646ba8289051e0c8434d830f2672079c38d85111ad219cc9ae946f00a2355a34dc795196632a43d286f9096a22ac432873110b50a26236800d04b20a241f1837d0da61a6c37d46d38da61b3c41846ad800a351c354950511624ab4345807b0d0a4fc43eb468b800a351c69a826d0e3635a22c2c0070b09196e3428325864a01943eb45858572397a17cc00705f23bdc7b38f770a720ae46b242f9800e161415c82f88b37596c43345858b0a3bba1edc7151dee3bbc1ed85858a6e3bca1edc7151dee001474986851d761aa422987870f0a1b247818f07116222bc956922510824de46fe8e3302da085c2c28071083e208c0f58eeb2a0648821dec0050d0a1a047594353a9fa1b243528ee085f30ef429d853d1ec503860038e8b01c21c5472f40e1800e0ab4070421bad36219a070cef71dde3bfc0708eeb000a3a4c34282b11d4a018c6a740e19dfe3bdc3518eef01c2098436a82b11a9e086c77386950e49086e0028e930d0a010ca55855b1df61a4c78188831de50386156937f1dee3bbc2908eea800f3a2c17c865b0096086c36f857f2732156438683db056218a430f8625000e368c6cd85371add001e002859b000e43dc3458ea6800f00ec17180e11ece3b440a1831b131e0d540038d83107903862028e5b29ce206c41f87e9102e489435182e300760c6c9c1828f06a6001c244882901c1166e0028f891d5e3b64342855fa9ce1aa4b1343db85f2086c2bf8e8b0e1a001472b8e7f1cee535c6c0421b85f2196c1ed8d730abe0ac410d455f8096114cb4180b724420d246e7814f1d36305210dc3db05f2196c10d83491b9e117422987950abe0c3c19f833d2a06166c1728f851ea63b543428da08b37305c3238b8a8abf0be432d821b1ae60f6c02583491b9e157c6c288810d5a166c18c888717ca0b947a9459b827a3b4476280670b35157e314861f09b6162c74d8c131cf639bc2af8d809b0b40a46f14d7387b60be432d821b00e601bc04d8dbf110204f454748819ece3b24342901087b70be432d83491b9e1174229888100e601d40378d73067a026c6c2831917d20f6c7934d859bbe375c2908dd29ae73b4476285211d91220635688a28d9b187c31286cc8d5b48fc1a4872489b7114c0a784da84370d246e7800521ee3a9c10d868b8a6e3a8a10dc6250c52001430f8ea704365024755867f06920ac474790111b86540c392421b800a43dc2908eab0cfe3a7445792e5206a370c037821b1d36053c05f82b111023a3a10dc06f000a3aac87b86290c3e261410d858b1b0a157c609465b86920be474580051d8235cc356865b21ee3a9c7558d471d3e14ec33f8e9d0e4a22bc15f92e5206a3dac6e1465b8d16196c32c88b1115e4ab497287cf000200d49f98d5a919f1a9ca82468b9ece3e146b28f4f028a) (ReplayFast.packedGroup 6 0xdc29780610ebd037e17380de93d702fc0268058934f14cca65498fa442110c121497d86a24a14af7495b80ca4e0a47ec6d70de9231601f86c727ba22c40c3947e915b0174456406783f2019a45dc07b254922969ea930b2a351cd639a85d10ea904ee8b7907d02763f4a44cc7c30e51220e0a9933680b30164911488180b25aca430c0592da1216602c96b8909f016466a484380b23e1a41ec05912b520c602c93b6905f01649b0481b80b25a8a3f5c05927711fa602c91e28f4b01647d4473180b24d92396c0592cc11bee02c9662829301640a446f980b24f12374c05926911b5602c92e688b7016422d46d380b2269a366c05910c11ab602c8dc88d4b016460d469b80b236a234bc05913d51a2e02c8dac8d130164ac7467d80b23b2a33dc0591de119b602c8ee88bcf0164b02458580b24a1a2b7c0590dd1158602c92888a070164ac444ff80b249fa26ac059282d116602c931a881f016498743f780b219ea016c05900590fc635480610d0a00d41f893f507ee024c204949f29f90fde342934687e31aa434293fe85fb0bf42b043dba54619b42ab43bda5464a9433685ef0ade13dca3180130aae1742190c0612a1e038217cc76d0f590a761b2834084d701d4a08412582764bfa089c14529c502e626a89e11f89003602584f4800f00349bf800680cf00d4b7d400780b209ac08980b9001a098473b8007000a1e6431487970c3e189409294090d4e0a741908391077a1afc33d88bb0cfa0be49ad8055115e4b949aa83f10a0638ac6a3805b00ce4cc41fb816d042a370c9e2928e877b189431480050c3e502414e8e970f2e1e3c34c81c70eaa37d42de820928a61852190c00d04d604943128629000a187ca04829d000e044c05c844b08b20c843ab85f5191a5ba43c7432180b2003413581250c4a18a4002861f28120a7473b80b904c21e643cb8eb70d7e19ec33e84fe853b00142f185e50bce3adc2078e2a824b01640038e77001a044c05c8261000a1e643cb844b0f2a1164312868506421a640e3867b07921a8435f86c90bea22c4956812519223234137829d007e31e43ae8e20824b016473b8685000e003405c87970f32098408983210d3219ec0e386bf04d6049494e8f0f073a3822092c1251e3d0c8602c8007001a044c13087990f2e0c8434a88590cf50c860038e770d0a003413580b906423c5c7a98f970d4e4d6c1cf88b1115e4ab4972878f04de4d540008e490a06178c2074321800a11642258007079639dc342800d04d6044c05c8321077a0be4353935b00aa22c445788b7255a4b943f1826d26aa398c02c8261073e2f9c6d78e4f1ae201f40b68215005a339c05b4321800a1164225800707961e5405c8c911d161f0c31f8c8e84d7044c05c800d1cee001c00286290c3e18947518f130d0a0c847a5935b11624ab496c8e11038e3dfc1ed94bd04d600d401d8d631ade0abc2bf8ef305ca3de2089c0b9001a39dc00381131e564dfc0028ea30d0a1e5c7a58ea126b60e441ed88b124ea4ab444c8e030c4216f43aa86930dca3de2089c0b9001a39dc0038e8b0642364c73381131e1e1a9c34288fd26b6500c6a988b1115e380426d92e51085044e342951902261a2447e8f590b0a010c342879724ea4ab444c8e030c4209bc2de83910eaa1a4c3728f528d131a143cb8d5b1ae23a849ad8391116249d495688991c0618842de87550d261b946b44113822639aa2c2c8b11bc21e047ae4113a922546434287970d4e3a849ad8391116222bc93a92e511324d542de85851c3e1e043aa82af0d26044a2c2ce2709b705b410a804710f50c869bf800c822738646fe8e210d4a4b5a05cc00d1cee1ab474580071cee003405c873f000a1a040898ea307b64dfc19043e18d46136a190cf4b0d4e589c7a5852118860014751826b06421a6a089c0b90e7e0014340853d0a4a14dc9bf8e9f07c2356c7a380dd1ea61c4c7ab86a31e3622c4956826b05ca0abc77540b984c202e47898dbb1e3a14c436a86991e1502e6344858504c21a2c29285370a6202e436681130da61b5480686968da71a643498f3282273dc40898f3a817314c429b852504c21b4c36a86f90d323dc405c8f988df320bc05c8f368da701643cc87970d2e3d647ab8699261d1b363458525000a1a8c9bf86971eb23a7c0e38e091e364abc96c468b9efe1a2c356d37f0d2d1a6e1578ef28d1701640028ea30d0a09843cc87970d32071c33d8e110d42589c96c468984c214f429485351efe3d2c9388f2a8b0b09846b18d710a4a14c46ad92711aad003600380050582187c3148e8b0b0a1c7c38d836b06ee1ab40038e770d360034344858b0da61b3434546d380961a2a344c44b0c3e011425d9352801b003434446ad9d1639dc2c2869b0e2a1ab2358c67f06491ab60028e571cb639fc32d8dbe8d371c7c3f5468b9ce6396c6f8941d1ccd1a267138e5b1cc60bec73d4585800e497a2afc4072665003602382150019136e95688b11e350f861ed852507790f6e789839f1efd0d4e1a98e62877b3d641cf8f0e86a70e7c74142f9800a0be474b8eb3074237d217cd2f7073e0e9470042cb96d63244b128d06824b001475b839d1c4100360388377016d001e73b82cb001a0d240028007010a0afa070c0612df9001e165800d000e3a2c07080050f0e1e141de868906a604946d98ee10abe))) (q (ReplayFast.packedGroup 6 0x19417d43c5873a137a099c49d083e00840988261002e098c132802507aa0fe409981031b0235fc230901d04be405c00b902527f2409c0a6900b078a08549b1414d873a4b6410488568267098420f826507f20fec01081310cd6005c131801f0cf200941ea82290eea1dbc3c08ef927f20d24358881b08c21d5431b893b047e041c26e813302991376130825f0a2a139420084dd221243b485091112922442a200d13d22e643ec8a6949121590536042826104ca0fec0988017003e02dc2008d551292228c2c8814d0fe221ac329895d12ce191c4eb495dab1625e43208a12929327a432189e689bb1aa42de851509ca252426e9392929344d48799483214d24ee2de8261002e007c11c82150baa40648129027016e407c354851509ba3a52358c261002e007c12f80250c3e112c72b8e5b1cee12ec94f86850d5208542ac80b70a2a0a4c93590470a82399a24ec41f004204c400b8263003e099412f802520563a048a08e832202040c09988590d6244bc24e8461047242c41ce897f06a226ca24ec2612232129c2529645093a41ea358c025002e107c00f8131004240ac0818e8304c2446412f910122823a04131826507aa0d8435884a71aaa4fe48c18461016e1aa411c8515290642c2358c2612232097c880964520f601948c186850d5250ac36244df92c604444cd449dad620c644cf413792fe248c0c0893a826708a424e40218d6226944a480210d6204dc06a80d90262097c1a6895d288604cc26f811112d9137e06484df20d20ae46c14133a88612a40648261003e00a413283fb07f241ac3be8133022207b47e089371b0a25aa4aec01f004a04a24a4c6b10262252412396450042107c83581110c8e26ba4aac6412b6d2526358813701aa03640648131004a25247bd896c9293110c2538937148e25aa358c361094a04dc01080c904c2098c12f8513067e1c3c20f96308cb71c1c19f44dfa0ca0bac83b4137883e008409880d312f604dc253895f2c8a0444835413784c20084884825f21e209941ea83fb07f204dc40b92ad244a22c49cf913727b21454a83913c826f00ec3e7913c81a70d8477c4021931a1014064801704c600a4132825f01b203544aa86b10042137c32d894905d6395c23080d30b3a16242728137035e35d4a1a909e9293032400b82630052099473d846101a616742c484e5026e06bc6ba90af041245d232dc131002e007c05b93f88a270b9c87e82e322550b9e17582e721dd137e72a82eb1cf104de00b80290c7248d2069c949125e120423e89b7081a273a010c3d512aa04dc2898131002e007c05b84050cee19cc335867904be009477c83610e221c6c26f80d30042419226fc131003e0094094907481a7145406981310d0a25744589275255a137c13794bd25b20e4432d495d8d8e1a8c8c9465b8cee19ac00b80290cf21bd432d81b30eaa42c232dc01f004a1394094906c8a27255420286b104c209941fc865b028216441fd80c90ce6007c12f8fbb1f7a42043888fcf1f961a143f685131f89196e20293f901a603640988017003e02dc28a840504c2007c014825f1df21c7488790f722ce1a1435494ab2292208c2a09156826f10140648131002e007c12f810f026e04d4099895d0dbe365c05b865b1df21c7487b4d979f7e360e38e902292bb098400b801f04be257417590ed1f7643dc03280b70a8a43ec87c8e9521e525761308017003e3f3488a9169016e01942a2917f22ea3a548a746b18262257409b81350266098400b801f04be360c87790ed1f7643dc05b871d0e2e43ec28a90fd0d6243fa6c1c2eb04c2005c00f825f0cb602dc160465b84c2145477c865b222a45fc8b48685064a1c5c8c4465b8e3a1c4488791670cb645aa4aec4a7094a59141308017003e097c832906705d60b8c83b90690e3a1c449fc907520e241e405b86850f961fb4836854120dd25566c180d5080a09841328d55126e25740ed864512a9257649b840504c209941fc84a90c8e25726c1c4051b060324aed95b9080a09841328d5503ee034c06c8131003e097c01283d52a3a36246c28fbb0266049c8324d89936e1d1c4f84d8584c2099431c94270486085422183f89b070324adc866b0cf2576c3aa867704c2099412f910105d60b8c8c5912f0dea18e4a13871d048645b4221814107f208547e8449d893a11f492a4d75923a03544914d7386fa58fa6b8c407260535be38387b497df2fbc7d28f9f1f5604fc80249e19b4a5bac70689e11fc135b61a191a50df135a600d8011020935963ba93869ac73b0c45481a29abf035cb714d5baa721d526abc48b06965a326a9c5990c953546255811f0495353e3728cb28e131dac38496f0983712ac60d4d4b86964bb23fac7b91c35052e3fa814a80b3045c02c4cd588fa18cc7eb8cd50975351e2cb864a9a7f16dc0ef85f89a73008c00e88589a6b1dec3bb83f699cf06f486f4cd5ae0627ac6f24cb388d655fc25c497788d203544bb96e6995310ac1104c9188d238fc6f34c8f900a237cae44c8d82f220146dc48018bb635442eb42138426200425b4c79891e310e23296229837488402c824e982f201446f8db924861e72609c0af044d02ae01a806125264fd204fc0ab013e00b25f3c68304d643ca5f2c5d10aa604a217dc67f05f6495c14990c522060f54038816d053e208c2f990f48ebf) (q (ReplayFast.packedGroup 6 0x844aa7843d13f9084649482130422248c358966911d221bc25a84b70db7101477c44b5891a122c25a89208d63097c37282e701ee24ba108c26104be103477c82bf083e021405986db096e3ad443487f70d622614320861112be18fc108899903724da2358c66b04c2005c12f86e505ce03dc0ad814f09ee276430896aa85cf0b9c35846db8912122c6c089e913391ac680b82e52035084e494892712fe098412f8ef9057e101420f8085016626c44da84890c223ad410986e502f2392c4db45c58dbe59a44748ef910de107c71c89b0880324acaa7843d1df2101420f8400896b27a449244018052005c0d984011226392cb5784b5002e00a40d9825f0b8a1ac44a886e5124607244c8440192521004493897f137e26ec1a8860d224d10062008747039244bc1a889228803097c4e2899109121b6c1be83511d6a219487782df10b50726200843b0391244e47889011226240c24484009b2f0df40e44d8984c20994254960692573be433586790eaa16f400b825f004a1e1c6cb892b1b36041c6c44d9b8a2a16f4272826104be441488e9187291a45526cbc26104be0afc33580170166365c0ad80f7029e13dc88e9187226645548b88e9920fd365e33586790eaa16f412f8d89a7861754882902f230e44cc8be915505c63aa26c2d569096d360e23494b328e13606246848912c927c60bc96f493d3098413184ab13d124a6232846712fd24761308017003e097c15f80b713e21394b7c488babe2162a2f0c5e1123a24c22f0c5e1111626ea099c133125135fe4c1892308162602494c9b1138610344944d758f8a56c2523c6f7208a0c7418d908293e316747a649e9823e0cf24f1c42f1df125ce131826508f65b34b6184609257098400b801f04be10cc495491d924e062448e44d3887a1f1cad8843d0f8e27a400b801f269602dc269432388f6005c131825f004a0dbc19196cc887b10f44e84951925e061c4f846b1a1fa0e948c545c5a15e42c43a38d890dca264221ecc13087912d64bf86770cd6005c01486790eaa06cc4dd8e4b136e13ec37a86e50b8a42ba21ec9e90cd6005c0148679035a10f43aa86b1096a25044dd81830f8642d225ac4b5030e222e0c08950896b007c01490b10e8e25cc3dc8087148e07ac4e28e6d12e110f64f189e90c5e5674aac890111e223d463c891a83db098400f802904ca07b444581f085e32394474883510de0bc421e84b498271f0c70d49e393d22f9a496c017005206cc33586790eaa24b44da89e3030e3af25f3c13113bb005c00f934b016e1f0c269c6770ce619ac33c86570b42257444089dd017302e426946b193d21ac44984a47803e00a4780481b873a206a509c80511be549ca6e4a0d880e26924f4c4330cd619e43e187932a6a1d524f3c433182527061be8407296126961f3944892eb1224245899c92e7254463c8a0c92d71ee4771495d8ce6007c2d392a2927712342478978925702dc15f487b86fa52c2201c26104ca129c0f387750805215e20f878e90ab123c200c4012b19206e1cf94cc8d63249cb12891c8bc3060c0c3894089bf076c2f0449d85c604da200c8e910de415a1e2c3491df104ce0998409080e24aa099c927081626ca04bc0170052099412f83cb07921d4c0d740218262098400b801f04ca097c01283d50042107c04b873f02660f1420083f9093a21641e78103042a405c80c80b70a2a1a3c8138659052622c4000947e893b0f144dc4401878a025c39f841f04be12a425396d71382191c4b143c58266025c39f841f004204c400b802904be00941c88401016a127408181070c720f1426f8443051a06cc272953e89bf0984132877507f50f16098841f0052007c0998401016a0f140f680d3094e13760128f7a878b04c420f809704be098413283f9269a129c1e2449da02e0e7c80e44018266107c0988261002e007c1328025016e3554093841f04ca098404b81330262005c00f80b71aaa10041318261094a0d8419e440184be04c41e2d645078a25b408889a4878b41ac1cf90648513040c80e4133883e4fe204bc41f04c2097c160809707aa008420f849d026604c422186730cd6098400b801f0cf2009405b8289044217840e3851109ba0bec081819b0ea90bee80c901d204a40848079027203e14c44764289812e04c400b801f016e07dc1ea8021083e04cc25384a5088619cc132825f042a076c1e4851105120a3480e900b2042405c1ce8854851b005c012810328f2041a144c1312c8a098412f910921da419c1e290a0812f04c409984a5083e0f542538ef927f202d428a964504c2097c04b910921da44448899067029a196485088af05124b942a090352219025e0988133094a107c1ea84a727f21454b2280970a820a349c8915a851b1aa432c88af244a4e7c9fa806520dd025e1ea8021083e04cc25384a502624d2c9fc80b50a2a591400b8025012e1aa432c88af244a4fd40328fff20da041c2ac926a812f005c014825f07aa44f48b990fb20ea4534200806510f6209404b828d230a04443ba897312e90a2628a86b100ca137c2a3871d05120bea358c261002e00a412f90ed2226442c43d927289bf19cc12f86a927ea489445786c72a0a2f9a26ec261002e007c01280b704820854081900f2032409480f80691d2a409a144c06505110bee130825f21e243b487d906521fa) (ReplayFast.packedGroup 6 0x42c0fa89ab1b6e0324181847f0512100a0fac2630692097c3a481f486b31b7c37983590422120c0fa435984ca098c1a4800313420d641e28461090624fa18ac9ab05132104144899c83eb122c4a684690dbe098412f8d91105223744738405242607d46dc8403072a0e7442d8311062a466c3869198878b23fc06b8db686b30d243ca85a305f711ac3cf8ef911d21014798421186921b7c001925504c2396c745831b0e1a0bea0a1c14313a21ac4130904306b222047a141438d620d2410886db103a0d240a18443090e5b3436f88288287207411883c5061e09841318349067e050c12f83fb0de60c1c06496e3091e280a0a1c25f069237cc183870d0e1e461c882902f22e2050c079481d8ce619ac13082630cf209941a4894d0452120cb66881d067e1b54440c70d1d1520761a4894d09065b3436f84a509562204235881c91032484b4e8964878b098c12f83490e9225341a4825f08d20f144408f5107ce219a440c9e912d921ce256846084230d24108484188d2283240ecf510ebf537c4334749890640ca358c3492a9e04dc4c1468f807635649704677a0763f6c32dd0790636419a1fdc26104c60fea1acc49f06b225ca2f2c469285917864a180d5130117162378a1c8b47123c24589ae897b270c248899e896b0f94833443d88ee50b41d29574880704cc4d943fb895a196a144c94d0266005c014828903ee10340c081ad083e4292144c40302660a244a6846904be0fec25a893b097a284c433843c897b10844908647126912d6b2081db0c8224821fdc40304c2099425a876f095259fc21083fa896b100cb70443d88d212dc25c83c5880a0f12201c133129a12d42018401087a18fc49a443d98f218f450844018ede3622099c289021625344df81330c7a26f4201843c826711a425889b1091212f42028133078a55d4a16873f02f210042d144bd88d24ccc43384bd136e18d464785a38c7a26f225ec4690912097c7028d5f12fe24041b889a48803100421ec64112c5100633981d50446177413595628513253414489b92c4a100421e44b584c20994b27443d9262310c246848912e2271431e840314111006b1282610866100420389c509be18f45044401ac4a11a4130826508023d4499989711aaa2712200c46904be284c4334289821625344df96251415042e4a6810b097a0a24258843d012e110c23f87c3096210f412f83450802084c25a45138e7e27c225ec4b1085210f225ac9f71c0a266224ec46909721274aba428982162534258843d085612d4afb8443051112d608584b1087a10ac12f81f70bc6253413195590f86195c327895d1be612d425e847f09bb0c2c38e8302897b007c01281271be61644234826104be1374b58890f0a2612f480b90252032408401a9520897b144c25e82368a27035406b898889bb09841b08340896b1c5c77c42fb84c6099473e8e7f08c10bae1b8816483eb11fc144410baab2042c9e78df3129a12d426e801f0ce649f49a58673279e19e433b866b1102005c00f81f5016e2f9c05c890683eb19cc9e786790cee19ac44084432bae00a400f87b9010e07d4258843d08d20984132825f08565b5c1e4873f02f236e4a80880d05f65ac447485a30f42508c175898c89bb042caeb87b9010e12c421e87b309ba10ac28945a39326245c4d495b513e9144e339825f0cae1c5cade44ddaab2277225ac10b2ab2575c25784dc88031004b5e958b093b1cfc4338c8d079d042e501894d02161014258843d04be0a2423f849d0e7e0f3c0bc8db9100a219c200958a893b12c421e828908fe5af4200c349026d0a26132825f03db0f2c6e583c88217253408584b1087a10ac12f81ed08022844322897883db12c421e842b245619cc33c877f228644ec258843d003e097c2008a110bca49f489b410b896210f44a68673002e19e401281ed0efe105c04b847f0512266408580d501b6246c2d189f6851312c421e894d04be1002085c289012e11fc00b80250b46042c80e4401891e11a424e41ed896210f42148029003e12c421e81ed03e22534234825f0802271c5088489093b36149588c908803190c4e593ad126907b6130841703da0ffa109c7c30c9d04de09b821188663be209bc261002e007c014825f004a08441098ef9020610a40d6849d096a1e1420082bf016e145409b90b1215a427c859900b0d1e3524a614137826e0d444788901030223d224ec029002e06b412f9105226642d424e902e8427084413080170052097c0128131042606b42899105223a44cc85a81370bc200fc17182e50b7a40bc8c7810b0af616042ac917122aa1a443af84e31faa21cc0a79225230e4f5483f45138422084c0148017035a19ac130825f096a0afc05987b70a26178427c892d215a429c29890aa8a2719dc339866b003e19e42ee88810b4a18d490f851111462522200c401225d12d63c38ef888030844aa78029002e06b485185e10b7a04dc72e825f21de397c494868f074a21044938941103a23343a485c50e5e1214895851324aa0b7c705848710150846108821388523be2108c261002e007c014825f1256100431b82111df2084c8999107225e43bc3c2868f22620afc89480b70a2a39d445888af256648948909379130e4324411912284273be420f8405042623e448184891d6a1b7c372891d1215084e1a8898c8423)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207c3f188ad017714f48bd408d8072440c01d911b230a42cc01f80df063a464435d830f0d0a0d2434a857f205a04d405d94e705c61a3c40f85590fc613dc008804b25223f4c162808d07de435a06fc03b2236499c81680df02834dfc8b040df8d4e1a142bf918d2c4e22e201cc10f230a42cc34e80df007200cc8168fd30556446c18c93d51056489442f88af03f64584366916f0a8a236206fc1411fa60aac0a08fd30d3a043c8c2911b06324f54412882b244a1f9c42f88af03f64584366916f0a8a037445488d9231a156481681350176037a0fdd18522361aa434e83491d0a3a1c13580750a821ae48c88341056e07ec362881d0d0246341de919483f7450c88d90b321ae0ffc0fd83d904422b620a0d1852166245c047c1410a2a023c0aad1610a7e0546089916e811f050428a951b0fba4b9409c8257011e1b344434141aa361f7497288a5223604e4454937f22c2095c366918d0aea45ba092c52302490456105917a819f045481681411fa60d54037803b2262054402886a90d0a1b1c45888af255a4894a5491610a8202dc15c914325b2528c0674141822a40b401d913102a202fc714918d0d0a043c01a853b1d7e1fe445888af061e4ab491287cf04de0ba416f84410fda458403d933a822b043c01d81151fa6018429d814114560c8208ac6a90d0a00ec898806f02aa04548b0852105ca45ec05a82b9228623b4a4190d7216605b441142e5809600ec89880b70572450c8bd86a911da520c0674219842a42ca08ac04b007644c40aa806f0d521a142a080b70572450c8bd853729065a9c067d0b3042a435a01dc03b22c204547e980cf22a64614172907d10f2464418d82190262053c079902c8433033c8a981151fa600ec8b082e520fa21e48c8845122de4614025821906ab14dc8bd42e5822a3f4c01d9161019e454c8c2845122de150418c93d524ce04f4413902d107e15fc1aa82e5231911468c286a90d0a1144803907c88a304547e9803b22c2033c8a9804b0a8201d41a48267050e055c70e82bc819f04547e9845120fa033c8b781570af5033e228907d022a3f4c01d91610d5e4644a818515019e461481686a928ed1abe228907d022a3f4c3578925019e40b4a3b9184924b14b48c2457b88a241f402181151fa600ec8b084ff230a46442bd87cf255a22c49f088178a6245ea2bdc2dd05ca0b8c8c6902d0af65a62228c03b22c204547e98065102e04f48b784ff23224614228917a902f010c40b916f1d32461240bc1151fa6205c81680650632043c26b803b22c201d41a482870a8613fc934815b23220d049c18a61104a4ab445c8621231a0b742bd8a63021213645338e592835205e0328691022a3f4c01d916105c6547c09a80bb102e1a3c912855d270645bc491c4ff232104568c2811522a61a4401a80610d5214d496b92950d1a221e8c691910d6b1c3c8b74115806a018401d9161230a1a14354811527064f548c8907d2a06145429f868d22dd045601a8825244a4ab449294e71172145403bd02d0afe463201dc06d230a1a1408a86b51fa600d4346803b00ee45ba35ad185022a221c8b786b529ce512c40b4115822a461235ad18500ee0456292917a80ef40b435a806d12463f4c01a8925244a0454463907d061e054c05f812900ee435c69e938b0125249634288af0d8d248e342943d12434894a5493d520f9221e35a888720fa46143428e9d13b622bca54902c843301d41a48267050e15048c280b70d0a4a5415e821900d2435a48ec6a304c2051429d94cf0d8e017c45b90d70fc627ac04a90b3122f081c8bd4913856a0aac180913122364dcc4ad907c92171a0c15c82b5055e450c881911b2d4e5244a7d90d7120f42cc26d88b09207081c10090b313d6435a2b4c6e50ad115c611485af0ae23962480c5af2c1d23fe1ad925291f3005400881f091eb0da4abe48f18312224a3c6c7b7259610843b786ff0e061fa43c648cd8b4a5c021f4c46507d10d4e1a98d92910311e471a48618cfe4eea420c06127bd20763518f1a82870dc40a1479f86ea278a26fc42109bd1d262568d6e8ddb005469c46db8c5e54fa369c4171af90f7610b83dc8d9b148481a42718d2209c21acc44f06b11ac63dc80868d37112c500465b8dda3ce227fc543272911ce248923085db11cc1764463875e1a6a194c43b065110de21b893c88bb0d7c27f43e9880e0fa222dc48110c10fce23283f2887f1194b06442588ea3b7a1e2c4170d9900ee01d9512876f00141db439786ea4c921b6c421087d0d6622e845a86471edc36943159a6a1ec217dc48d21110a2625187bb068901661278059288507d61678f2c828703e498f40978d62050c04b81f484230d2452390970632468204bc47b06925b34131825f0606025c07a83490dbe000c17d8211135e1f14a2f864712c10846130834904221284b2282890e1a40ec32d4289a23a0c6483f4097812e0a2217dc26304ca1e542518460812f11ecaae8425012d0a261a4826304be11ec18180c92d9a1b7c6db83230f8a134c1b689590c8224da0fac1430d62098c12f834903ea5b34183921b08c6120c4e8840301920d244a6828909165b8c064826104be382c401880d11d2507c1cb839f10b60c4487642898216253412f831483eb050c35889d103ea121c1a486df05f507d61a486df04c6097c1ac8749129a) (ReplayFast.packedGroup 6 0x45ec481935502a901de01c85150066450c03b83f12262440c12f8091011e40b417b8dd91a6e465434096a721ae27ac05d857702ba53946f4810881771454042813b022a0252048c6a90072145401987dd0fc6489445b93bf2862435c8ca816d10ee34dc90c8500811f00c428a8a5722f501de8a18085069201dc81682c3006200e428a805f22c2018ca869103011a01e403e907d21ae07fc0474077812201dc02fc08100bd02461a48085058501de8a18091011a01e403b40918692413a046c0672262017c8b080630d4e098401c851500660aa48a1808d205a00c409f8257012246343f188b72862465443b86f31a6d02368b086a7010a00e428a808d21ae45ec2a68577040616f4a72408d806627ac03bd07d027245ec8b086a7010a00e428a80330416153404a85770fc621dc45b94312329019e02f916122f6023410588d1054e440a02fc26100721454019853f22f645bc02f91910d46019c89882a7220600d4a8288b70fc6350c83e82ad2286082c4658e3b21ae27ac8164067807214fc8b7805f22f61b0428a8349022609840198055041608048a190d702da37dc1f7802d054a4a4437c95fe80bf00e429f916f22f61b0428a803300be450c15691310226080486b8df707de0a94a39922080bf00e429f916f22f6098428a80330416044c89882a7065e440c93c8685006a0f54a8e91950e2246343348659205a22c445b92ad0fc609bc465839121ae05b4763403f8556440a01cc039080a00cc0e3878e807300cc0e391950d02450c01c910304be534c2de82b3056e0aa48bd91311fa6446c29e806129fa4a5445788b5116e464491292a70fc64f54420907d205a540c4f589030bd2185201cd143007e446c1588fd3006a0ab48988039006645ec03390d700be0804a86881900ed019e130805502da085c03e83ef03e200b403385cf26fe17d2033c055218e3a34969403fa28600e401981c7232a1a04354803b22620ae47e9803500c245eca7e8293116222bc45b92ad244a1f8c3e7826f0522024c1cc83a309220b241009474807300e488d803b22620ae405d8fd280730ac47e98529028100ce0199131007e450c0339185006644c401f9143011245ec01c8fd30a7a42cc34280df27ee446a06fc033226200fc046c2ad22850226354806d855a446a01fc03f22c246148bd80391fa614f40199131216601b488183f12906053488d86a307aa4644197927880db46148bd80391fa614f4019913121660a9c88d94930b1d00fe859917b00723f4c8c2853d00c600fc8a193ef0dc100fe8c290b322f600e47e98033226200fc033c2b3220500fe10388d0807345ec01c9103007e00cc898918521660abc15c911b290a450a02bd37f223500fe0199131230a42cc292853722c245bc06e84ff231a464415c914307c24b6201cc033056a44c2019d18500ae458435380330bc645ec29286cb25d100ce02b9161006600fc881803920fa46148bd852500ce0adc1559143223623b432c90d7115e02cc15580b5286e446a033c05722c246148bd8525006600fc881869d04be00e483e90b31d0a3a1ca6988a90c6a019c2ed82b70e7e450c10482ab223601b492d91910112376490c808d01be2b6c5728aaf06220c5c237839525dd037e03780af17c902363a5867c81134b14a694067807e440ca6980330b9a4c8a02bc033007e440c34e803920fa46148598e851d0e21e42a092f52322015c8b7917b0a6e506c8bd85bd0bc60adc8a18209256e022202bc69d25ea1504454856b283616bc2e893d6806700fc881803920fa46148598fd30066019c04691610176446c7e99185028a037c02b86b9232105167e9911b00c205148c2408d9fa6019c88d8061230a42cc0198529011a05168b7814529c102368c28529011a42cc019918514e245ea046d185007241f401f9103216600cc033911b00ae464433f870f2319015e354806100ae0c6c94a87cd0cfe40b48c685810602220a033d185216602348c6867f02a24644351806722c214a403186c7116e1f8c9f5917a80cf46140a891910d4602348c6867f007e440c01c907d21661b040fd80df0d8e45bc45b87e300cd0546046918d230a00fc881803920fa42cc35d82a922860814a75916103f6054406fc53f07a502368c2803f220602343f188b701be53d48b740dfa88e4ad2046d185007e440c859806722de34cc95a91610a2a45ec03193ea80cf14ec0a28095040a0aa48a1403f807241f48c290b3007e00ec342911b011a3f4c033918d0d2a037c45892ad29ce1f3c81682dd00a2160444188fd22de24748c840df9fa6461417180df22c10b8e01d911b230a099c1a486c103f60b8c360807904c251cc19c86d7058a0fb493e870b0e1a0c52033cfd30076446c8c2803f04ce0d2445c881f255a1f8c45880df22c21b040fd950500ce1a8c86b91911cc251ca0fdc51507a5037e29488ce811b00ec88d9185011a4ab445880df03f6458206fc07929290236a7387cf117240b416e918d0b024dca01cd1850072440c342808d01be3f4c2a0854522c245bc36693851d39037e04685150072440c8c290b3007e0174456950d01be1f7c3f1902d231a4ab445b86950b021f3c16e88fd05c746443519504811b00e4881803b223642cc01f808d231a22e495688b1230a05040fdc6850d4e1b1206fd1850072440c859803f1172)) (q (ReplayFast.packedGroup 6 0x49d445792e504c200e4341918d0b521c3c8c886a31ce245848bd8041216600fc09f902d263a27ac47d403f807a22c4019915300023f4c01b88b70fc622b483e92ad0076446c1308095134e240c8a1902d0552547c881403d8cb2461201dc03322a6461434194fd00023f4c0199153230a45ec01d910304be018445788b7244a1f8c9ea862b108241f4481902c800346140199153007e446c8bd94fb007200048b7854322c2461401f911b0d52015c898803322a622bc0358921007a40b2000c001231a015c898803f223600ec881804904be4614354803322a6197c0468e99205a458483e814f017e15f4180807526e64d4c2c1845a8003461401f911b0d52015c89880390066454c34186c7202222c4457907d24ea01bc0b5902d2952053c05f91610a8645bca2c8001276a1f5a01fc057226200e48c2803322a6011435391610a8645bc02f918d0ab6070401f405fa30a01148bd86a3232200cc8a986d70cb222c493a92ad0556440c0218e030c424e042ac82dd232a1a4c37a40458066454c8c280650d061b1c035916f0cbe40b4a5588b124ea4ab42ac803922f61d0402091952166017c88180b50c420b74022940b01665b52035c03322a6461434188b124ea13842de88af25ca00e42a1917b22c21d040209355232a42cc86b821509b605b4410910280cb00cc8a98043007d015e8c2803322a6242c8bd403980ae01b48b0806b0066454c0328fd3006e461434188b1116e49d43f1883b0ab2023c816803922de51646a1918d20fa540c8c886a3012244c4346891d223502460199153230a1a0c033858705fa18ac881804d118a42ca01cc0651fa601b48b091850066454c047902d012244c445b87e300d6019c31580bb115e489438b937f007102ee1e98673120645ea048c8b70fc622bc912806d22c200cc8a980651fa600dc8c288ad20fa540c1e991910d821f5488d408fa30a00cc8a980651fa622c493a88b70fc622bc912806d22c205ac9d993ed231a45bc83e950307a64644360911b0faa1c74898406d8066454c0328fd32d8e4612035c0651fa64614019915300da01acb63916080db524c8c2406b80d645bc8a1803322a601947e98037230a1a0c6a1877320fa435ca8191910d461b246c788b1205a49d48bd94f714ae42cc88d826113d501ae8a1803322a601947e98037230a015c45888b724ea20ec2ac87e300d640b4036907d00ba0454315406d82a616b43e1879080d701947e98057116e1f8c08a8e3a80af00cc8a991850d064d6c3649161230a1aa402b406780c201b2032d18500ce45843538065223600cc8a982ab0562440c8a1806b0fc2520c483406ba1ae01ac03bd18500663a448a9406780ae019603b918d230a00cc8a9868300ce440c15a913100ca458469d91910d6a02368c286a90066454c3418e9d115e197c490902c80cb019c88182b522620194046907c80cb00cc8a991850d063a64032916f252a248a046c07500ce440c03b918d056a44c402491850d5200cc8a986832a06464494a93e1000201a445888af2956435c93a92250ab2244c816865f22de45ec0ab8041043202da03bc0672206097c8c286a90066454c34186c7116222bc93a922502d640b415a82b72262450c9ea93bf20fa435c4f590b310e245ea033d18500ee22c40334077a30a00cc8a98043255a1f3c93a883b00ee1b948c64077807644c48c286a90066454c34187110e3a46448b787cb064a40b4a3b907c80cf00cc44d915280bf00cc8a992eb0082156c2ae90b3231a159c8164039a236464481f94b48067461403b910300be3f4c01c854522de45ec28a806722c21a9c019808d115e4b949aa86cd21ae41f4067911b04c20abc4f5913113b640b2046c07722061a1401c851500ce4d6c8b040778072017c7e9803300ee46542ea88771a6e0f1c90c80b5036101de01c851500ce4584353917b00ee435c94b935480ef017c7e980770556446a03bc05f1fa600e4019816d042a01dc8ca868100e21454033882322c101de2ea882080cf017c7e985410072461202fd185006600e428a80772236017c8b086a700ce21dc8ca917b011a440c46888d304160804457914321ae4b9403e83ef11821d8a046c067007245ec03b911b00be45843538515011a0aa4a72807d228616f410190d680cf01dc88d805f22c200e428a8085011e45bc0339103011a0aa403c807d228641f409d90d70d9a4bf470b406780ee446c02f91610d4e00d4092907d00f2019c6c59130811f00e428a80330aee15d48bd902d231a023c881866903ee080405d90d6811f15cc2bb803909ca01dc88d80850066015404682a9003a01f41129235035d01de01c851500661aa403b808f0fbe1f7495692e50122139406f853f0aee15d48bd9161205a46349aa826d21ae0f7488140df80720244272808f0fba4894463830f00ee0214019805501be440c1dd82b31bb244c490c88f527aa06d4b47940520f9037e04787e3116e1aa401c85152a09024604787e3116e00e428a803310ee14348ca408f80c200e428a80850066023c881803501c2024c0fb80910a7e45ec8b0820121ae02ec43b919528d6234a05dc16d00aa13942bb8573246a4b4a048d16f019e04ea047c077007214541599131108240b412f803300ee0eec2be918d0cfe00e428a82b32262404483e89eb21ae3afc45792e50d52) (q (ReplayFast.packedGroup 6 0x1e542b895da865f045c03b8e4a865b237c4028db90a26507a156c7c30c9e0ab44f64325800e18b2191c50b254a198c00884f6864313dc36d430180fe4a8a156c2ad26960c84abd830086431fd4156430193be2444180894e86371af41e942ad855a0c4631795ca82a3120c90b80e9097603ec0a842ad855a15649a587c3099613348fc920309ea13cc008949c861b1d1c2e342ad861a0c4415686010c1e55649a587c31c36194c30d831b0602246418b88f28637247c4ab8317abf20c560ea93670bee1dc41e942adaab24d2c48487c32696386c32b89470b220ab2188c3112ab22452188d34b13ca0c046098952861b2814609934b2ab20c44323830d12d10c463238938861b23dc180c59505590bf60258075016d0bbe9a589de85d311a420693e91c890b9636f89f885c706fc1f942b389da580a157c3830ce1098e27282630e7e3c14b7c86df1b824b42156c4cb0aca265a153c34f03890a96058821e84d71af413540ab87ca02aa149c27705890a46081824a851b123c1648467097d0a2e167844507120c1447f804f005909be13791fb0a3a4812137c5350a5247ba136c36b04e63ab2134d3970ea6025c54942659c8a3e546b94233a96608ca131c635299a507c0bc88e71eca5092130c59d0a9d097e306889284af11ac79a954484ab0d5c6b042198c822f72102c1d32bf6087408b811b0111080e01681ad036603a4b4541fb8906090a0e0c37d2b35068e3dc87ac807f00fc0d18aaf03122c1a0d1c181030e2d9a01fcb4915ca060c6454017802e00fa01ec017007900e600b803882d7005c18a415d802e1e3202cc01700b1056600b89ea813f005c04f4155802e34d20a8c0171835053600b8cd48293005c9224145802e47b2073c01701cd050600b845a827f005c427413b802e20c209bc0170fd504ce00b87e8824b005c3d24115802e1cc2089c0170e59042e00b86fa820f005c0a44103802e1be2070c0170645037e00b83c481a7005c35640cf802e118a05dc0170d2d025e00b8688812b005c33e4091802e19ea047c0170cd9023600b85e68113005c2c24081802e15ba03bc0170ac101b600b850280d7005c22e4067802e1a2a032c01709a9018e00b83f6805b005c016403580d24e82014c23d0886093a010c1fd040e3eda00fc76d1e89005e01480170042007c09b8ef909061014b668e5f0dbe00d42438eb480531e7c4e840218f3e00844e84017803e553c4a689d1002e11a400f825f004212e443383e7003e04da010c01f012e0b7409b4017802e007caa780210052018c244848f07f6272a031c01f2a9e00a44e1849507f6275a014c9750979008600f954f0042100400f8029091e24ec2d189e9123500a600f890513ae126c24c896713d2267a00bc06300ce005c4e1802913ae12644cf841f01a500a6033806300ca005e00f82dd090e005c13180290922124c24a899f12ce275c6b6801f04c2025c89991070f520f8c0004067803e121cb0840658802270a031c487003e0b7404b8e5f003e253425882dd0ce619ac33c826504be025c1f390ef1cba219c42184351036100a00fc377003d01868fa8f73241614d47fb4057a82a08f2022c47525321b9417740358452120c92a401f86ea007a012c37d0fa5007e4e8836b121e008402b825f220a098488e8349002e009400f894d020640bc2f08489087a04cc01a84050939007e1b0890f0042015c12f910504c244747458e8908d60d240308045006a101400f899b1362122c16492bd07ae4bc200fc01704c6007c132825f004a120441783cb090e5a8201ad14505723f548c380350d521a1477a404592fe01146bf865c80c30d84487802100ae097c8828261223a0d24031914500c20ae44bd89811faa461c14580350d0a58a2031c407073e172c4ce406180ae097c882826904c244741a48255086a219c46f91872a8a59a435486c50e861b8c45888ef1155015e02b89fd0f6e18fc501405f88fe515a02bc90f00ae2f9a02ed5d71ef5015e26995cf02162514487866b002e097c3e181a32696195c4ea84f9139a16844ae89cf1be6136406b904b209a149482440458902066c14695b8808309dc9b8403f8fd200f631b8561243d00ee39486d70e5500e60918121005a1e946da403786c200ce81b82c2800346140199153102e00cc00080390a9e00047e9803722c2018c03b4037807644c4019915300023f4c8c2917b006e1a8435486a30112446c8c89143065e0204105927924fa57f4703907d00ba1d8201bc03322a6461434193ff22f64614019915300023f4c01b8741232a00ec898803d20fa056403d803f008240b471d81f704160804103914321ae42cc03383bf055a05b488d88c727ea0c3c1ea81290ec6004c2f781b31d724d8a020c03b226200047e99185065a4e9c3f2911a807f00cc8a989ef230900f68bd91850066454c0008fd3006e1d048ca8683007a16fc2de934700023f4c8c2803322a6017475890b327da18ac81681f7041608040269143061a435a01ed185006650048a9403b800200cc01c854f0076446c0008fd30066454c01b803d116e1f8c456907d00f2461445892751076156495682611d0a3a1c01f816b1c2a40b488180bf02a64c74027812909561be499081070666120c2308173049d00fe01d911b00023f4c0199153006e00f445b87e3115a41f403c91851162) (ReplayFast.packedGroup 6 0x15cc2c18a9d017a11ac257922b0b4612e430a8865106e21342648c67193232fc3db840708e502f605e85828ac3123c2c340bd88d64da4a21922b0b4655d465984b90e7e1b7c43388050ac22ddc32e89971c1636e4064817901791586945856118ce326468f9673197d168e24585a28cc3120cb4346158c2a2dda2f3c8850bcd02f60708c991a1a589405e8d1e8cbb32cc36f846b0972219c40294a51c1519661b1955a8c9f11f492c4631ac8e4cc43c8462b86d6592a26bc4d717a91886067842d19c1173e2e780d901ae2cda2e7cc1d01aa2dba1e2c19901f65c22080c7c30e55030e08082490eae205440787ad1072219437b80c28203123420581bb04922054409880f1072214443283c4819f2c4c02f8213019e173c080461592ee30922dfc7972591033e067805f0b7e575c27640cf8b7e040402f822b0956054416795d716ee033c2478489199a095420f8295006e00e2067cc43019d17be0e28d0c82a318cc0a845bf80be084c02f85bf02010ab615687d0801f0ab400745e7855a19822f0c2ad115516fe2df85cf953a17366869265184916fe2df8a9d1a1a265c402886718ce11ac245834f0966562c2058d270d6232fa2dfcd0d0f862a742df8e1b168516fe1a78f4110d61fc45bb9217269603242df8cfc8b9312342458b9c88f7346c3238bce82032c4c0808ce100be07c4686805f16ee11ecaeb8a9d01ae1724276cbd50c8e349a23dcd0d153a4e8c06b88031012203c41a85c90b9e2f542f0847b0b9a10943238c7488f711ec27645e18c8e333463a84931e51173e54e95d517aa135c6338cbf092e3c922e6c647186517263e484a111025c14a9a81090362402c0c08183193d10961a682c90849171e255822b0de611fc167835b075e37ec7c7869b01fe0254a688d6c8b7f022cb2e44e78fde382a080c10119c2017c5ea847d0f8e552c0f7945521b1135e0888c66872f151c35e8f548203017c0a68ce080bf3494589805f0af60e5c2df85c7020107d61ad81f482032a742cc859702020d446338d0d19fa122c7a095751966219c39f86df11be160c25784d71a3e525ca0744d7ab1a326427380e0820316642cb8591184a319c6868cfd1e821bcc0808e6910ce503c2c481791122347c26b860d0b91172e31f8d1a8b7f2a742df85c706a24994633848b1e8255d4659886d0e7e1b7c4448d0d0c9618343088d1f19fa167478245bf8b7e171e31f8d791a4d16fe6128583153a16fc2e1c34f18cd16fe633848b1e8255d4659886d0e7e1b7c444864b01c218343088d1f19fa13ac13b869e8b4712246254587891631d21cbc39719c110e637280d92a490cae08192b8818710e4195405f96260e5c54e857b0b0e160c5bb8d7919c2510c9b484af04563dec0618f6100be319c64c848b1885033e1ad8c9908fe033c13986eb26e1161e2c38b771af23094670921518cd161e2c38c2519c2349c2c7c48f12ed161e31f8b82872f34942bd83972aca160a23cc3631fd10e5e2bd8583094255e43dd88db08f20e5c23d842f06ea56143c9447988f20e5a2c2c60d0c95160e31f8d268b03561435f82950efd15ee69285738c822f522b8c35118a515be5aa8e4518f5106e23e841a8ad71f0470d456789561596267824f0396040a2b0d0012b7202fc08a44c38f765542145c09705150e563b587ac8707204440987d310a2597a198c26d0f2107b623f8273070607b20f8c6310b42359a0b9c17303e10bd623e9443095e1e5411587bf0ca2363426182f506620cd41dc839483e301f40f8455d812a0d0a2adc2cf095a1c1c1ad8a1b24c2104439d86bf012e23fa289c12b20fd127e24f87c524ed143640188dd1ebe3642281c195246d13b61b7841a85df18d407384f128490ab62768a05055a4da43db82ef1ab913361399592855b0ab44b742ef899a0bba156c6410559140634c84f289db18fc15644db8ee21d9c03144d585aa0492269c1d52c810a9e24582a68997120c07a8244897f02a46d884bd813a00b20d3c239034e11040ac80d300f6558a24ec08d0495126e3af905688c71e4408992cc84c3139413040fd81d603f4016445d8482110cafb42b38c6e079404680770565100e3b6840280b312bc02c445b80a24caa229c433241d0fc612095db088a110c07780e307e10fae72580f70c7259b40c683ea88a3101c12b4029805257e40cc818d07c1112e3e295a2847f37a42d786370452114490f84bb0bb208fc3a78443089613b439a824f01820232228c5af032a069c2208eb9011a00b42839562888316bc31b8229049a48844c7808d08a64f9221ec4832abd00a60ea95f72bf200a42268443023612ec85c8144886f18dc90f439989461efc1cc44038f6e3572200c1d5033632a21ffd299069648ea1fdc5b703be064ca1443f78e060be21f8d51507c20fbe08a824a87db0f8412643eb931e0f8608d83e087c757ec1e583e1822e00b21efc19d048259b4aed844501d6545408a802d08860f7c125429189560a421ebc4a724410f2e08d95f4878b10dc1f543bd80ee4f0a197c11b065d0e8e3e28880873f11f4250839687330de493b4395895e37e4a4b970885df062c8b142ad93fe0bbc15689d285df132c9a583950ab20bbc3e3917d22aa54d427a9187009614f47ea43958f8e4d2c265917d22aa194ca9a86570ae613cc86389f30d3242d42e1919686ab)))) (q (q (ReplayFast.packedGroup 6 0x48fca85928e83c33f1c8b2800105ba17d48ab861b0d1a4eac0fd839110fe056495685df04e21d520a0d1650eda000490c86f90bf217ec86881fb0b6e1a349bf94ed09421b4c887914900ea0f947e382010a662bba09cd21906f61db42418139028208f40f0845b03d71edc3c441e18eda00040b685971a161edc2e0416da2ca45248548d7b22cd05063b6814102da07ac96181e1251e141c038854c83d71db40a0816d0f2a120c114854700fe07ac25483b483c3105c0f041398eda0504000921909061edc3a48b2d259e45f43d687b10f121e448c3907f26da1c5c387844f265644cc182915502720f7415b8d7b1f5d05062fc81410d190ee6201837a876b153c023845903660ee423083b50f1d1d5617b90f68db31b64062855683d30d3c56f41e189521df424182292002515ca5c82d103d20784016470d84e60dac90d416b8c822f320aac4af0dd61bc40aa816b0e1a3d1236ec1550dfe1b723a5d3c926fe137a3a0ca970c162a32157c417055d1ce63068a9a8e6b289c3068aa48e63120c114846105a60b3c38541418bf61be4283814103f50dee1bd872d8c7e2a8237dc4a103f51bd637a8e588df3186c2fc46f5aaee4b1a353c6a7005917f626d85fc8dc7154c03b414b8296192a1d9c00507651b8624784992ddd1b5ea4784552d76268a34ec0e90d391b3635a8af9080e2bb2365c5991a011b26ac68b1c8d075bb434190571e8230fa363c5990b2e33e2341c68315d91afe14183068d7b18443068d068d771d543c445b58b6a17e235ac40b081a31fa344c6891939097e0c3825e8d5f182c325426f84de3e3232dd6090cb51ab62d7813309b613bcb7b46a788b2503234fc5990b2e33ca34ec0fb01191a662cc8cd08d2f1874063468f859e0d5c34743f9a6fe540c93042bb883e0aea1c4c38907f11a4e07d8275060d1a3e24187788abf11942af466b83b219aa250c0e909411a36241861b0b6e07ec25d80fb03650dee320837a8d17165c6884673808202521bdc37b0ce619ee31f8bd88ce719cc31f81a72bfa486433d868b2002328c64a8aed18fe183482c468ba432188458b868b0c1a348a345cc6b1e8221b44448d471a2119ee0d395fd09061a2c167862101f608f4029867a8d171a0c344ccc30bde348a341cae3163a2be41a796728ce7069cafe92190c7e2c146758cdd195e18342cb85ef190a0fec80086790ce519f6167867b86b60c0a339c67322f919e6227908508b119ce8b287190e3e3502310c4ab2442093c0ef81028b87165c66c437b8906090431085c30ce60b3c330863f178a2f745d7846b2b1a1d1c1ad88e308a221245dc8775094a10840eb80a706f64e6a339c6730c7e2eba339c63f178a2e845ee848b069e1d1caba4671880e1d1c12b466d83b255ba208c35b059e12b438387490eee1dec20843ad8e0e4e3a1bdc37b075919ae0e7802c875b120c0bc818d075a00b413380e9060519a60e7818d0441188680086208cbb1164230409f805a027cae9462183365264adc80e9005a076465441a7890618dc0fd81a70975185607480c70c3a07ea2f7c4091b2d050607481408b9f1984afc81d50bf634fc9b3807b0c3600b405f81fa8b9b01ec01645c38cc257e40ea8433298a08941c9818d016a00b405f81fb0b2b186c2fb95290bf10b3624182cc804707542198225015257e41c982212bee113c221836b0252008c05f8149249a042c9be81b48b0f025419f458185320afa2b2c01d002206ca281cb1f0c1a34b2264c295083a58d20b9c1730679128607d802c88f716cc281420f830e083a0bac73902ea16ea16bcdd10e0e12b43db8f210f5e1d9404b40cf80ba0d240678a9d094211ec9ba83490992575c3e184330aca4ea43c987910ea2024404a87290b421bd437e82d70efe15c625295a88acb10cc9d487930b021e42276c6bf0efd13262b884c888f7128402e8349019e4dd423d84a100ba0d2406795d70aca13b22c1c297013a591a2b2c4ab099e093c090811509af10ccb10447b953a017406783490942161c2c184330f861e4c39f87912752588460985650c9207dc23d86b7012e04042d085a70256135c385866509ee533484a909310ea423a23dc7c311321c8c2d086df1dfa035c23d458788661f0c3c9879127521ac43b5857b012e04cc37f87228b071f0c91595350af710cc3c883310f264ea4b0e8eac8acb2d7c1a78b428943033c02e84a10ac30d24aad44a1894215ea273c0970e45128602e8a9d094235e42c188631a6113265f6834f181912862e18ce086df236c315435d895619842b241f18396093a05ec4a10f8a569a02ec05d03e202f4067835d26e907c605e805d03e2132411880bd019e017454e932f08624dd43e3836f0e2e04242e792830f261e449d484e70256135c7ff44e78f8e48ac440877f0cc6356a02ec0bd00ba33841098a9d0b9a1f0c4ca405d817a033c67084c900ba2a7410985610bdd017602e87bd153a4f3c26b85c90b0e343423580d7132e139c91e8803100a1654042880f10ce2f5467e84b3049210140dc854f0f2621dc111458789ae164427380d71a19017654e84af00ba004ca21810f279e1ef408695352696195c27a85910e2e448427391272252035c2988cf6899302f46098b76817b02f4258862088e7068411040bd9a4a15cc2c18d790179104604b841111fd02f66928ce1019e) (ReplayFast.packedGroup 6 0x196c1b640ed8012086411980ed028108ce9cb846908fe1db43db83450f5a0fdc226844f090e1bfc03182810ea2522c9ce83d1019210140bc823281db0864004806101da12ac167847f04563e3c1d7809506b6171c1a194a70dbe188413f8dc10cf90e3e247848b18d503b610c8469001211fc15784032dda0fe4379845b097212dc1a4834f080a311c71c82732a0252246a2838f058a01cc07681370791116e20182af2dda0fe43798867100a5294b6743f988d20fe425c834f082318fc63543f990ce20144cb83b98c7e34421d2c4890916311a1c7cf4115b90bde3238b268433018417b838e80130024543800903c201840048a35043229ca004c009074a0ed63208bbc874b0024185c63f08063392141c34f1ef90026004806105060c2c1c786412c4a2f4c1d08bcd054e2e6c31f83ad17b10e868208dcb24dd0e3e3208b2686170a0c00482f70c7e0c2c2d7960f0806330c2448451080e1cfc6af90411a210dee2448c428617100cb128d2285ef018420182cb8c7e2dea141c6411752100c123c63f193900260048a870c8201840048a73146a292c10cd625153616bcb078a7d0912310c51184d30e5900d63208bc6801300d4004803f028318fc055c64117b100fe2d7876d2c821edc3d692410be900d6030814100c2192400482dd006a00fc10c85ad0ab21bcc055863f048e0b2a10cd1650c7e08620a5c64117a500fe3b687b70e924b3c3d691710e2e15ea01ac06100120b7401a85590de6052c01f80ab076a0c2a0f4c11118a100fe0d8916521520ed401f414b83621db43db874905ee1eb48be90b50e2e2bec01f91330c22182c0f4403580c206c432485ad22e2459485487b700690026003822b001216bc14185910d3e18d4379865b029618b41b6c553011a0a6e138937c8507018400485af04560a6c2018061077200242d7822b00c20a0c14dc1d5062a4d9cab187712a524a8c00d801106da19242d6810506d62fba141c5af2c1e100c115828309560d6c91083f90bea0a6c1b6c6350cb609c214dc6490b5a45c43c291390c7e1b32141c061080616bc1158007050618d4379865b0c5a154c7bd8443089e09c49be808d09e203fc0a585d900a61372138c7710d59052e27880ff0b1100260308009028316645b28c892c4a33ea053d4d3060d002603080090c9216b4053814102960db4138414183aa1bcc255835b04a60c54015814101fe0a42138c36b0af5091e3058d228297075437980070e3e091c0a58140848f07549b385f70ee21e14a9492a32d1e088a0a5c56d01da03fc2bc829b005a06d4219809d813a088a053c649001216b4379855900c20b740538afb015745f48ba871322e645dc43088bd11622072053d5fd0362100c055917d216a00fc05386110c16229c5598af3163a2ba443784071bcd02aeafe86f308061c7c055961b0c41050659c830681570c2c05388a710de18fc34140a78c9618443058b108013018420180090c7e0e92004c40300c202ac00484a728d2029c1c793c88013018420180ab2bf2383c18a85b7021e0184201830b03aa07dc1238d2f036a09c430590e70866088c042814b069e002452a863f0282313a138c2710de618fc1d042718c7e09c2185c63f059502ae0d8830b215200d61bd803e8013439c2f192090bf602ac9bf8009233e1fec4158034871f4dfc26f83d30cde1dc469f838e84330b2c305821885ef06c48b882f721690f963208b2a850716bcb07828307ca29bc5418a1f150a28c430885931c5d0f96b76863f144e28ec6218a78850716bcb0782830d320ee631f8cd7160a32145b186111c5d0a0e31f96ed05061b1c36683b907b311ac25b43b990ce21b440288890c9618445878aed0b8a2ae21d2cceb190a58945b143a1859616646518c7116fe0d3c24585e52aea0e841d296e321ee0324b6543b58c1618443208ac486f7182c308863f16390c2e0d890ab22ca0bde2cc803e853708b4470428399ae317c67c82a716d509c668b8b7f19d60a9c63840fb8d4e03b40164083810628dc512818114e90186241837b01f6018431b8dc5033a0914074866b2c81085e2138ed683c319045254141a33e0f648f041398f2a0b3c43940aba1ce17ec90483e526fe467a030c0fb06f601840ed84df053604e2030c37b01f6192405581e100c102ae3db876d0906317409c8791039e085c138406186f61edc1a2844f05f21bfc1fb80fb1ca6120c208812b0eda02ac0a085fb027201d400887910f12101439f9219150e13d4030825714f5050624181d9039e128491f93c12cca031c04b80630cd60a0c18540fb86f603ec0a042039e8a1c546ae414181560dec3db8a230e7245f2055c37b090602ac31b8dc52c8203ec0ce866b01d2091207dd6410eda16bc2fa807f0c6e06a46e2848301f6065410140fb890612ea055c37b090603ec05581d9028109c6250823c82c7044463240ab86f61db407d85fb027201ec03a801102c64dfc37c864905ba078490c800103f6177c34f84f505ee43448878fc7229243dc35986910155078690c85ac82c70dec3b6848318ba04e40a0c1cf094208f40e78e530906066433584590c2a104409541398eda1be42fc85b70df503ee1bd876d090619241dc921902721a7c2d691650282078411e84bb215203eca76861b229217d40b1807f016e3f1a0f0d21924a2431c8a481e100fe)) (q (ReplayFast.packedGroup 6 0x1bfc0118507114e21bc36086a71c722e1a360c46b1142229c46f886f2cd21e7482b8e390dbe1cfc5498ba28b0b122c36345078b0a2f4a268c7b7259d115e00483b4874b4a64372952480130024172c4030771002618582e500120e9420884570c7e18ac550445789a21b021d2c00906160b9422b8add17d2499494c8a6511d20fec43795fd074a1b4a22bc00906160b9436b86dd0dd2192c30686fb0a0e115c77146fb9536499461146e99142229c46f886f25323d0452c46dd891612bc1fd9369288642140ef8117028a0ef436e864b0c1a308c64b840d07fd1b7645088a711be21bc94c905717ed1b5e2458acd0d8f0d2c6a7400986160b94004969107f657f420196ed0d821b1c369886d1112192c31f96be8da7415c71c8c368d8f2b7c56b867115b11b06afe83fb0d2e1ab631f868885cb100c17286ad0596355c359c63f18510b9620180090822177c165848b188618fc64e82af1986102cb71882901920b92356cbe91c0a2cfa353c48b06962252341c46926651346268868322e11a7e2d4872a8d2f1a5c220811b022e034c1de844301de1a66046824e8d2f0fecafe869715e2101c573469787fe2bc45738b11159a1d1c1be848301ea56acaa1469188ce352a341c5af08823ae408d815307790ffe23583fe85d701b417544d1845216bc31b823f000e18b4220811702360f6c268803c888318dc22080ef131d0fee1fd868301de038c1f0808d04991a363a3840906fa061cad0468387f606941f6808d0cb70f8432e41a58902069411e44578f6e09a432d8aa1150e115c3418a6506962962341ccb3152a1b9452c465da442113c34b898e8cb709a43db865a8aab4e5c3a8806285b3155416c465b8cb618fc62b8c112b8e337232dc63f0c5730a49328d108c2b18fc68045df8c7e2c5a2ecc1e5247d17066ec854a8b331e142fd457b857a0b0c02480b68af31e142fc4019859e0062283c1e70efa4df2134c50704d1115e24a84568a0f1f1400444578932297a224d6790cb90a866ca82cf05520a5c33e9371094258ac04b421184224112145c8db098d0066150828b00321182207c2cf052e0104250962b081d0e2e00184570dbe1122145c38b05460a2a282c5af09be137405b44df8096011c2ec44dd80e201d4ab144d3857e5c1c94844c784ee0afa22dcbd9022231aa198c1330f1109a60048269066101e611388770a9501be03c806f058507ce0f98faf1f8208247e444179fba3f6410582091f6108b611688be87f309cc9e5924c87a335a498643bf8e5200ec385436795ba04445614331898e10bc004427fa7523892134c367001108662d7868c818f00b425080c6842f0b4430a41eba4c6595a0d7c37d0302594a0aac4330c5504f629e85311fc501862148330804704cc0f54009835e09a410b8023001211fc03086f30c6a3a2c0aa83d1027a23fc2bb85af28b90556030826904320022030c217004601841e895dd2bd9018613f821700120184ae8815484d3085c004939707f20ebc1ad809504d24e5c1d7809506b60b3c23f93d11e324554085917d230e1e2400087911af60efc85a43f980462a1c10b802303d23b8c1e8c12b068703b483f428183aa0a4213fc02303d1085e01187b703d318fc67241af80462a1a076c1e91779008e0d7802301da00249cb83af06b6025410b82698de61c8a10bc30f06b64e5c1d78095042e3e4c3944217a2660b7428a88b3230d06be01180090f6e03b40d785c72dbd06be07687b72dbe01840048023075e4e5c04a835b059e03b423f84ab0c424884930827f1dca529ca478719012e0144360854901722a3a011c009042e10ac01187910eea0cc207fc7510f2503ee1b5872a8047018400481af042e008c215949901fe04ac07d81d92ad9085e0d780090de6085c3a98a92842f0d0c076821722fa0d0c00480ed035e1bcc1408a930f0209a2140c009050206ba1a1c009035e57f414084292a020dac769893329590a06379842904e654041b5961b13160b12134c51500020e4416e8273042e43e48b986851eb6378210bc6412d4906be0d780ed001209a410b917d085619246b196c10e824554140810b231e16b49ab428188561e42134c009035e085c00481af08561d2c1368009035e03b421586490b5a1edc03096ed050210aca4c847f04e6540401184d72aa64c9c93c878f0256116401686df11464f0439f80c71b3e28ca0d7c009035e0db43b88268835f0d0c8be81af00c203b400496a5091a0f443c4879108d61cfc202841704ae361451743d18eda0f421b6c42925890d0e0d780ed0f6e5b7a0d7c00901da06bc3b8876d068645f413483d0868706bcafe80090f0a09b20d7c0ed001206bc771917d0f121d4c1e841af868600240d785af0bea141413441af868634fcafe800908fe01841b683f9085209cc05681af29e61b5a1fcc54d0a961c6438f94e5060e0144993436d86da00221e8c63f0e690d0e00480ed2bfa0d0c2d785f506db49e4a804343abfa28841c8842904e65404b6090f924f20cee8b9914b1d42456207fc47f04fe03fc0cf86d685030d24119d46d2ae904f61ad91331d120ebc39391710e021c1409e86e9067641fa101c5af0bea01fc9be415588fe510c25781552c8634bc99090851ef61164a458309018a1b7410141eb8eda07aa10cc22b0ea616bc82093d70c6a5bdc44f80070ba6) (q (ReplayFast.packedGroup 6 0xe7410e4205815e1074102470d86ee3e7237dc2672b250fb61f083ed03a2031a375cd51023e072c0e8806d0ad5196e20396328ad702bc1af815e873b063c0cf802c84bb561c653425b84b6097442d436386ee1c52022c045073a224a175c7b7010d05360ef82ea81772c5405d814d06c654c4375856a8cab190c067456b86c62b0c58b86450512033a1b1c7c92071053605d8b15029a0d8ca97414d961654c40a681090cb615ac32386fb0caa2ab455e86e507463bf4a9c8ad70e8e2b7a37dcaab15760e8ca9c81b10ef91956ab38a17074654e437d414daa620534375856b8caa15ac58b46558cb62ac47058809106a2b745668425144502ee58a865501761c3457e479b894a0a5420f808f2c691c3658587a90f5e1e6c24787b1059e288c5618af102a22ac406b8d5f1b6e101c36f870d15cd1ec601c8ac28f5f191c3cd47a9aa921e6c375c64715851a463488dc70e191b4e378872a817702ec57e439588ee305a05dcb150caa02ec56e836b0f86592451140bb962a19543e183710b56040444c86df0dee02ec247846b2cd2237447488eb10de1e9c25b8757080a1e4205dc3710b56040437586f111321f0cab887a9017610a4a8089331da502ee58b86eb0de21e541ca80bb26de025c226955715ce2c443a386d28f53107c04787908d2327e41fc86df080a20a21fcc273249a0fe46e589a28cab2c54348865516151e9622382d5253d195657e8acd0caa575c3d29265144e123c6a747a586a2288a3cfd6812dfd195632a8b0a8ddb1bb42854655959a552432a879b1c0a191c55446558b5618cc32a479babae2c5a348cb0b0d222b721cac7bd0e060e52348cacd0b0a2bf20c9c3fb0325166e245840706fa166c348478d8696101c1be828c8efb2b2cb008ace8ef70d7c6b04779a3e6481c2998ff48ddb22ec374c6b926fe0d02369cafd15622bc46b88b108cb7196c06c80d71555196e50a80db14310096238802483471db40d145cb885209ec1bb8eac8b470024032863d1a1915be31e80650012172a260d56b0d3d12ce206846509650ef60df81bd17610c9e24084c10dda21640a2865a81a70f2c1eb811701a60ef403b844501de05140929572834b1d1caf34193890603d41b88327034a08f40c983e10dd1156e0df826489ab07bc8694065801213542ad80650ade1edc2b9879b1af218f42d1846b1c7212e4601834b189515be43388df0c7a1b4a032c56f09aa00243bc87b70f3601943a44779801215ca35ac50d019d15ce31e857280cb120c07a80648adf15bc004863d0d691dde38180628adf002426a855b0c7a15ba3b9c48b20ad15be06783710f6e15cc070879b0de21cac34f85910ade192c3088cfc8adf2284453880511be21bcaa28e390e7e2a4c2b74763895e5184a2147358f6e35e49e9455b8e6a04c43aa41398ab604e239ac63d00123384004873509aa1eecad846b5984a38145bb4065a6d2510c47c8065047910d635a8467086a4ccc1a88c068ec3157c661446788ce11945fd432781ea120c80081fb047a0f2c30f819308b20c9a26ac00908f318fc23c4039883e0d8414a80370072358426a959e8ebf1a3c01c82548eab00243a4c63d019d1d0631e83f68e6b18f454e441986c61062393c2a926e11ba6126829f02bd1b4e94c8c24893f0d9424f46c78c7a338234bcf8f01291436303917c88f318f469343b990ca143444a400980120eb423c83b88c5717cc3c4459786c21c8a107c409041d11e6374863f0e6a09a423c862b0e6a1cb20f3c1e71e4511e639a80090da61a5c22d84790d8e165c7028a348d8f165c36346978e6a1b4c004872708f21d0431f86968e8309a423c8c0a8e7309e416246978d2e2a2a393c73504d218fc39347358da655240044727985238145bd47158b5202cc0b4470b86c21c1489f46fb810606c480546e9875a002236eca2901b628f208ec7050e51046608c811d0059006600280188daf097c66f46d380120eb40a046038c822e3a179c4750dca384c06d880310123bf442d883505e510e640595ee801310e4004863f0512344221cc6030da610e4004863f0b2e2a847028a3505ea0782369c4390b2e180c363c26914b11a5e06c83a48873180c13480090d8e2994144863f0d2e10e45f846c78c7e180c00482890e5a09a4ae38c288d83036459146ada2ca1c7c8be4697a5322fc2345c57d0e491a0e58b86158c223402301cd750011170e06b80d91665116e2e18a868783116c55040c788b2031a0e4c40d0391008e1d88022835f11bc0d743b387820eca264c4a509910b3621382cc8b070d842c144d786d6135a2a0c60312190fde13480ce87631edc1fb42fd8a820bf212ac2cf04a90e2e098838a863f11dc647430b880e0c7a178c46705e10b962348d84847f12ac6b640358916123c5364009801205ac17280098012164c11f80350b26100c30a423f861608fc320867b0eda1edc3c48791259e1cfc2028257176908fe11f82e4871f1a2c550423f8012165c185823f04d229942c28a58847f0024185838f07f657f411f83b108061ab21d8c69715b90e3e36084030596100c1c783b110ce38e431f8683055e330a360c4030bbd1a0e5bd8c431939115e205868286170c2c1da40ab8f6e0be41fb86ff0045002631f8457001202aa283c2ab060d115e32080091736115c004848b15861edc96782f907ee) (ReplayFast.packedGroup 6 0x19424e80a1020e0e440328361085205b49d4811c82db0e44032849d015a1884067859d0a2a0d8421485c71af2133c9a9810302da0a64b0c82ab06721c94040874d0b720f3c46b9423078e3d220b6c39100ca127405680a10b3a133c090883d0b8e4d4c31080cf0a2a0d8421480391af20c3c15e827b02da1e3c1cb826b07860f1e31f8246878745cc8ac91110b1245e20b6c005072201946bc84ab04561d343c083c3078e025400086d50d421b0c17e816d07be45cc812865f229512762ce849d06c210a416196190a991276274862087bf091c2ff86070eba2bca0f1c35f03c5079608f84ab049607940ef849d01ce0f7a26ec0a50e7110f62768790884709e446a43af895608ac16783af08fe1a5c82e41e383c6108a08ec59d023a020496644238826567a0f1c2950ef6078c20981dd05aa00b413c8423134505ce22a817287bf0b54a0643bd8cce198c3bf436786ce288a032c63d00c90c660f783bd21b1091618c85a31c0a2b420d4c34d26b10196add832f035209140678ce109ba01941ef84cd08790f7e0328d9907bd01960328b1289bb06a41228d0c887b2ddc6ab8c248633168c586424580be190421e409d8cd602720d4c64100be2f5402f832f048a1d4c44f818309ba0c640bc81a9177a187429544dd88fe0fdc71b80f906e211642d284dd02d11876433880524222c9a122c05f048a0cba21ec60d0cf509165de8245087a19ec2d293970f6e0ec404087c0887b09a4306863f087918363db876d07620be437f85550f1114ae3538b8e848b252c31c84810a565264215819b048a03ac07e866b044601d42fd876d0cf514ae2958bd30c1a2b0a295c67b0f6e45f21bcc7b706f110f65278b2b242a2e4a212c0b107fa49e4386437988560ec453482f90dfe1552197c05f0c822e6a17ad369039612bc84294430f2a08ac17a87bb258210c48ae813b0db218ec96f4195a6d2510c08b81150146072c257908507d61694073816906f210f202cc5a500b10586069832f032a092c7768160855f08ac330848303e248ac76d8679047a1184157816e81af035c06a8bf486770cec87c43a39a5e5bfa131c2bd00665a2202fc05f04c63204217826300be56fc640426384c61094131805f07463b7457e80ef0b450e8e39a826380be18fc1d18ce4848f181c2ff8b1c8133181c30282631611016607b8e4b00b2011c02a81690a56233202fc05f0132091c91585df91b61c3221ec7b708220cd62428334880316a420043ed887a37ac330818d0c3a0fb22e5c8a9017116eea39868a8823169407c95e285df046c08b951501120bbc1f04099813210442d18ae68823091c077805e848f02641234401816215320cbc64318e1026604c805f032e10421efcc250b0a343204cc05f032e02621cec59f04c5065eac880e10f6e172c6ae41938c7a2c4a09bc1dd23e103be2d280e10f6e1bbc3e04099826e017c0c980ef0c7e2dec215819701ca03c408a8221044a02641ce419786d20fe20c9c13700be18fc0cb83df0b46064c55c43dfa4322dea0cbc1370916017c1188371085209cc34883f91da6113c9e589a301e2053c125875325a5060e2d9819727ad04de02f818307be03be91c95b901de038c09b43df87be1acc31f8b7b1aae34421efc6b300be060c3538867100a18fc5bd96cf01921694af1418380be060c240969f0b462b342d1863f0b0a2c3a0c1c18305950e0e214837704f656f20c1c1830b462b346ab8b0a83071acc2ef863f0c7a122c1a585e5030605e469383191a450c7e9b481cb2886394c3ca822b0c720f7c72380c50c5a16ec157c66701c1017e18f805f18761d04532842b07061d2415784012dda18fc5f88977168d0c7e3a0831f14e60c7c02f842b07061cb218fc31f048e1fbe2018748863f017c18f842588560e0e07087b701fd0c7e02f863f063e0e0c200874887070d3c245846b0506219c402883307062cec0e28c20870757bc2128b72863f18fca3d8b7b242a30a218cc7531f45017e18c86490c7a57f402f43198e6a0c6431f8cc286331cd418c85df0c7a0fdc31f8c290c9238e431e805f10ce201420585a309120e0c3f78a3b1b062a9431a831e8fdf57bc5bd47ed8c22354a1c1c6490c7a017c0d4840b1a461834214913a86331cd4123431383760e0c1248319062656b23f5c5a50de61f023f4d363009a011c0af433584561e54257810d1aba510c19a936887c7169407b8164843b02bc0e9821d031a06641f147e78f6e1dbc965878b0dfe1c0c09947e58f6e1f8638387288fbf169407b95e28fbb16a42a747cd844e34dc3c942e1877220a417096e287fb16a42a64329906e0ca20e6c1cd07f91c6e21082228e231b7c4614441865e1102313c13d0f990b6e16d848508c10cd619a86268a571c4438d810c827b14ac09e87788a5714ac29b85391fcd1f5e8ba8fcd040e42ba3ead0ab213208047d747d19fea47f42928fea8f9b3f947f9471580aa13da010d6950042426c1008fb08d6f1adc0314177802206b209bc1150c36093c126844d02360f8409b8176882b57ec0e983cb082a1c523e5c5a902cd1f26429888c8f830ddc39547b18592216a278c0e709e11e6e057922c8d0316bc400458b8f36018a2c4c6811b4115ae0e881cb01ce15aa278c5890b1613c42a9802c8f5f191caf947a985922e023bec40d249212ca38ac117015e))))) (q (q (q (ReplayFast.packedGroup 6 0xa4593429f81621f2a14dc02903af01945d441cd8d16564a051c42103ae12940e6802c8053028c01480e10f6e10cca6d4291941e4a020f1c1d32609028e31f86b301460a4431e80cf00520e3c22e81e316f603541d28d10852300a431e80a3019e0a3631a822b03aa08162d785f726fa0a6c3cc85510bd9078e0518aa0832f129c127413b8522064411040a3832e4da4a218117022a028c2579085005210cc09d4197851a078c0cb802901120fc41028cb7180638145aa428d851a55240f18197053e0b841768cb505de57045fe42ef80be5704370819518810bb60cb81e32a920a3414f805f2dda0bb47028c0085db11c46228bff05920d2c1dc885b0bca0e6caba42e1980e381465d428d83c600a41f8829f0c862d620f1c0290112065c31e954900be0fc45bb863f1866346c1af8c74832b0b241794089abf2046c08b808903aa0a940ca41978052081431e8197197e0a3401481e300be18f40cb95c1184a166c670428d8052065c31e81e318cd065e0ca859f032d09ee0588260843b101c1704197abee57e422682ee832b16bc18b40298052394c3a48029245655242ef403587d6011418f4029832a0ebc02f80350052065c10e80cf1baa57f465e8c2319be31941be8407069a0a3210ec643032f00d46914195806a00a454d40358c7e00d2022d66d140e072c1958114806b00a401a8045032a37547078cdd15163044ae38c56832b00a43a4404580520194233863d019e57dc70795fd090e017c02296d906b212e2022c4b114da2974b398a80806b00a401a863908f257e4afb8e0f2c86110c12180fd08660e4a014c0290c7e57046724029806a011461181952a92017c1f58029032e331463683971a25065e0ca954900be0fac0cb8cbd080e190c1ff8d16808b00d40148045184a190c6144045806a0654aa4805f0052011410e827b197d0876aa4802918cd01160ca954900be0fac2ff821d06960b2413d8cb5008a0ffa10ed5490c8631aa0cac421043900d60ca84030069079e6bc805e832b06543a4403585da37540f380350666348c19d8cde85db079c01a83b3076e017c1998cef1a46308c06a8c6509320b241a684310f8a0bb48a243b7876600d432c8cde8767079c01a83331a460cee2c78c22866700d40ca8a9a83cf2dd401ac195006a18fc3a48dd519c900d6165819503ce18fc02f94c1100a219c0c48469006a0a0c6354035896200d452e85e483cf0b2c0ca83330c7a079c0674333867658942478065066625dc5fb433b80ca0cec40288670ec2019464e433ba98229e4af78bfa85eb57ec09081d3097e48b20cac33b1e2a0ecc17a833b19be3cfc02f922b032a0edc6118d571a150ede5f58c49076e31820cac06503290ece5ba82f586763cfc02f96250676510c08b9369022a028c7298f3f00ca065417a433b853e0cecaa483c32b820f1c66f805f1a460ecc2038cbc876757dc22681d52bf232440bc95c30766087a1e3c05f19be0f1c6968cc518561e3463643c78c86348a1e1c33b16e90ede244840715210cee1d7805f2c4a0cea1d9c0a307c10ceeae0833b2bfa18f45bb433b875e0cec02f43af9c1e11e21afc2c909220bca17ad22b0c920d7c17a8b5c86bf017c1af8b3316a22cfc1cbc40707fd0d7e02f8b3d166209ec5a7433b96660cec1acce2d10cd0cee2368b5d167e2d441a5840725d90cce0328a72864f1084aec429f83a61e6a14cc0e702bd0a5e2ff889284f70d2cb3942459bb2564a0f1cd51023e15aa0c7c557290101961c8818f00c9060e1b094190e160d6404a81830682113415583c8831f19040c7867b031e0eb42b941ab8c7a0eb4067419f8d822c945c641938dfa1c8a0c7c4ab000a10ac0c9818f0442072c054811502060b54a0c8361067a060c155874d079d063e0c7819f042a0a420c9c005095610ac1158227044a067c08a82d507660d84162418386c215720b9c1ef21b10016002816d8b4600240c9413f8b3a2c2208ec2470a050016320800481bf1c1c3db859680671ab489340058c7e00141c8806517b212b438387b714361ffc3b580810b2d00161c88065006605b408e8357075e002411580df08fe0b3c3a984ab02e604840918005076e0c0c0c18dc5027d060e99088f9049d00160918121000a371442c400588fe0b3c7c18d4d000905ce21480090456037c3a98172800b11fc16784ab045605cc0908123020620bc8f880052ac105ce255824b02e638c20b6c033023a37a4122411d88520e4403280330ea606ac08e8183020504761c884cf00c900ce1c8806500660d7c13d40338722019413d83af1af2047c0198009095605b4828833d0e0a047421481e3052e1e3ca5f8387064e091631e824482db0e44032827b023e00cc00484ab08aa111c21481e30e1604741e6816d04960c9c14f8297058505b61c8806504f610a408f870b023a115422383cd09ba05b2122c5a30012091455a427b80661d5213cc299058500ce1c88065095654dc019416da5a6354208ec3650ea21d341ac809520a1041e29192008067041c1c8806506c210a408e8033019e1bb40b68423016e0074038829082db0d8421480391af20e443a8874d012a4c242bd80b705320aac47c804b0efe17a419d403386c210a425593970c424884019842306720ccc14c8555010252ea08ec39100ca0d8421482c504f218843a441078722) (ReplayFast.packedGroup 6 0x56446bc88db02a9007e00f803f011202c431e87b70fd6005c58984d105f22ac457886ff2c4a08740118ace807f1edc01f81ab06cd00fe01482690ae5007e1cb816b072e1edc1a182d700522bf200bc03f0162016400f80170ae5007e00f825f007e02c402c814a803f00fc058863d011205c400f803f011202c402c87b703ae1fac07b8ac5075e0c5c55e40f7803e00fc04480b100b218f43db83910b4a18e407b848d16261db4268834515e2110c2038e651d6a159494786df111505c600b8b12807f1fbc3db8171003e1d0432081e10366098401f80cf0a1a0e6a0d9c02905362b0493283ae82e30e443a4876d04d20e9401486390f6e0d14221889d09764cfc0d981710bf10ace3228bd2803f007c05882af0566005e3b682290f2a16bc78685f50aa2154c101801700ee1ae4b548e648677121c19d42b3872e007c36b816a855f0e5c363401f84521e541d987490eda007c1d282af1e1a59042a993c105661762157c3b3072e0abc66f825f15f90abe25783910f2a00a41ae82ae868704ac1a143b3872e0ed21a1c343150d0ebe0148aba874b00241348028873700a4561436786ce144a1cbc7bf2cb10e3e206886f0fb6565425941b7965e3022089c42f0f261e449d4874f022602540db42618b3a0984272847b0a8e01d407e92d10dc65552111c7930f22561475689c9266234dc1114373abde5304617436986fa0da21b8d5092c7907c61158483210a19840f8844886d30b2421c435f885a1cd20acc35b24c1020621995df05ae286c38387090b2e160c1b08765010249f43f285ad016a05621acc42128750d5636c862c869b19acae2802c83d711b40f5433b8c822afc5cb8b89177e2ec41648244866f13ac7aa42dba54a3ee403d824a85271c0c39441eb8e8e1b940f5426f8ed655320e7c08916210586b4f84431c9603dc0b041cd9ec20fd416d41cb86ca047c1f1416b81122bf2097c7b70da60382058c16d01135704320808906d200a2044c0b1011103963a285e6816300a437582d70281022601480890f6e1fac01484cd01120bac212808905d600a40368bbd005201b43db80e508d204bc45088a70162237c4378ba51746507c1f393330e7e22a4202870d14d249ec155826e825f15cc0b58bc7007e073c5e940b1914e21bc2af8b95091604ba044c029082202c404481e882bb1b8462b8491195d022621281412dda00a40ae80e5011204bc31f8d011a22073c6914089811211e2058c1cb01620ff43ee870d2b2649ec0ed877510ae53942ea871a83971d2c23c412f88de2284b0f88a681e305e4a1940e58c8203c401480e507da35d45de40f180520394241969f251603d411e8371015e05a42d490c71b320fb432081410f6e45540788ba7174a13645d540f1805203941f680f525160dc405781690b5219040a087b7010e03c45e48671176503c601480e501ea120c11e8179066e00a4072864107da4a2c5e940e580520dc407287b7052602c43ee829f0b521534818869f007605a403d870328a23da4085833080db0dc4070944326d2046c08b86f10396045403686be81cb00a41b881cd052602c43ee829f0b520ff40b4807b01f203c4072806d025e072c10f819109f63da4331866526a10736014837105260a7c2d484cd03990a4e0148371015e1c3426b8433052610449bf84f701722d9219bc60b11250cbe31a84f0864f119432d42ed88ca0bb218fc6410f5d0bbe320953c854b0cbc61e400583ee0012150c1f70add0a6e0fb85a2852f0cdc207424588e21a3210dc48305410576375805e82b3170416240edabc60564b5b4029885a00a2071c4050f7e0dca035c189052d00a6014806b181500a603580ed00520a94071845b074a190406c8a4481c701ac076815d0436038c66f82a500d6019494c86e511ca217419d824519a5086e03580290c7a19045e0406b8c820c7c320806b054a0bbc014829b04361a9c2af834d03b61dd41939265147d0d369328a4280d7190403582e0839f164c357406b80ca00a417782a502ba2ea40e781db03b2051494c858511d221bc2af806b17290c3618692988677164c26c8562867319acb3b42a581da00a40b540e3833a39649e1805101c61bd433582a485df1904014863d17a90bb624496f281db0bbc605833b05de057401482ed06aa0ce40328cdf177a320423a87b705d64fecac683451956314407688dd090e0d343d442ed85da1d2219dc02905de57b219cc2ef05da2a1a199c645019d0bbe17780290c050bbe320802905da0bbc19c83330f6e15cc17c86ff00462f4a19cc35100ca2ea43a384512aea5af45da848b17b2565c5cd42ef8052292a176c7df02b90736386833903990b86057967683af1edc2d283650fc107361bb81cd2bc5057601483b50c820b8419d802905de0d640eb8b8f12ee12240ae8bb483af0bb40eb4359805201945208a3d2c4a29340ae8a43043b122410e42e18c820b8219dc029076a00a43018641059600a419d858f17b10cee01482ef14950cae05a826085df19040148bbd0c820cec0148b2705de00a45cd8d57171d0bbe177832a86774fec19d42ef85de0cec13d8029007e15ca19dc641066700a433d432b80522f3218fc029171d091605882450fb90bbe32082ee843b11a41be821c862f0d6435342f3891617242688b9485df00a40eb802905c20bb6b128bd285c3)) (q (ReplayFast.packedGroup 6 0x11600b80cf008a050408595f7089e57e4b218483072612841b5830882d731a464d8d212ce633020a0c6610256085c033c433002e033c3358669097a0892022c017019e173c0958017019e198410b866b0bf61be4af884830976011403a8066818f001453b8a7f03822a8a033c661002e033c10b8338808b06640c680c6804f3c240314017802e0114adc947b00ce10ac013819b0902089c9b9818280cf10ac1c38e4c802f0114adc900101d2005a022c0450fea009c2f187c300ce05040b0c3610866584cac293a90879050603380450f86009c2108361052a5614b094067808a009c2c18066827f12243f94045800a326c013864f000a04fc00f802702c2050402286450c864fec5f14141800a05ac322816d0282190c68e4141800a05043218c3482db35e4032416b800a0d7416b86450c862f8a0a0c0052c6e05020b0c005004e190c0408aa6827f009c0b081f5027d0586013801f00520584002811324ca343a0b0c4a50452120c16785bf0275052e00288e910de0bec61340b1800a02c4433414186a21b9406c82f1253102063db8080827f18e421083610b0636c414a961501fa0af413184bf1bb24ae4062858c82771cf414a8155012900d63e39658804f304c0028035017a009c014411d800a009a05ec005193500d6609800518d2190c00280351a5102260028d20806b001401480bd01120e443ca803524564da4a2184af1aee1edc0dc810f292e1bdc6ae95db0eae07c46908005069e122c3a38113059237bc0d487c91971044e0028c2681f3001465c95c7180902f60028089017a338a058c8df2ce102660028cc081271454049408998261914032c00517ad01761b584e6807f00140888c68807b00146344029800a2a7a011c0051a51007e0028ce2802f10ac13982cd06d6554c41e400982060cf2002c0650c7e005c64e801f001200a4058800506ca16940118635073a00f401f86111c8a060463c880d299a23a439f8d910dbe01742d786470bb6175c02a81e5267a2eea02ec63d19f900fe3238089007e007a01ec029016200140048023073a005c30a81cc80470014b1280090046184467d8023000a00f463c8e45101a23a46c886df003e00a4b12836519be1f1434f403d800a008c722880d11d2364436f80090052589400f8365007a02c404480170d7a03e434f91170f8a33ac320821d055e3ed4664403d8c7a022400b8649163204747228d0318f2203411788e90f8a1302011c0052c4a073c01440058052008c002801f2a920bda014c63f02d6002400b816d0046589401480cf04d20e843414029802e181c3028247027e0262004c009003e005caa48140801318fc014816b002e00f402e863d019e00242d783a10c6a0e54450864b0d96078202ec16b000a007c00b8ab9054218f406787c5022500f6014805d02d6005c23881ab0c7a0fdc067814b001216bc366803d0c6a0e544be886703662b5202ec05d0832007a02ec63f00b901ae239813a80bb01740b5863d019e57f4320817080bb001400b8a3b16c61d0459d816106a257f431e805c807b005c513837b1501008e0028022805318fc0148017039605ac31e803d101a23a434481e6805318fc00f8017039607a4014806b0c8200e45ee41e98396005c31e803d101a23a417981e7802e1b220e5c005002e2dfc12f863d00522ae20d5c005002e0b2a0b0c01707c9052e00b81e8807b0fdc01480171c8a0dcc51340058c7e00f40b0800503cd00f631f801f002e0584150814b0546072c14d81f503561194114863d019e16bc13080072c1e3c340d9855110ce09c446f8203007a551214dc1610c7e0a6a179c25f1a450abe00b825f17b90a8e09092b8836720b40028017086a2a020d5c63f0356232400f41618c7e06ca00cc2cf094a16fc04a835b059e12942df81590546006404b8304807f5524561401f8c7e007a014c02901120fda00fc03f0c7e007a01ec73f007903e607c836280bf11040b0401f8296017c00b81b30542097c00f8131055e18f40678269004639141d0880511420bca157c14b073e007c0a5805f002e06cc15082af03561dcc436888904c20bce3f68d0083c3005c396401f85e6007c0a5805f0366097c00b82a103ee0e4469186350c7a008c0c094cd0e7e0784340970285e7007c0a5805f0366005c0d5848b18860b2a00fc2af002e06cc150814b0c7a007c2208d26855f052c02f81b30537097c134c0171a4506ce0d9816b811205aa0f3c0171939078600b8d26839b02240d9c017162d06ae00b8ce482e3005c5278ac9175e0a84722825f0c7a20145ee8be111420e843f68bca82d71d04014414b8c7e190400b8bd881ef1194141403f802e31aa011c01716f5007e550801780ca005c0f380170c822ea200bc7b7003e0a6c00b81d7075a1ad200bc01f05361edc0fb801707220e5c3ca8023045612bc6bb84032b221cd46ae93690dfe1fac0e640238046007c01f863d0c82310c24482f2807f007c12f87b7002e008c14d863d007e1fac5bb84d101562d4c5a0859b166900fe00b80cf01562dd2011c7b7003e0a6c0fb83970046075c1d68d792b2e0c640674023803e0a6c3db81f7072e008c3f582af08060d1426880ab0675008e3db801f03ee0e5c39a8342803f007c00b839700461edc20195910e6a02c431e87eb16022ad457a821d15a1008e00f802901c2) (q (ReplayFast.packedGroup 6 0x30e5b28bc7279e2a3c67986b119621ef49d1880518b6219c1a780c30c8a0bb405d80cf06f23222010c1b90041116e27b970d09e911661ae87b70c8e046203cc0792dca089214ad6131b2a4ea43a7809701210a3e1ea830f0a2a0a5481390190d520a3c91288af2a0a4f1c80b8dd9203d1146235847503c1112608e802888831104110846903951106232846f03a10c9e19392470abd10f6158911e887300fc03244358262489c7b6912481b304c406c44318c8a0a6a216c11d0179025636980950e51109e1a88112883308841a8826888230c241a881e8881f042480d80d98b8603640f2411f8b5202cc1b181670e521cac08f811b0afa134a0a2c12d049a077c0a2865d02be0294046412d823604b21b8c37108c106be93681ae84db10a41bb95011da609b449987ac873b0f341344389a1320d361ce80bc858f124c42d82c72b490c8609283890059098e08e85c504410736374850e820f103c208810708323fb20e0c2692532098a06cc0d9069a036c0e040d981b203540e6405580aa0c820dbc5c3036e03545ad40558db60154b7a442590fa194a211c40b081a0c621e2c3c5033a12640cc43c5891e122c08c435986b20f14178431f86f6310a152c2a5069e08820d5c271069e06aa18bc273060a3514788845885ff0c5c18f423588d2265c11a826303120bfa18bc997062d05360a6824c883310442908ff88823103c08385370a3e3fba083c53b0a72041a207c7d123fa14f429391fe87ff1b0cb1a806283fb082c86941f98faa07f40fc820721a507f67e481fd1f650ff61c2819d092e0a6a1fbc48f135a0b921f7c31306150fb61bd81a918860a921f5c15728850f9e088864305c10f96214879087c734fc1f040a7a8c6029a1efc15320bd0f361e68112879f54d40d843cd8f8654d4599839103ee06c4611818121564d2c3078c14878f16ac529430b83760c2a1e2c3350bde0a921e1c881017904ee09d876909910ede04c819b081202f21dac37705850ece34a872a875f11acac043a59bba0b0a1d0c7650e9a1e2a0a8c2fb13820a82094c48302a2485c25d869d01d21594094824c800b00149f3425d800a09721cec00516f902ee00280ba873700149554397800a59ea1c9c005199d0e1e002966a870b001496a437b800a43721b9c00519950d9e0028ac686cb0014569435d800a2e7a1acc00515c10d5e0028d0e869b001454c4343800a184a19dc0050c310ce60028d2a866b0014626431f800a2d5a18cc00518f90c5e0028cb88613001465642ff800a345217dc00517b50be60028b1a85ef001466342f3800a33a2178c00518dd0b860028c3085a3001469242cd800a2f7a165c0051a310aee0028cec855f001459442a3800a2eda150c00517590a6e0028bc2853300145814271800a336a134c00517f1098e0028c9284bf00145754247800a3282120c005194908860028c82843b001457b4217800a2c820f8c005156d07a60028c0483cf00145c841e5800a307a0f0c005181d076e0028c2c83a300145b041cf800a2e120e6c00516e1072e0028b4c8383001451c41b3800a27ea0d5c00518c506a60028b4483430014639419d800a31520cdc005162906660028cf0832300145f1418d800a347208cc00518ed04460028c348187102c0dd848d069e0444061410588523b4a02bc011003a015c0fd400386ae000c39e84a51b2a1c042c580bf8de25932001c0030ebe107c07a835704aa01bc98e400384aa0d5c14a800305fe0aec05f814f2c2d006624796e28007095405f83570e7a0b3c2528003060a01040278095020a58ac08c40038dbe1bc40018018830718cc91c80ea82e31e5c3cc806282db00141f38b4c8297110ca43407580ea144204ec44f05a20fba022c131008a005c21382cd0336033c1c295b90cc203a404e84a080db01b4aac80052a8105063db835880db05043db806d06690506aac8141017a02bcac9870d24f60ff4a6980b9000a2da4b128d048283052caac8377028105ae0028b788283050418f816a8283279c0d0819105c202bc0a081d107c20a620b5c00517a21694076414baab2052c2ac8377028300144f3819103420f84431829f028234220a5c31f00c9050605782e12b263ee42e540ed93ce03b4170407b80f6514209ec5e90bd6000207ec005153e03ae609800519c6304c07587b7002e033c07584332bbd03ae0228017019e03ac707806708ba57f40a040eb808a005c067816b033a4b1c2d782412bb639640a59237088a0144075813d069a19ac03a80fd0f0617ea0b5c00502d62e445f18bad17b60d443a396bc82970014671846b0e7e05b40a5879c82db00145c8926517a105ae0a58147800a59c464d413dacda087ca1380eb0cd503f631b819d0b5e576c26f86f50cd208840ec80fc821715dca7640c78d46500a051c627027a028c3bc852f23ed028e29d8dcc80cf019c0028146813f001467f4067800a2a2452d834b14d5011600b80cf008a10c4334903d078a3754336802d0256085a022cc13002e033c02286610906027c08588ff01d2019a04fc433002e033c022866101460b3c24182410cd2027c07481fb047a1be40bc8215018e0d6c47f965121021c6413f40c7800a29dc5448a7f080e031a04fc66b005a027c2fd82250a12143a051c66109061dd40ed80a30df203a41214045886601120a0c00502d5) (ReplayFast.packedGroup 6 0x20212ec03f006e094e4aa8064802f005c067413b8afe04ea11ac57d057d0306060846684630b0c1628ddd29a602e20eac0510aee4c820d4d06f027b0d9c83a4037806e02d405481a9027a084ca0d83f9062213d20d5c4f507f106a609e803703aa02d43e183f6806f10cc09e803706921f0c3188224818b18bc2d79563018a18b209ec3492ab600dc0988067086604f4ac8836f01c104f609e818d869e007a09ec037078a04c4033811d054a01140ce81a902325894178813d0356357c1c389010ca904f61468862806f00dc25595f70ace48ac1a480a92bae1f0c2198279282504860b5813108920bd42368131089235e417a81151bce006443380d9100a497426b8643046a11140679515050104561c981cf031a09746af406b895607541298463288a0c542db8102806f12ac910843305ea383c0988349019e35e42558121006e0b3c26b8231022a0894035813d016a0ef41fa403788660d24aad82f5026211240758e0f019e35e4208848502c2106401b80010f1e1d7439f81cf280e044201bc43305ea35e470784ab077a1e041a98037288a089403580b505b60fd627c83f8806f048421984ab045604541fa929b006d11b605e8099080e007a233c56d0aad1196331850e88bb506c45d816688af3f0489d82012195108e3c9879108461ca222ac1111c0a0632212c7010e0a0cc2211c7330d6d0d569b4810d1aba510c0ba835488430d3489144138df2194a1fcc3f922b645cc190914c880745f48aa83a1230d0fe61fc834d0742451a1fcd159065a452a1fbc5950ca50fbe2fb85990c36194a1e3c62f2c5d0eee8da91bb064246fa1dad1b3069a46c21d8d54900c90eb628a84e0868714541a1433b8a2a0cea01ac53300690e9629a8034874314c401a43958a5a00d21c7c60900690e36300803486cf14a401a435b8a4e00d21a6c52500690d162908034866b147401a432d8a3600d2190c51900690c7e28b8034862f14f401a43138a7600d2185c53700690bee232838e84634a8411842f9894e0c8204ac35b0129098e4cb826285771edc1d04297878e078202bc48300ad0a0e16787a4814f53b4053426f81660ed20d1c4b100d903f625880fc80bf361c02f40bf86d602fa075c13101d505de3db826e82bb5bb40ae41758be205d20a3c491062504e6241829681571cdc09c401d803a05da01fc03f03461ee43b68653084a1be403f934b247d00fe0558403028e0aec3b68001050600a430683b10f6e4fec1758345025610e4221821d007e15949479291096a418a01fc2f90976418431c80bb007e0a840c382fa843b0a8c058821c85f306c40c4906085130a841b38c43055d080e110830905e621ec0e84147875a051a0f4c5ef0111060e2118182828f0aec2688403028e0d9c30682a1050607a43b682a3063e17bc15782fb0c6e4df4101928f099509a607f8098828f07a4141860d0f6e0bac05587eb0176108cb5a886711be051a0f4c289003e100c306803d05760be413481e706ca03fc26881e885f30aec01e846b05f2100c002860d0156066c05e837d06960c2c17d8747030e1df217cc4d101310aee21987b72bbd0a0e144801e84e3183c01a42658ece16d209ec13d1c45022e045803481f303e419a41f1826202ec99b804526410796138835103c904ee09d95030e51035e06b81f0805b029404d802c83e7089c0f980ba84bf0eeca884249843e06ea051c0a30a9e00d211bd41b074908c693d93e3067907b6a28872483c711541c68586835f06bcb33826483070874203825e820f1534083803482ab0aec3218198827715244f08034817302e401a410189b200d207fc37d091a103423283ee80df01bcafa40c5818a173207bc63508ee201446f8395046e36443118710818706c485a409fa62e58e2039c2b50f9900d60398035013d01ce669809f00e60a0c08080f70f72030c070813b085203fa09dc09f00e60a0c08080f701863224039809f0f7235743ab828312d6033c09d810102aa02ec5b280f70d6248cc2ad8cb082ab027c3dc86b10f2a03dc2588183018608ac2578d5d01c2093c46d87650ec6078c23081550909060e04f87b901ee10ac07f80e1018504ee04f93cf00e5040603987f5013d03de04f95d700e734041418a8f00e6305404f9265042633ca039c07316ca304c04f407381ee0d34141809f020204ec1b5823108fe10a4a808ed307f201cc06493171b6e1b7c18b413b8276321a094c41303d903de094834d0962027c141818316ca123c1968cb1084211941c887c307ee549c43384b901ee0d24124813b05f10926124809e865b123cb128283013e101c321855f1abe033c433832d042633d2080c5a10de60dac08041298252191c5e34129850619541c88283091e027c22b845d16ca18cc094445d988658945834457813e123c0d38b651886084c05d434d951e0a0eaac809e827711a450e880510ce123c844828302620d346588457188602ec915813b0c8e2e6209dc64702762e2a22bcc3900062fca1a6c6430c8e115c2af80cf174a02ec7078c3885f3000c62c42498b421bcc08041f1945a170c5a540d781ae29420cfc19f0dba29220ddc1f9017506261a681f104be062417c40b1885a1234098864520ae02c406780ab12a900fe08e80bd007e123409883790966191443280cf101e255412484d1037602621bcc34f0079)))) (q (q (ReplayFast.packedGroup 6 0x19fc76788b124ea008476d8067085900862ce85a9262e002416784ab009a1a940ea802f075a4482001c59d006202ec005836b0012169c2d48021004e44cc389871902960c1c0d6800302b201bc154911e804f00c4010800b00120dac89981fb0e3218dc0a58693267e093a010c59d006202ec005836b0012169c2d480210a8a150c05680a100ee1c4c01390bb0412471a03bc0bf06d601dc25380790e320c1c15582b705f20b6404783fe80f3474485d91c723aa031c8db407780ee021405d836b00521644037807901020ac415b8307003e1c643ec810f0421020685b91a9234e468c06391ac80ef02ec1b584ab000601bc013843d02b1009e1b5870f0e260c1c15b91ae80430dac2ce8031017601dc2d38099017a17bc00f808906d6002401080bf06d600241f9843f0eae0a1c15f8267064e1cfc3c496db0bba1c4c38c853f0d86009c2d88445262101e60ce83ed06b2120c7c540778012107c20b40459aba1c4c7a24031806201dc21980b506d60b0ca39859d0b4e16a40148045001600246bb807914aa0574119801e80f3048400f4077816a002c20e81d30449009e04b802680630dac00480310e2644ca026c4ab251900c62d385a9005202d4022800b06d6167421a95f9262e10ccb2384d724f6027411f807880170dac00485a90b4e00a42ce804d0892002c01881f7008a02d48929129288e4c5c45a845309ae4a9c89381b50b7a0cea018c25508920b3c1b580bb00de44cc88f87130e320d1c1a084430e4d002e2d485a7089200241b5804d0b3a4bec005807722661c4c39e400b8b525a041b580090b4e00a42ce81f7016a07c47df901b226644a4018800b0e261c64049912d22561f8c351867f116e3b3a03bc0bb2b0601bc89990c9223e0e6c2cc854300ed0056167836b0246017400a868f09ae052438781ae80ef02ecac18fbf21920804893405d859e12ac0818d952c56017404b867280df060c1848409044101360148039825610e483440098b52169c2ce8009009a00e49bd806f0052112439e810901b20a3a037c0290322112405d82a52596019e1e2816b1886007a01cc04d00720d2420d40398b52169c2ce804d089200240148349032200e4033873d0ae257a422382d505065a0409388830c6e159411e4067805204ac21c907f031a116201cc5a90b4e167402684490052064405d83492bfa033c01c82a500ce007c1a784830a820bc431b9335083e090c03784a0809b169c2d48029009a0d3c01e85a90b4e112405e85a7009a01dc24485a9005200242ce819101760d2404087230dbe126a040c07706fa16a42d38029009a11ac224819103060d440b687192666219c4238081074e099c18a81128103169c2d4844900520644026818300ee095c39f859d017617bc1a8816d02f202040ed84370f6e0f9a040c17909064ca40f440778b52169c014804d096211240c8818302da00242ce80bb06920e2c208831109060b3c347808126e223fc13380e903920bdc31b80ab0e7e0874984823f00ee16cc2ed40ab88d61e7447188e9109221bc1d4843b096d020618886df0e3202ac1c9849a809b05b4040847d073e169c2d484490b3a00a40c880bb00ca0134225803c82db169cadd85a90052064422480090b3a02ec1a481af0f6e05b40dc801f069e0e4c05883ed140e0a220b6c5a90b4e16741a4802903220024add81af0f6e1124220801f089200a40c880bb06920d441a7818307260454058839d096e0a24433880505fe190c06783ed059e12ac310833f04ea0a1c21f816c835f00a422480bb0e461b7c0a38735007e0e6c0d780b1003d06be14d82a105460abc1c281ae828f051c0e781d10396123c24d4147885a007c63c8022809b026405e83b706fa11c40a340099f3616a42d3859d009a00220dfc0b106b902062d3801e809b00a40408029003e0d440264139800608e2026c003022500262d380990b52169c01480090101011e1a192a9288d00262d485a70b3a00a40c880bb0012010600f80b100c9002638387010e0a011c2d485a70b3a0c640148191017602f420487130e1e0d242558041019e06fc32181990472122434d82cf045a06bc0e786930906002439840418956064405d83490c4248840569473057e09d413e84db03ca1f5c3c486e50e7e095c0f04009808204e40f18008808f16a42d3859d063202f438783530e0e092c25587070e0200a41a4804d045a08e432180cf0c424884023805315fd08e60cc8351022108b61be8029032202ec2048349060e23fc13382750906188406788070c86073a026c4ab005206441a4804d013e188411d8239019e0a0c321819906a2044434d8139045a0022125c17906fa00a40c880bb081211c41a482c70496027c241937104ce0e9c42388670046191c999829a858f0b1c14d864703310b1e1a881e70c8e0442125c37d081211c4183814b11fe099c24183a7108a201c16382ae835b0c1c0a58275035a4d8cb21824a86a7020401443198b4e16a4224431589064dc2188c44906310bd69f1810685b70e847e142818cfa110c94642799ff63ff41a68ff0835306a413c8035062e423213cd08b074a42420d4c8d90cc64a8c0d4425d84ba416c82a83212099097612e904b065a414a12ec34d074241220c8c561006f00dc040c379003d00de098825d019e00dc04086430c8a0642040c1310892) (q (ReplayFast.packedGroup 6 0x140678015008e10c2010c027000a00540308021000200a40cd87e5025610e400f9069069e06fa030c02100020014014801503221f9401c402789460dd43df84c5279a11f42618066804300840028029007e00543db80270322021c1cd84d4804f00540028449004200fc0678027008e005c0b5864517a623c41504047802a0014224803f019e00a40cd80b117a60a843a395e7030e0bec44b4027804200140148015004e565c0958439210e0dd400f4027807e001406780150862008401f8005019e00541ba80650132070c86f84c303dd008601f8005019e00541c682b2800b00fc3d1800500b2169400080472d82008404b8061004d008601f8377004201642d280010f6e02ac00280472d82023c057809e8157142ca108192813f00143db803f002a51041cd81ef21d5025e138838f067101861bb80af046e02e202cc37700b21edc395405980b251040024059808e00141bb82bb0f6e1f94394803b2caa1dda023c429000b01641cc801f011200fc02c8005004205041bb87b7008e025c17083730482101c3ef8060812f0e343ef811306ae02f4080830c80c30dcc12082cb06fa1bec0f54005804201641cc8451007e005403084a903361dbcacb92cb0dee007c044800505de079c16682a106ba0d2c2068187034a1d1c164888f2b42107c1944061833601641cc8021007e005404b83fd00c20bbc14d406180c202f204bc7b706ee00fc38380df03ae286c81894632a8e0fe2030c06104d2079c15182c9048a2f4a030c1a10c8a0d7202cc03f002a01643df9533031206c4217806080b300fc00a804d00da0e6c0f7805903350186aea839b03de038c84e402180c2005401f802105d6025c177819b05ae1edc1cd82cd054609b415081a50ffa083a04bc6510042066c16b87b7002a0bac5e982f305e20bdc07f826d048d018600a82eb05ae1944010819b0f6e00fc117806101ea00f41368397012e2f4c07f82f6812f0d8c1384061807e005416b819b0f6e07bc1cd806100b306c41c440218042557401f84cd00d90086175837701ea02bc0af87b700421ecc3d6814b0eca1dac04b4021a8e61c3200ac0150e6a027c00a8029089203ac02684af0f2a1edc6bc80e11aba1d8ca4b80bf00410056aa487b71aba4da499880590e1a005202cd443022e1edc6ae936902ea043437f822b0f2a02ac3db81f7007e01646ae936903160434381954906ee0384175838311f2047c0d540ab81de063a050c3770b4a039c0b4409f86be03bc1cf87bf04561e5431d83548087010c27140818c9a0c9200dc7150ba6198c040801b25450276331833681275084aa387b4811f3f548aa833522c5020633284ef0aad01ee7e4834d1f8901e67e582db1f9101de8aa917d006a3f52017c02f00ee453418f915a80ef0e541a29146801f01e4026816b08d20f540d980230226123c4bb802900f60e4403b9549082a00f40cd834b059212e4aba8cb31c0a0ee443386df06ae216c40285a50e5e40246dc8e0b011205fc0bd80cd026e0cbc1c0805b001d01ee247816b12ee00a405e8c790336068cb128e0501120d5c13d874a80f301dc026802302d604a405e962501122404431407780ca2554026c01f007e0134ac887b72b2e51040d18029025610e483f404dab2e0132033c189018501363d180272b2205aca20801f000a310c05e4047a0620a7c03d8400808b060c0378298806319d40b782d2805f455c8a4832d22cd009e00a8b16804308ac2428370802b066c9e780ba80170eec1da832d074246e2004c0010b59000e22480bd00020d5c0018009017600a4131880510ce007c17680991e7a0a9c01e4009ac16007a001c4490052007c0c880bb085a0d3c1a8834901620f34001812f0fca0d72001c191017610b463c834f023204e408a4001800216742d385a90006002401480d90212002c38f902e8017103c01440038b4e16a422485a72b76007c000846b0b52169c014859d2b76002c05d80b10006002403280150046123cac5886510ce237c0e0840d0042026420f91e7235e511c12d87170e3a22c48f591e90d4619fc36785e10e861fca010c59d0b4e16a401495bb001602ec20680092b162194475848f00060df43f9873f0f121d5c3d380210dee0d84ad78cb2804353c401e401580521cdcac8803f008a03e40678757241a0b8c43388df0381002e08e80ea800716a42d384490b52169c01480010b3a56ec00f87b70046123c38f87190e260024075846b017612e44328867108e237c0e0958d081a000c04c841f235246b48d5944704b61a8c367867f11624ab42f0874306fe0eac1d487d3030a0b7c3e74003881a123c32180030f0a1e1c00591bf2392472c8e791cd04b60d0c36786ab0eb20392005d44723a622c445a92a7068647148e091c30eb219fc12d86cf0bc1000e8d48047234d0006add85a90b4e112401084830b3a00c4005836b0b4e16a400082cf09561d7c001821b24c20cf438980148007169c004859d017601bc88f40018042000c2ce80310176002c1b580090b52169c89987130e32000405e81c9003d0006894912b0cfe44b436786a31d9e22c445a92a70906525c89980bb089e129c182806f0132447c1548785220e449c000825906861d6c2f040218006167401880bb00160dac00485a90b4e00a404f91332252428c3898719031244b489585bd0d46) (ReplayFast.packedGroup 6 0x3440658099017a20146dc817d004a0fa444686d100d21b9c42582ac802b000c3db82528013007c08e813101fa066c05880650262005400481a70262007c08e80fd004e000c3db80510012066c058805708d60e4c25b88690fee005431b807f022604fc932873f06ae487c0bc80608013000c3db80528007007c00180210262002439a802706f611ac0cd811d00de0f644328099085a0df4011803d29e21d5c3c4873f04ad0026001819b001204c400a80211af201040238261011615641b0830f004e047403785bd00fe46bc8e88fdf056e0ac4877919d0d0a1aa436288b1115e49d491280431bfe46dc17e91bc808f009c1c9819b00fe011a020c0271af20e4c0cd81f502d600e6621842c80130d8401084ab1af2000c0cd811d045604c400a80090e521cac01d87050dbe04cc0a3803900ce025434782cf090605c4230805d0e760cf410d878a8073000c0cd8021004e0474037839300fe0eba010c0030082066a001c131002a10ccb09879129b61cfc3a980eb02d6110400186df00721e8447392131b7205e41138453015254a403983f906c213dc2ba8020807304c400a96130ea603ac39f80030dbe009c0b5843329b6038401b8efd007212ac1b0829502c201ac06c4039804e0574aba801e800704c400a96130ea603ac220816b08661e4439f93a929b600dc04880390006009c0708ead02ba0dac02796bd0045013e1108309033a0da40f04003812200dc02780030e420004039c131025610e483a907307420d3418b906d20de09ac7d34003826205ac00a87171c8210e483a907120e60c2c1958002809f1cac15e9127225200049bf8420807304c400a84332752024401b804f007210cc1b58072809f10cc9d4809101c2009c21993a90f22584c098804f06d603ec3918009051a52fa027c753086634dc1118dd92bc20ad402780a30522002203fc427003d019e098836b0de21b4c13b95230011018631b822b04c2022c10681b90409015e0fb806f081a009c1504051804e0262026c08508ae07fc0fe4031ad1e4a8a016c05102d1008601d8422803b170c60c80d516d900661e88ffe801f001401f8332800b00742d58005003e003c2d5803d0b0a0082002c5ab00320ec42d58005022600642d5802d00421b9401887bf09460e640b5806501b60434910870f07bd00c6032839f02d6008c24a803d032a1f141e14019804216ac0168019000a124c0188de9093e044c23a929911ba02f41be87b1007900c601085ab000a05ac7028112805b16ac9bd8098804316ac2d28356803316ac2d283570b22000400285ab00320084016849f02d500b604481130202036c2b440218b560084002809900320ddc08984752532237401e82c92a5654ec05e4021a6f6006200ec5ab000a044a00cc5ab06ee008400c954904a500662d585a5000a0d5c089803d0b0a007a007c5ab2a924fec129400580c21c4cad885a50002001405795930e1a22a49bf80b8800b018438985ab06ee003c002803f0e0e5a44026801901c20fac1454019873605ca007c0610e1e003c00e800126fe1694047837700c21c3c2d582c5060e101406480f502d6007c00c8022803b0ddc0ad8506801f01842d28001001e056c05284ff017e13dc1fc400f801e5404030870f0b4a00041bb82c3057e131c20f88a904ea007411480f509065a4411e80570432052c018933f247e17f200ec5a50176000405c923f00fe00740fc400faa02169403087130e1e00041bb9421005a003c04782be801f16ac030800128421694389870f06ee056c05280bf060e13dc15b8067003e003c03e40678b56009c0229144805b0ddc07a96910d2602fc183802d056e09fa030c5ab00020184033815b017e169405284f705ba055c1bb809706ee04c4043912322b640848af906f063a0a14079910d055643d204bc34105560a02043c097065a44848a8808720d9025e8c090752252021e18e803c80fb07bc1cd90cf21aa0cb4866406786ee041403085a5000216ac04b80bb017222a404382bf083e027c0b5807d0dbe019a03ec377060e35ac0a988d9251a198c948801d00fa07e2033c0671bb5027e1bb80a701ea371405f84f6812f564c047c8a90171021e00088a905890186043806100024dfc1bb82bf06ee1c8c00092b500ed021e03085a50002056c05280bf09ee100a030c00126fe16ac1bb806102ae07341bb86770079018638c800126fe16ac2d28377057e492c16188a9085e01840a983d311760c6c0a58d950f0e09d41bb87b72c8e107c05d808709065a446f5823d07ba1be2043c3c5080a05ac04393630bba005c101406186ee057c000937f053a0ddc92582c3057e10bc20285a5115216ac07a816b00c21edcb2387850f0e0f1405d80870fd2177400b801e810f1be40fc81b104be175a030cfb9254a01b400e81ba804f56449bd8026808f05ac174842c804f009c030802901a6011a033c18101790186013890100a704c406786430045011e007801e804f4dec00f8027001d00b627c80b8804f107c1cf801506ee0f5c08b83cb032e0774092802d058a028402981f2802f02246c1819a802b112405e801f0112001400a80170392085a00bc8550335005622480bd089200a4075816b2c4a0222002c015000a00fc0678027008e005c0268431089205ac030864502a1018632282a2808f00841a48027007e))) (q (ReplayFast.packedGroup 6 0x540cb6e923e80070004005803500060d84000800b0012009445480bb0b020afc032806122e601647e5400b8006002400280010f3e0d840e68011002600e40058031016e01c400c40318006002400280010f3e0d840088013039a00e40058d6526da00662ca803c8017000c004800500020d843cf81cd00160c3c01280bb019e0e3c0de8019016e49a4024922f2026436c93390e880330e3c02d807121c2438c74890e8802700240028001004e4fec01280dd001a012c00c84f70b2e1d3c00984248017002401280bb00020014005804b003202dc0678071071e339a008c0150021004e3c9841f0779004600480050002009c001879f06c2073401283d107f222a406e8597060e00da007c01104f1000e00a80050006004c00786470781004e00980051495004e00280010012009405d80030026022c2c88fc907a2409409a8032802709c4009801d804e00ba001c003000a04ac0008dbd004a36fc008805c8007000c01d80050256002401280bb0002007454e838f20e500768378019027a3e9a00cc05f0019000e00180c9007600940008031009613dc05f801c800700ec002812b0086002401280bb0002001400c8fff1ad2042c91496ad0cca030400181a9153a0e3c7d64019804a000400480050031010e002812b0012009405d800101163ffc1e88fa68077001409580010073018c83640318002002401280bb011600140958fa6805b19bc1808264801300b40188027007210cc3c887932a8e015c00440398866009c02a80250f2600e40259576807300c4a0d83f8803f00140db8a95003e0a5a018c027005e009c01d802d00621404b094031808e009c01680390062089201cc0470012009c01681d90071010601387910316002445482c1058a0d849984039a5464f6433786630f2210ac35d4031885600e40178051009e087c3b88030806f00940cf8036803701847e5401382c62f4a008c3230036010c009801125460f6c33184f30ba2010200dc01b218d01969bf850f057d018e837832d20e90166105835b040e080418b91df218237dc8724003805216bc001802080a7014c02c403580f200d418b83a5229500d68b980352299018603d831706ce456202fc0290a09015e0e3822680a7014c8f2832123b5014e27e832d00ad011e01d8053016a02a427b84f508ca011a02cc05923bd014e21980b5004e014c3c885f307f101768369073074241d202cd1d70742477202bd1d9069a475a02ac0270045011eab185af042a011a001c0810005014e1fb800280a30fbc001404f8826000a023c3c70005011606280028087116c001404180aa000a01fc3cf000500f6ae580028077084c00140399c36000a01bc617000500bea9a8002805b4d2c00140298c5e000a013c7c3000500962d080028047195c00140218ca6000a00fc0db1461005e001861f0ca618a422f86250002020200acc13000500262a580b880070054004841f000600a400287e700b100260018029002e00140048377002a01643db803f05261ca401d801f00c60ecc01087ab013a024c03e4021800600a41bb80150f6e001401d82930662016200fc00300520ddc00280150f6e00ec02c829302661d943c44017800a03b200ac253001300542148008802b00240018029000a009caa4837709ba005493c8107013602cc4e492910cc60db41fa4015800600a4004802106ee0b0c0578015003e0144205819a802b000c0148377058602bc00482bd04e609bc010802307f605ac001802908a20054aa483c5000a00940cc8455096e005c07b8866804b05ac001802908a20054aa483c5003e000c0148005096e0b9400b8c9110ce1cfc07b80f080470b440018029001200841bb82bd04e60b0c057826f002a5524321800300520ddc0cc8119162e04441c7969280430ddc90e4015800600a40138009095e55240bb838301c100260018029000a009c1bb8009002a059c0b482c30b760b1200ac009000600a4add8005004e02cc0578045227a44e4185913a8013000c0148021025a00141bb8433002a09340a2814d02ca077c0b5800901ce38141ab4015800600a40108027005a008c05282b7002a0014aa48377022e053c1f08699011a16dc221844f0af20c0c3e083bf0dfa5a7c0124023800a0ddc0b38169004604ec3e0402386ee059c3c28d3f0146008c1f0402d800a0ddc08f80b306c636743c283e302cd00860018029000a009caa48377004202cc1b181670236041c0f692790469008600180292b7600140138021005e0114016402f8042000c01495bb06ee02bc03683f1046100b689e913906260d147e0941b226d00860108003005256ecaa48027002a0f140028377080a1174017802309f213dc02f816b004a0324b718154804b000c014802702d656ec2208433080a0054002954906ee05a415b814300120b9c012819d06120884164963b0531009600180292b7655241e2882880470ddc052802c8043198c0018029000a0ddc01080b305ea059a010c0030052009c00a86650cc60014aa4837700421a549a8402187f201d40514015800a0ddc3db803f01c2047c22e83b307f100261ce8364800756ec00f80030f6e00240b58015004e0e4c010803903350086001800902d6007c3db8015004e0e4c4bb811d088200dc21984b9038a32ccaba886510ce1a1c39f884d04b620143c78e0b0eae) (q (ReplayFast.packedGroup 3 0x140486183a52179002e18b90ac800f009c861878906ce4f6485f4003802a0004004800500160dd438f800705720ad41b0836b074600240028001004a0f4400180bb00420934910825100524944226800d07921e44a94825d00a6007c20680d6800f000401280030456002c38f8007001e01da005c0250002002c008941b064600d2008c00100120094002800b019e007405d838f00263f22005c0250002009c017800b0022004e00683f88023002c000801a8017009c0178001005a002c008862b0e464f641f296748023005c001822b004a00040048005049a281c015831b074634bc02285f92da60922005c0030002) (ReplayFast.packedGroup 1 0x4e008c00080250006001400480bb010a10a4020804c800b00540008009004a02ec001808b010a0014013802f007e020c124800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36856 : (runProg 6 (evenMask 217) (s36856,get4 s36856 0) p36856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z6889,(R u1 Z3 1)⟩,⟨Z574,(R (R Z4632 u39 39) u103 103),(R (R Z7776 u108 108) u116 116),Z574⟩,⟨Z1411,(R (R Z5446 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2244,Z6192,Z2244,Z2244⟩⟩,⟨⟨(R u65 Z130 65),Z3645,Z7082,(R u65 Z130 65)⟩,⟨Z927,Z4848,Z927,Z927⟩,⟨(R u93 Z1532 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z293,Z3998,(R (R Z7408 u16 16) u80 80),Z293⟩,⟨Z1140,Z5006,Z1140,Z1140⟩,⟨(R Z1788 u39 39),(R (R Z5767 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2817 120),Z6482,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z471,Z4322,(R (R (R Z7475 u16 16) u80 80) u116 116),Z471⟩,⟨Z1278,Z5178,Z1278,Z1278⟩,⟨Z1969,(R (R Z6044 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u124 Z3079 124),(R Z6648 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R (R Z6937 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z614 u80 80) u108 108),Z4741,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5480,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3759,(R (R Z7189 u16 16) u80 80),(R u84 Z177 84)⟩,⟨Z979,(R (R Z4882 u39 39) u103 103),Z979,Z979⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R Z6374 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z340,Z4054,(R (R Z7424 u16 16) u80 80),Z340⟩,⟨Z1161,Z5050,Z1161,Z1161⟩,⟨Z1824,(R (R Z5818 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6534,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z500,Z4386,(R Z7629 u64 64),Z500⟩,⟨Z1323,Z5234,Z1323,Z1323⟩,⟨(R u120 Z2070 120),(R Z6078 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6716 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z6974,(R u1 Z44 1)⟩,⟨(R Z720 u80 80),Z4771,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5521,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z6266 u108 108),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7259 u116 116),(R u65 Z227 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4928,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1653 u80 80),(R (R Z5682 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4138,(R (R Z7441 u16 16) u80 80),Z366⟩,⟨Z1197,Z5108,Z1197,Z1197⟩,⟨Z1848,(R (R Z5970 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u62 Z2952 62),(R Z6566 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z524,Z4466,(R Z7668 u108 108),Z524⟩,⟨Z1350,Z5262,Z1350,Z1350⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨Z3300,(R (R Z6782 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R (R Z7038 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z272,Z3875,(R Z7355 u108 108),Z272⟩,⟨Z1105,Z4974,Z1105,Z1105⟩,⟨Z1736,(R (R Z5726 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u62 Z2742 62),Z6444,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4198,(R (R Z7459 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5143,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1943,(R Z6002 u108 108),Z1943,Z1943⟩,⟨(R Z3023 u60 60),(R Z6602 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,(R (R Z4560 u39 39) u103 103),(R Z7705 u108 108),Z554⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6150,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,Z6839,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z6896,(R u1 Z9 1)⟩,⟨Z581,Z4650,(R Z7801 u108 108),Z581⟩,⟨Z1416,Z5455,Z1416,Z1416⟩,⟨Z2251,Z6200,Z2251,Z2251⟩⟩,⟨⟨Z148,Z3675,(R Z7117 u64 64),Z148⟩,⟨Z953,Z4854,Z953,Z953⟩,⟨(R u29 Z1554 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z4011,(R (R Z7412 u16 16) u80 80),Z297⟩,⟨Z1145,Z5020,Z1145,Z1145⟩,⟨Z1811,Z5782,Z1811,Z1811⟩,⟨Z2831,Z6494,Z2831,Z2831⟩⟩,⟨⟨Z478,Z4334,(R (R Z7479 u16 16) u80 80),Z478⟩,⟨(R u93 Z1292 93),Z5211,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z6052,Z1973,Z1973⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),(R Z6660 u116 116),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R (R Z6941 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4751,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5487 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3765,(R (R Z7194 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),Z4904,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1592 93),Z5653,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6382,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4074,(R (R (R Z7428 u16 16) u80 80) u116 116),(R Z349 u103 103)⟩,⟨Z1170,Z5068,Z1170,Z1170⟩,⟨Z1828,(R (R Z5831 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u120 (R Z2891 u116 116) 120),(R Z6542 u108 108),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨Z504,Z4398,(R Z7637 u116 116),Z504⟩,⟨Z1329,(R (R Z5239 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u120 Z2075 120),Z6086,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3242,Z6736,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,Z6992,(R u65 Z64 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4775,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5525,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6276,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3825,(R (R Z7295 u16 16) u80 80),Z247⟩,⟨(R u29 Z1044 29),Z4936,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),Z5692,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6420,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4154,(R (R Z7445 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1201,Z5117,Z1201,Z1201⟩,⟨(R Z1867 u116 116),Z5978,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2970 u60 60),(R Z6574 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z537,Z4496,(R Z7673 u116 116),Z537⟩,⟨Z1354,Z5270,Z1354,Z1354⟩,⟨(R (R Z2158 u41 41) u46 46),Z6122,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨(R u120 Z3310 120),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R (R Z7070 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z901,Z4820,Z901,Z901⟩,⟨(R u29 Z1503 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3879,(R (R Z7377 u108 108) u116 116),Z281⟩,⟨Z1113,Z4984,Z1113,Z1113⟩,⟨Z1751,Z5733,Z1751,Z1751⟩,⟨(R u120 Z2763 120),Z6458,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4215,(R (R Z7463 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1239 84),Z5152,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z1950 u46 46),Z6012,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z3029 124),Z6610,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z558,Z4586,(R Z7726 u64 64),Z558⟩,⟨Z1382,(R (R Z5423 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2199,Z6158,Z2199,Z2199⟩,⟨Z3375,(R Z6847 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z6920,(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z4690,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1440,Z5463,Z1440,Z1440⟩,⟨Z2260,(R Z6208 u108 108),Z2260,Z2260⟩⟩,⟨⟨(R Z164 u20 20),Z3708,(R (R Z7152 u108 108) u116 116),(R Z164 u20 20)⟩,⟨(R Z959 u20 20),Z4861,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1564 29),Z5616,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6354,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,(R (R Z4019 u39 39) u103 103),(R (R (R Z7416 u16 16) u80 80) u108 108),Z308⟩,⟨Z1149,(R (R Z5029 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1815,(R (R Z5795 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u120 Z2870 120),Z6502,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z489,Z4342,(R (R Z7484 u16 16) u80 80),Z489⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),(R Z6668 u116 116),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z6950,(R u1 Z36 1)⟩,⟨Z671,Z4757,Z671,Z671⟩,⟨(R u124 Z1458 124),Z5494,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2357 109),Z6246,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3794,(R (R Z7199 u16 16) u80 80),Z185⟩,⟨(R u84 Z1023 84),(R (R Z4913 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,(R (R Z5664 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z6390,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z4094,(R (R Z7432 u16 16) u80 80),Z353⟩,⟨Z1184,Z5093,Z1184,Z1184⟩,⟨Z1832,Z5856,Z1832,Z1832⟩,⟨(R u49 Z2908 49),Z6550,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z508,Z4422,Z7643,Z508⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6094,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3260 u111 111),Z6752,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7000 u64 64),(R u65 Z68 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4800,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1491 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z6288,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z258,Z3854,(R (R Z7299 u16 16) u80 80),Z258⟩,⟨(R u93 Z1076 93),Z4960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5708,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2688 49),(R Z6428 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z382,Z4162,(R (R Z7449 u16 16) u80 80),Z382⟩,⟨Z1215,(R (R Z5130 u39 39) u103 103),Z1215,Z1215⟩,⟨(R u109 Z1905 109),Z5986,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2987 124),Z6582,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z543,(R (R Z4522 u39 39) u103 103),(R (R Z7677 u64 64) u116 116),Z543⟩,⟨Z1358,Z5280,Z1358,Z1358⟩,⟨Z2179,Z6134,Z2179,Z2179⟩,⟨Z3321,(R (R Z6790 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R Z7074 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z908,Z4829,Z908,Z908⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5571,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2513 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z3974,(R (R Z7400 u16 16) u80 80),Z285⟩,⟨Z1119,(R (R Z4994 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1756,Z5746,Z1756,Z1756⟩,⟨(R u120 Z2773 120),(R Z6466 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨(R u120 Z1243 120),Z5160,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1957,Z6020,Z1957,Z1957⟩,⟨(R u124 Z3033 124),Z6620,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4594,(R Z7741 u108 108),Z562⟩,⟨Z1395,Z5430,Z1395,Z1395⟩,⟨Z2231,(R (R Z6176 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3395,(R Z6855 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z6933 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z599,Z4736,Z599,Z599⟩,⟨(R u84 Z1444 84),(R (R Z5473 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2268 u60 60),Z6216,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z172,Z3726,(R (R Z7173 u16 16) u80 80),Z172⟩,⟨(R u84 Z969 84),Z4871,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1568 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z6362,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z4027,(R (R Z7420 u16 16) u80 80),Z329⟩,⟨Z1154,Z5036,Z1154,Z1154⟩,⟨Z1820,Z5802,Z1820,Z1820⟩,⟨(R u120 Z2880 120),Z6518,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z496,Z4366,Z7497,Z496⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨Z2048,Z6070,Z2048,Z2048⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6692,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z6964 u108 108),(R u1 Z40 1)⟩,⟨Z714,Z4763,Z714,Z714⟩,⟨(R u29 Z1470 29),Z5511,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z6256,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3800,(R Z7231 u108 108),Z194⟩,⟨(R u84 Z1032 84),Z4920,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5675,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z6402,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z4123,(R (R Z7436 u16 16) u80 80),Z359⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨Z1836,Z5960,Z1836,Z1836⟩,⟨(R u113 Z2933 113),Z6558,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R (R Z4438 u39 39) u103 103),(R Z7653 u108 108),Z512⟩,⟨Z1345,Z5257,Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z6106,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3296 124),Z6770,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z87,Z3585,(R Z7008 u64 64),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4805 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5542,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3866,(R (R (R Z7306 u16 16) u64 64) u80 80),Z263⟩,⟨(R u93 Z1088 93),Z4967,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1723,(R (R Z5717 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2719 113),Z6436,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4170,(R (R (R Z7454 u16 16) u80 80) u108 108),Z389⟩,⟨Z1229,Z5137,Z1229,Z1229⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z3012,Z6592,Z3012,Z3012⟩⟩,⟨⟨Z547,Z4554,(R Z7690 u108 108),Z547⟩,⟨Z1368,(R (R Z5291 u39 39) u103 103),Z1368,Z1368⟩,⟨(R Z2184 u108 108),(R Z6142 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3337,Z6818,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7078 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z923 84),Z4837,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z3990,(R (R (R Z7404 u16 16) u80 80) u108 108),Z289⟩,⟨Z1134,Z5001,Z1134,Z1134⟩,⟨Z1762,Z5760,Z1762,Z1762⟩,⟨Z2802,Z6474,Z2802,Z2802⟩⟩,⟨⟨Z459,Z4250,(R (R (R Z7471 u16 16) u80 80) u108 108),Z459⟩,⟨(R u120 Z1247 120),(R (R Z5167 u39 39) u103 103),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨Z3041,(R Z6636 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z567,(R (R Z4628 u39 39) u103 103),(R (R Z7753 u64 64) u108 108),Z567⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨(R (R Z2238 u108 108) u111 111),Z6184,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3427,(R (R Z6863 u108 108) u116 116),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z6892,(R u1 Z4 1)⟩,⟨Z575,(R (R Z4646 u39 39) u103 103),(R (R Z7781 u64 64) u108 108),Z575⟩,⟨Z1412,Z5448,Z1412,Z1412⟩,⟨Z2246,Z6194,Z2246,Z2246⟩⟩,⟨⟨Z139,Z3647,(R Z7106 u64 64),Z139⟩,⟨Z928,Z4849,Z928,Z928⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4002,(R (R Z7409 u16 16) u80 80),Z294⟩,⟨Z1142,Z5007,Z1142,Z1142⟩,⟨Z1789,Z5768,Z1789,Z1789⟩,⟨(R u120 Z2818 120),Z6484,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z472,Z4326,(R (R (R Z7476 u16 16) u80 80) u116 116),Z472⟩,⟨(R u93 Z1281 93),Z5182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1970,Z6046,Z1970,Z1970⟩,⟨(R u124 Z3082 124),(R Z6654 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z6938 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z615 u108 108),(R (R Z4743 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1451,(R (R Z5481 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R Z6232 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3762,(R (R Z7190 u16 16) u80 80),Z178⟩,⟨Z980,Z4884,Z980,Z980⟩,⟨(R u93 Z1583 93),Z5637,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R Z6376 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4062,(R (R Z7425 u16 16) u80 80),Z343⟩,⟨Z1165,Z5058,Z1165,Z1165⟩,⟨Z1825,(R (R Z5822 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u120 (R Z2888 u116 116) 120),Z6536,(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z501,Z4388,Z7633,Z501⟩,⟨Z1325,Z5235,Z1325,Z1325⟩,⟨Z2071,(R Z6080 u116 116),Z2071,Z2071⟩,⟨Z3211,Z6719,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R Z6975 u108 108),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),Z4772,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R Z6268 u108 108),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R (R Z7272 u108 108) u116 116),(R u65 Z232 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R Z4929 u39 39) u103 103),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1655 u80 80),(R (R Z5686 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2626 u116 116),Z6414,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z369,Z4142,(R (R Z7442 u16 16) u80 80),Z369⟩,⟨Z1198,Z5109,Z1198,Z1198⟩,⟨Z1851,(R (R Z5972 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u62 Z2953 62),(R Z6568 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z531,Z4470,(R Z7669 u108 108),Z531⟩,⟨Z1351,Z5263,Z1351,Z1351⟩,⟨Z2152,Z6116,Z2152,Z2152⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7053 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4817,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5554,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3876,(R Z7363 u108 108),Z275⟩,⟨Z1107,Z4978,Z1107,Z1107⟩,⟨Z1737,(R (R Z5727 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u62 Z2743 62),Z6452,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z402,Z4202,(R (R (R Z7460 u16 16) u64 64) u80 80),Z402⟩,⟨(R u120 Z1236 120),Z5147,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z1945 u37 37) u46 46),(R Z6004 u108 108),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨(R Z3024 u60 60),(R Z6604 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z555,Z4562,Z7707,Z555⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨Z3357,Z6840,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R (R Z6902 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z585,Z4654,(R (R Z7807 u64 64) u116 116),Z585⟩,⟨Z1419,(R (R Z5456 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2253,Z6202,Z2253,Z2253⟩⟩,⟨⟨Z159,Z3677,(R Z7130 u108 108),Z159⟩,⟨Z954,Z4858,Z954,Z954⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z4014,(R (R Z7413 u16 16) u80 80),Z298⟩,⟨Z1146,(R (R Z5021 u39 39) u103 103),Z1146,Z1146⟩,⟨(R Z1812 u103 103),(R (R Z5789 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2839 u103 103),Z6496,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z481,Z4336,(R (R Z7480 u16 16) u80 80),Z481⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z6662 u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z6943 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4753,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1455 124),Z5488,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z6240,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3767,(R (R (R Z7195 u16 16) u80 80) u108 108),Z182⟩,⟨(R u84 Z1018 84),Z4906,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1593 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6384,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4078,(R (R Z7429 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1172,Z5072,Z1172,Z1172⟩,⟨Z1829,Z5838,Z1829,Z1829⟩,⟨(R u120 (R Z2892 u116 116) 120),(R Z6544 u108 108),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z505,Z4402,Z7638,Z505⟩,⟨Z1330,Z5240,Z1330,Z1330⟩,⟨(R u120 Z2076 120),Z6088,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3255,Z6740,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R Z6994 u108 108),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R (R Z4776 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),Z5526,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6280,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z249,Z3830,(R (R Z7296 u16 16) u80 80),Z249⟩,⟨(R u29 Z1057 29),Z4953,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6422 u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4156,(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z378 u16 16)⟩,⟨Z1203,Z5118,Z1203,Z1203⟩,⟨(R (R Z1868 u108 108) u116 116),Z5980,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u124 Z2975 124),(R Z6576 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z539,Z4510,(R Z7674 u116 116),Z539⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨(R (R Z2159 u41 41) u46 46),Z6128,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨Z3317,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R (R Z7071 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z905 u20 20),Z4821,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5565 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3880,(R (R Z7382 u64 64) u108 108),Z282⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1752,Z5737,Z1752,Z1752⟩,⟨(R u120 Z2764 120),Z6460,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4218,(R (R Z7464 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5156,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1951,Z6014,Z1951,Z1951⟩,⟨(R u124 Z3030 124),Z6612,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z559,(R (R Z4590 u39 39) u103 103),(R Z7729 u64 64),Z559⟩,⟨Z1383,Z5424,Z1383,Z1383⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨Z3382,Z6848,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6925 u108 108),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z4706,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1441 84),Z5464,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2263 u60 60),(R Z6210 u116 116),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R Z165 u20 20),Z3710,(R (R Z7157 u64 64) u108 108),(R Z165 u20 20)⟩,⟨(R Z960 u20 20),Z4862,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1565 29),Z5620,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),Z6356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z4022,(R (R (R Z7417 u16 16) u80 80) u116 116),Z321⟩,⟨Z1151,(R (R Z5030 u39 39) u103 103),Z1151,Z1151⟩,⟨(R Z1817 u103 103),Z5796,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2874 120),(R Z6508 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z491,Z4346,(R (R (R Z7485 u16 16) u64 64) u80 80),Z491⟩,⟨Z1309,Z5221,Z1309,Z1309⟩,⟨Z2041,Z6064,Z2041,Z2041⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),Z6676,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z6954,(R u1 Z37 1)⟩,⟨(R (R Z692 u13 13) u16 16),Z4758,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5498,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2359 109),Z6248,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3795,(R (R Z7200 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z1026 84),Z4914,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1627 u16 16),Z5671,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z4104,(R (R (R Z7433 u16 16) u64 64) u80 80),Z354⟩,⟨Z1186,(R (R Z5094 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z509,Z4426,(R Z7645 u108 108),Z509⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6096,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3261 u111 111),(R (R Z6764 u16 16) u80 80),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R Z7002 u108 108),(R u65 Z69 65)⟩,⟨(R Z776 u111 111),Z4802,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1492 93),Z5536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z6292 u64 64),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z259,Z3855,(R (R (R Z7300 u16 16) u80 80) u108 108),Z259⟩,⟨(R u93 Z1077 93),Z4961,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2694 49),Z6430,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z383,Z4163,(R (R Z7451 u16 16) u80 80),Z383⟩,⟨(R (R Z1223 u20 20) u56 56),Z5131,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z1906 109),Z5988,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2988 124),Z6584,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z544,(R (R Z4523 u39 39) u103 103),Z7683,Z544⟩,⟨Z1359,(R (R Z5285 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨Z3323,(R (R Z6791 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨(R u84 Z920 84),(R (R Z4830 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1508 29),Z5572,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z286,Z3975,(R (R Z7401 u16 16) u80 80),Z286⟩,⟨Z1120,Z4995,Z1120,Z1120⟩,⟨Z1759,(R (R Z5753 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u120 Z2776 120),(R Z6468 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u65 Z446 65)⟩,⟨(R u84 Z1244 84),Z5164,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨(R u124 Z3034 124),Z6624,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4595,(R Z7742 u116 116),Z563⟩,⟨Z1396,Z5433,Z1396,Z1396⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨Z3397,(R Z6856 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z6934 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z605,Z4737,Z605,Z605⟩,⟨(R u124 Z1446 124),Z5474,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3729,Z7176,(R u84 Z173 84)⟩,⟨(R u84 Z970 84),(R (R Z4876 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1569 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z6364,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z4046,(R (R Z7421 u16 16) u80 80),Z331⟩,⟨Z1155,Z5037,Z1155,Z1155⟩,⟨Z1821,Z5806,Z1821,Z1821⟩,⟨(R u120 Z2881 120),Z6520,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z497,Z4370,(R Z7500 u64 64),Z497⟩,⟨Z1317,(R (R Z5227 u39 39) u103 103),Z1317,Z1317⟩,⟨(R (R Z2053 u39 39) u56 56),Z6072,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6696,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z6966,(R u1 Z41 1)⟩,⟨Z715,Z4767,Z715,Z715⟩,⟨(R u29 Z1473 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u126 126),Z6258,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3808,(R Z7237 u64 64),(R u1 Z195 1)⟩,⟨(R u84 Z1036 84),Z4922,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5679,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z6404,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4130,(R (R (R Z7437 u16 16) u80 80) u108 108),Z360⟩,⟨Z1194,Z5101,Z1194,Z1194⟩,⟨Z1837,Z5962,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z4442,(R Z7654 u116 116),Z518⟩,⟨Z1347,Z5258,Z1347,Z1347⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u124 Z3297 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7016 u108 108) u116 116),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3868,(R Z7313 u108 108),Z267⟩,⟨Z1091,Z4969,Z1091,Z1091⟩,⟨Z1733,Z5720,Z1733,Z1733⟩,⟨(R u113 Z2720 113),Z6438,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z392,Z4172,(R (R (R Z7455 u16 16) u80 80) u116 116),Z392⟩,⟨(R u120 Z1231 120),Z5139,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨Z3015,Z6594,Z3015,Z3015⟩⟩,⟨⟨Z548,Z4556,(R Z7691 u116 116),Z548⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨(R Z2185 u108 108),(R Z6144 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z6821,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7079 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z924 84),Z4839,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z3991,(R (R (R Z7405 u16 16) u80 80) u116 116),Z290⟩,⟨Z1135,Z5002,Z1135,Z1135⟩,⟨Z1763,(R (R Z5761 u39 39) u103 103),Z1763,Z1763⟩,⟨(R Z2809 u56 56),Z6476,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z460,Z4314,(R (R (R Z7472 u16 16) u80 80) u108 108),Z460⟩,⟨Z1254,(R (R Z5171 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1966,Z6036,Z1966,Z1966⟩,⟨Z3042,(R Z6638 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z568,(R (R Z4629 u39 39) u103 103),(R (R Z7758 u64 64) u116 116),Z568⟩,⟨Z1408,Z5442,Z1408,Z1408⟩,⟨(R (R Z2240 u108 108) u111 111),Z6186,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3428,(R (R Z6868 u64 64) u108 108),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z6893,(R u1 Z5 1)⟩,⟨Z579,(R (R Z4647 u39 39) u103 103),(R (R Z7786 u64 64) u116 116),Z579⟩,⟨Z1413,Z5449,Z1413,Z1413⟩,⟨Z2247,Z6196,Z2247,Z2247⟩⟩,⟨⟨Z141,Z3649,Z7110,Z141⟩,⟨Z934,Z4850,Z934,Z934⟩,⟨(R Z1552 u126 126),Z5607,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z295,Z4006,(R (R (R Z7410 u16 16) u64 64) u80 80),Z295⟩,⟨Z1143,Z5011,Z1143,Z1143⟩,⟨Z1799,Z5769,Z1799,Z1799⟩,⟨(R u120 Z2820 120),Z6486,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z473,Z4330,(R (R (R Z7477 u16 16) u80 80) u116 116),Z473⟩,⟨(R u93 Z1286 93),Z5186,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6048,Z1971,Z1971⟩,⟨(R u124 Z3085 124),(R Z6656 u116 116),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4744,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R (R Z5482 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3763,(R (R Z7191 u16 16) u80 80),(R u84 Z179 84)⟩,⟨Z988,Z4888,Z988,Z988⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R Z6378 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z4066,(R (R Z7426 u16 16) u80 80),Z347⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨Z1826,(R (R Z5823 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u120 (R Z2889 u116 116) 120),Z6538,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z502,(R (R Z4390 u39 39) u103 103),Z7635,Z502⟩,⟨Z1327,Z5237,Z1327,Z1327⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3229,Z6723,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z6976 u116 116),(R u65 Z62 65)⟩,⟨Z722,Z4773,Z722,Z722⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u47 (R u45 Z2395 45) 47),(R Z6270 u116 116),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R (R Z7293 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z4930,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1656 u80 80),Z5687,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6416,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z372,Z4146,(R (R (R Z7443 u16 16) u64 64) u80 80),Z372⟩,⟨Z1199,Z5110,Z1199,Z1199⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨(R u62 Z2964 62),Z6570,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z535,Z4486,(R Z7671 u108 108),Z535⟩,⟨Z1352,Z5267,Z1352,Z1352⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z6784 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R (R Z7068 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4818 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3877,(R Z7364 u116 116),Z276⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨Z1749,(R (R Z5731 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u62 Z2754 62),Z6454,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4206,(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z403 u80 80)⟩,⟨(R u120 Z1237 120),(R (R Z5149 u39 39) u103 103),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z1946 u37 37) u46 46),(R Z6008 u116 116),(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,⟨(R u124 Z3026 124),(R Z6606 u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,Z4563,(R (R Z7712 u108 108) u116 116),Z556⟩,⟨Z1380,Z5421,Z1380,Z1380⟩,⟨Z2197,Z6154,Z2197,Z2197⟩,⟨Z3359,(R Z6841 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3458,(R Z6916 u64 64),(R u1 Z11 1)⟩,⟨(R Z586 u16 16),Z4670,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z5458,Z1425,Z1425⟩,⟨Z2255,Z6204,Z2255,Z2255⟩⟩,⟨⟨(R Z162 u20 20),Z3691,(R Z7131 u116 116),(R Z162 u20 20)⟩,⟨(R Z957 u20 20),Z4859,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1556 29),Z5611,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z4016,(R (R Z7414 u16 16) u80 80),Z299⟩,⟨Z1147,Z5023,Z1147,Z1147⟩,⟨(R Z1813 u103 103),(R (R Z5790 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2868 120),Z6498,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z486,(R (R Z4338 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),Z486⟩,⟨(R u93 Z1299 93),Z5213,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6664 u116 116),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z6944 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4755,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1456 84),Z5489,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6242,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u84 Z183 84),Z3773,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z1020 84),Z4907,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6386,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4082,(R (R Z7430 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1830,Z5842,Z1830,Z1830⟩,⟨(R u49 Z2895 49),(R Z6546 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z506,Z4404,Z7639,Z506⟩,⟨Z1332,Z5242,Z1332,Z1332⟩,⟨(R Z2078 u103 103),Z6090,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z3258 u111 111),(R Z6741 u108 108),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z6995 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4777,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,Z6282,Z2475,Z2475⟩⟩,⟨⟨Z255,Z3847,(R (R Z7297 u16 16) u80 80),Z255⟩,⟨Z1065,(R (R Z4958 u39 39) u103 103),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5697,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6424 u108 108),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4158 u39 39) u103 103),(R (R (R Z7447 u16 16) u80 80) u116 116),(R Z379 u16 16)⟩,⟨Z1204,Z5122,Z1204,Z1204⟩,⟨(R (R Z1869 u108 108) u116 116),Z5982,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u124 Z2976 124),(R Z6578 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,Z4514,(R Z7675 u116 116),Z541⟩,⟨Z1356,(R (R Z5277 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2170,Z6130,Z2170,Z2170⟩,⟨Z3318,(R (R Z6788 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R (R Z7072 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),Z4825,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3881,(R (R Z7398 u16 16) u80 80),Z283⟩,⟨Z1116,Z4990,Z1116,Z1116⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨Z2770,Z6462,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4222 u39 39) u103 103),(R (R Z7465 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1241,(R (R Z5157 u39 39) u103 103),Z1241,Z1241⟩,⟨Z1954,Z6016,Z1954,Z1954⟩,⟨(R u124 Z3031 124),Z6614,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,(R (R Z4591 u39 39) u103 103),(R Z7734 u108 108),Z560⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨Z3385,(R Z6849 u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z6931 u64 64),(R u65 Z21 65)⟩,⟨Z593,Z4733,Z593,Z593⟩,⟨Z1442,(R (R Z5465 u39 39) u103 103),Z1442,Z1442⟩,⟨(R Z2266 u60 60),(R Z6212 u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z166 u20 20),Z3712,(R (R Z7162 u64 64) u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z967 84),(R (R Z4868 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1566 29),Z5624,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4023,(R (R Z7418 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1152,(R (R Z5031 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨(R u120 Z2875 120),(R Z6512 u116 116),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z492,Z4350,(R (R Z7486 u16 16) u80 80),Z492⟩,⟨Z1310,Z5223,Z1310,Z1310⟩,⟨Z2043,Z6066,Z2043,Z2043⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6678,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z6959,(R u1 Z38 1)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z4760 u39 39) u103 103),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1468 29),Z5502,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3797,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1027 84),Z4915,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1628 u64 64),(R (R Z5672 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),Z6394,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z4118,(R (R Z7434 u16 16) u80 80),Z356⟩,⟨Z1190,Z5095,Z1190,Z1190⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R u113 Z2927 113),Z6554,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,Z4430,(R Z7646 u116 116),Z510⟩,⟨Z1343,(R (R Z5250 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3263 u111 111),Z6766,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R Z7003 u116 116),(R u65 Z70 65)⟩,⟨Z830,Z4803,Z830,Z830⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6294 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z261,Z3857,(R (R (R Z7301 u16 16) u80 80) u116 116),Z261⟩,⟨(R u93 Z1082 93),Z4965,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5710,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2705 u37 37) u61 61),Z6432,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩⟩,⟨⟨Z385,Z4166,(R (R (R Z7452 u16 16) u64 64) u80 80),Z385⟩,⟨(R (R Z1224 u20 20) u56 56),Z5132,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z1917 109),Z5990,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2997 u126 126),Z6586,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,Z4526,(R Z7684 u64 64),Z545⟩,⟨Z1360,(R (R Z5286 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z3324,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R (R Z7076 u16 16) u80 80) u116 116),(R u65 Z118 65)⟩,⟨(R u84 Z921 84),Z4831,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5576,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2515 113),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z287,Z3978,(R (R Z7402 u16 16) u80 80),Z287⟩,⟨Z1124,Z4996,Z1124,Z1124⟩,⟨Z1760,Z5754,Z1760,Z1760⟩,⟨(R Z2785 u126 126),(R Z6470 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z447 65)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z5165 u39 39) u103 103),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z1962,Z6024,Z1962,Z1962⟩,⟨(R u124 Z3035 124),(R (R Z6630 u108 108) u116 116),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4598,(R Z7747 u64 64),Z564⟩,⟨Z1402,Z5434,Z1402,Z1402⟩,⟨(R (R Z2236 u108 108) u111 111),Z6180,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3399,(R Z6857 u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R (R Z6935 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z4738,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),Z5475,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2315 109),Z6220,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3730,Z7177,(R u84 Z175 84)⟩,⟨(R u84 Z971 84),(R (R Z4877 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1580 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z4050,(R (R (R Z7422 u16 16) u64 64) u80 80),Z332⟩,⟨Z1158,Z5041,Z1158,Z1158⟩,⟨Z1822,Z5810,Z1822,Z1822⟩,⟨(R u120 Z2882 120),Z6524,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z498,Z4374,(R Z7577 u64 64),Z498⟩,⟨Z1321,Z5229,Z1321,Z1321⟩,⟨(R u120 Z2068 120),(R Z6074 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6704,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R Z6970 u64 64),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z4769,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5516,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u47 (R u45 Z2383 45) 47),Z6260,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R Z7250 u108 108),(R u1 Z200 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4923,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5680 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z4132,(R (R (R Z7438 u16 16) u80 80) u116 116),Z363⟩,⟨Z1195,Z5106,Z1195,Z1195⟩,⟨Z1838,Z5964,Z1838,Z1838⟩,⟨Z2942,Z6562,Z2942,Z2942⟩⟩,⟨⟨Z519,Z4446,(R Z7659 u64 64),Z519⟩,⟨Z1348,(R (R Z5260 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2136,(R (R Z6110 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u120 Z3298 120),(R (R Z6780 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7021 u64 64) u108 108),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4812,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5546,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z268,Z3873,Z7323,Z268⟩,⟨Z1095,(R (R Z4971 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1734,Z5724,Z1734,Z1734⟩,⟨Z2731,Z6440,Z2731,Z2731⟩⟩,⟨⟨Z395,Z4186,(R (R Z7456 u16 16) u80 80),Z395⟩,⟨(R u84 Z1232 84),(R (R Z5140 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z4558 u39 39) u103 103),(R Z7698 u108 108),Z550⟩,⟨Z1370,Z5297,Z1370,Z1370⟩,⟨(R Z2186 u108 108),(R Z6146 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R Z6822 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z7080 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z925 84),(R (R Z4841 u39 39) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R (R Z6334 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z291,Z3992,(R (R Z7406 u16 16) u80 80),Z291⟩,⟨Z1137,(R (R Z5004 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1765,(R (R Z5762 u39 39) u103 103),Z1765,Z1765⟩,⟨(R (R Z2810 u39 39) u56 56),Z6478,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z465,Z4315,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z465⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6038,Z1967,Z1967⟩,⟨Z3044,(R Z6640 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z569,(R (R Z4630 u39 39) u103 103),(R Z7769 u108 108),Z569⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R Z2241 u111 111),Z6188,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3433,(R (R Z6873 u64 64) u116 116),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z6894 u108 108),(R u1 Z8 1)⟩,⟨Z580,(R (R Z4648 u39 39) u103 103),(R (R Z7797 u108 108) u116 116),Z580⟩,⟨Z1414,Z5453,Z1414,Z1414⟩,⟨Z2249,Z6198,Z2249,Z2249⟩⟩,⟨⟨Z146,Z3651,(R Z7111 u108 108),Z146⟩,⟨Z936,(R (R Z4851 u39 39) u103 103),Z936,Z936⟩,⟨Z1553,Z5608,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z4010,(R (R Z7411 u16 16) u80 80),Z296⟩,⟨Z1144,Z5014,Z1144,Z1144⟩,⟨Z1800,Z5773,Z1800,Z1800⟩,⟨(R u120 Z2822 120),Z6488,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z475,Z4332,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z475⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6050,Z1972,Z1972⟩,⟨(R u124 Z3091 124),(R Z6658 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R (R (R Z6940 u16 16) u80 80) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4750,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1453 84),(R (R Z5483 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2324 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z180,Z3764,(R (R Z7192 u16 16) u80 80),Z180⟩,⟨(R u84 Z1016 84),Z4897,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6380 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4070,(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z348 u103 103)⟩,⟨Z1169,(R (R Z5065 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1827,(R (R Z5827 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u120 Z2890 120),Z6540,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z503,(R (R Z4392 u39 39) u103 103),(R Z7636 u108 108),Z503⟩,⟨Z1328,Z5238,Z1328,Z1328⟩,⟨(R u120 Z2073 120),Z6084,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,Z6977,(R u65 Z63 65)⟩,⟨Z724,Z4774,Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z6272 u116 116),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩⟩,⟨⟨Z244,Z3823,(R (R Z7294 u16 16) u80 80),Z244⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨(R Z1657 u80 80),Z5688,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6418,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4151,(R (R Z7444 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1200,Z5114,Z1200,Z1200⟩,⟨(R (R Z1865 u108 108) u116 116),Z5976,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u62 Z2965 62),Z6572,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z536,Z4490,(R (R Z7672 u64 64) u108 108),Z536⟩,⟨Z1353,(R (R Z5269 u39 39) u103 103),Z1353,Z1353⟩,⟨(R (R Z2157 u41 41) u46 46),Z6120,(R (R Z2157 u41 41) u46 46),(R (R Z2157 u41 41) u46 46)⟩,⟨(R u124 Z3309 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R (R Z7069 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z883,Z4819,Z883,Z883⟩,⟨(R u29 Z1502 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3878,(R Z7370 u108 108),Z277⟩,⟨Z1111,(R (R Z4983 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1750,Z5732,Z1750,Z1750⟩,⟨(R Z2757 u56 56),Z6456,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4210,(R (R (R Z7462 u16 16) u80 80) u116 116),(R Z404 u80 80)⟩,⟨(R u84 Z1238 84),Z5150,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z1948 u37 37) u46 46),Z6010,(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R u124 Z3028 124),(R Z6608 u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z557,Z4566,(R (R Z7722 u64 64) u116 116),Z557⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨Z2198,Z6156,Z2198,Z2198⟩,⟨Z3373,(R Z6842 u116 116),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z6917 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4676,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5459,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2257,(R Z6206 u108 108),Z2257,Z2257⟩⟩,⟨⟨Z163,Z3707,(R Z7136 u64 64),Z163⟩,⟨(R Z958 u20 20),(R (R Z4860 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1557 29),Z5612,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,(R (R Z4018 u39 39) u103 103),(R (R Z7415 u16 16) u80 80),Z300⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨(R Z1814 u103 103),(R (R Z5791 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2869 120),Z6500,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z488,(R (R Z4340 u39 39) u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),Z488⟩,⟨Z1304,(R (R Z5214 u39 39) u103 103),Z1304,Z1304⟩,⟨Z1976,Z6060,Z1976,Z1976⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z6666 u116 116),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R (R (R Z6945 u16 16) u64 64) u80 80),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4756,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5493,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2356 109),Z6244,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3793,(R (R Z7197 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z1021 84),Z4911,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1595 93),Z5662,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z6388,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4086,(R (R Z7431 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨Z1831,Z5846,Z1831,Z1831⟩,⟨(R u49 Z2902 49),(R Z6548 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z507,Z4418,(R Z7642 u64 64),Z507⟩,⟨Z1335,Z5246,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3259,(R (R Z6749 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z6996,(R u65 Z67 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4783,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u108 108) u111 111),Z6284,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩⟩,⟨⟨Z256,Z3850,(R (R Z7298 u16 16) u80 80),Z256⟩,⟨(R u93 Z1070 93),Z4959,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6426 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4159 u39 39) u103 103),(R (R Z7448 u16 16) u80 80),Z380⟩,⟨Z1209,Z5129,Z1209,Z1209⟩,⟨(R (R Z1870 u108 108) u116 116),Z5984,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u124 Z2986 124),(R Z6580 u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z542,Z4518,(R Z7676 u116 116),Z542⟩,⟨Z1357,Z5279,Z1357,Z1357⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨Z3320,(R (R Z6789 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R (R Z7073 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4827,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1506 29),Z5567,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z284,(R (R Z3943 u39 39) u103 103),(R (R Z7399 u16 16) u80 80),Z284⟩,⟨Z1117,Z4992,Z1117,Z1117⟩,⟨Z1755,Z5742,Z1755,Z1755⟩,⟨(R u120 Z2772 120),Z6464,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4223 u39 39) u103 103),(R (R Z7466 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u120 Z1242 120),Z5159,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1956,Z6018,Z1956,Z1956⟩,⟨(R u124 Z3032 124),Z6616,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,(R (R Z4592 u39 39) u103 103),(R Z7740 u64 64),Z561⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨Z3393,(R Z6850 u116 116),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z6932 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z594,Z4734,Z594,Z594⟩,⟨(R u124 Z1443 124),Z5472,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2267 u60 60),Z6214,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z167 u20 20),Z3715,(R Z7169 u64 64),(R Z167 u20 20)⟩,⟨(R u84 Z968 84),Z4869,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1567 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z6360,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z4026,(R (R Z7419 u16 16) u80 80),Z328⟩,⟨Z1153,(R (R Z5035 u39 39) u103 103),Z1153,Z1153⟩,⟨Z1819,Z5801,Z1819,Z1819⟩,⟨(R u120 Z2876 120),Z6516,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z495,Z4352,(R (R (R Z7487 u16 16) u64 64) u80 80),Z495⟩,⟨Z1311,Z5224,Z1311,Z1311⟩,⟨Z2045,Z6068,Z2045,Z2045⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6680,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z6962,(R u1 Z39 1)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4761,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1469 29),Z5509,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z6254,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z189,Z3799,Z7227,Z189⟩,⟨(R u84 Z1029 84),Z4916,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5674,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6396,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z4122,(R (R Z7435 u16 16) u80 80),Z357⟩,⟨Z1192,Z5096,Z1192,Z1192⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,Z4434,(R Z7651 u64 64),Z511⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6104,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6767,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,Z7004,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5541,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R Z6296 u16 16) u80 80),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z262,Z3861,(R (R Z7305 u16 16) u80 80),Z262⟩,⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,Z5716,Z1712,Z1712⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z4167,(R (R Z7453 u16 16) u80 80),Z386⟩,⟨(R u84 Z1228 84),Z5133,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1920 u103 103),Z5992,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2999,Z6588,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4550,Z7688,Z546⟩,⟨Z1362,(R (R Z5287 u39 39) u103 103),Z1362,Z1362⟩,⟨(R Z2183 u108 108),Z6140,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R (R Z7077 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z922 84),Z4833,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5580,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2517 113),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3983,(R (R Z7403 u16 16) u80 80),Z288⟩,⟨Z1133,Z4997,Z1133,Z1133⟩,⟨Z1761,Z5755,Z1761,Z1761⟩,⟨Z2787,(R Z6472 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z455,Z4236,(R (R (R Z7470 u16 16) u80 80) u108 108),Z455⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5166 u39 39) u103 103),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨Z3037,(R (R Z6632 u108 108) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z565,Z4618,(R (R Z7748 u108 108) u116 116),Z565⟩,⟨Z1406,(R (R Z5435 u39 39) u103 103),Z1406,Z1406⟩,⟨(R (R Z2237 u108 108) u111 111),Z6182,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3413,(R Z6862 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R (R Z6936 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4740,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5476,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3756,(R (R Z7188 u16 16) u80 80),Z176⟩,⟨(R u84 Z972 84),(R (R Z4878 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1581 93),Z5632,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2574 u116 116),Z6368,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z334,Z4051,(R (R Z7423 u16 16) u80 80),Z334⟩,⟨Z1160,Z5046,Z1160,Z1160⟩,⟨Z1823,(R (R Z5817 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u120 Z2886 120),Z6528,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z499,Z4378,(R Z7605 u108 108),Z499⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨Z2069,(R Z6076 u108 108),Z2069,Z2069⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6713,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6973,(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4770,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u47 (R u45 Z2385 45) 47),Z6264,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7258 u108 108),(R u65 Z221 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4926,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1650,(R (R Z5681 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z4134,(R (R Z7440 u16 16) u80 80),Z365⟩,⟨Z1196,(R (R Z5107 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1845,Z5968,Z1845,Z1845⟩,⟨Z2946,Z6564,Z2946,Z2946⟩⟩,⟨⟨Z522,Z4450,(R (R Z7667 u108 108) u116 116),Z522⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u120 Z3299 120),(R (R Z6781 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R Z7030 u64 64),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4814,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),Z5550,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z270,Z3874,(R Z7336 u108 108),Z270⟩,⟨Z1102,Z4972,Z1102,Z1102⟩,⟨Z1735,(R (R Z5725 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2734,Z6442,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4194,(R (R Z7457 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1233 84),Z5142,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨(R Z3022 u60 60),(R Z6600 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z551,(R (R Z4559 u39 39) u103 103),(R Z7699 u116 116),Z551⟩,⟨Z1374,Z5298,Z1374,Z1374⟩,⟨Z2187,(R Z6148 u116 116),Z2187,Z2187⟩,⟨Z3352,(R Z6828 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z926,Z4844,Z926,Z926⟩,⟨(R u93 Z1531 93),Z5597,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z3994,(R (R Z7407 u16 16) u80 80),Z292⟩,⟨Z1138,Z5005,Z1138,Z1138⟩,⟨(R Z1786 u39 39),(R (R Z5763 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u120 Z2815 120),Z6480,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z470,Z4318,(R (R (R Z7474 u16 16) u80 80) u116 116),Z470⟩,⟨(R u29 Z1261 29),Z5177,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R (R Z6042 u16 16) u80 80),Z1968,Z1968⟩,⟨Z3051,(R Z6644 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z573,(R (R Z4631 u39 39) u103 103),(R Z7770 u116 116),Z573⟩,⟨Z1410,Z5445,Z1410,Z1410⟩,⟨Z2243,Z6190,Z2243,Z2243⟩,⟨Z3434,(R (R Z6886 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36856 ok36856)
