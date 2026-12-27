import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555359906676926) (lf 9002686725987477143566) (lf 57349)) (node (lf 57727649128457) (lf 105564055535656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187618913452080) (lf 864786790262095912) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1122313) (lf 3309873) (lf 8560027923010472411158) (lf 1122313)) (node (lf 8781442908838841073806) (lf 112163272900684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130517867491098672) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 8781541981979301953572) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 15033172008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632502292552) (lf 1080969471739166784) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9372026984762366017710) (lf 15570526312) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15101075613) (lf 10940022812) (lf 107764488110136) (lf 15101075613)) (node (lf 499755) (lf 112163608428616) (lf 499755) (lf 499755)) (node (lf 15034138824) (lf 16845438984) (lf 15034138824) (lf 15034138824)) (node (lf 1103514964915290292) (lf 828737105475076104) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335435) (lf 3383707) (lf 9076545759876487626766) (lf 1335435)) (node (lf 26941055082509) (lf 783720904101576748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 918844280247222312) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130531059885998102) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3440961) (lf 828744802056470550) (lf 13624254603)) (node (lf 91882494649641645491191848) (lf 963886881576763476) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 128107132035209) (lf 7822320302841473335342) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 1130531062167699512) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136348821) (lf 3309929) (lf 7305739406784581795878) (lf 117110136348821)) (node (lf 101717107957927) (lf 11543707692) (lf 101717107957927) (lf 101717107957927)) (node (lf 102158438002440724053245970) (lf 1144026463994495052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 6051171642093026263048) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29140078370853) (lf 12885450816) (lf 1071957873766793272) (lf 29140078370853)) (node (lf 1466539) (lf 139651667968076) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 936833944040112140) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 9076734907762302648328) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8560226076996030562318) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 95668451344430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670172895966150788) (lf 1144026463994478632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3457353) (lf 130851950936086) (lf 95118293049477)) (node (lf 12148170899) (lf 131954482544752) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1130534361507938372) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145159) (lf 3457393) (lf 11140956198) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 1135039055815180400) (lf 14295916741) (lf 14295916741)) (node (lf 7852679251) (lf 9076473698983914684424) (lf 7852679251) (lf 7852679251))) (node (node (lf 25841275035655) (lf 16107044899) (lf 130855037943876) (lf 25841275035655)) (node (lf 8389107741) (lf 14362280022) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264583224) (lf 6051207673089068548108) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 96766955749396) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1080969471201927232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8486466154191170060422) (lf 139646433427496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099005867796758692) (lf 1044926383417786406) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 9002803831672416895012) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 117658213859356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465414) (lf 900819989085880374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 13288562758) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1286173) (lf 3219847) (lf 8781587024572645507120) (lf 1286173)) (node (lf 66524816023605) (lf 116560447045686) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134471) (lf 1130504670667014152) (lf 14430134471) (lf 14430134471)) (node (lf 66528305913909) (lf 747672312182259720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 22542605918217) (lf 900827138327379996) (lf 9076870055333542608976) (lf 22542605918217)) (node (lf 4228309039) (lf 6641602571436743295004) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 828739304498331660) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 6493992582353198022670) (lf 548871)) (node (lf 3154468875) (lf 109964249595944) (lf 3154468875) (lf 3154468875)) (node (lf 12953559217) (lf 864790088797028392) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 10403086356) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205152082650513412) (lf 3424565) (lf 90170020102166) (lf 9740205152082650513412)) (node (lf 1450033) (lf 1080976073842098252) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 9371864818334892130348) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 138000521330736) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3490145) (lf 9076843009546522525732) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 17046683688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 963880277192065096) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 138005084799084) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033958556) (lf 1597480) (lf 8781541992974418231352) (lf 15033958556)) (node (lf 1007679) (lf 123158724870216) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 698140415009931276) (lf 761931) (lf 761931)) (node (lf 66528440377431) (lf 7305793433487435923464) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 8560081961807954444302) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 918828887084204067) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926090784102505085681668) (lf 1008916274136809512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1107970730551590934) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 101165136543766) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 1135023662652096579) (lf 106114751783085) (lf 106114751783085)) (node (lf 99740291179273090748661770) (lf 9371846805035894243374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 1130538758749208632) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087049461892) (lf 3195245) (lf 8781478932684030279718) (lf 954862087049461892)) (node (lf 105015777091735) (lf 100067235512366) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 1080976068808933452) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 8559928836122088685576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88255274414891845003001860) (lf 13691543628) (lf 134152767569976) (lf 88255274414891845003001860)) (node (lf 2056363) (lf 16107044942) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 85221547278348) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 9530343438) (lf 10000375941)) (node (lf 846771849111306380) (lf 954870335466537012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834057990151) (lf 8053702696) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 1130534359360454692) (lf 7852630117) (lf 7852630117))) (node (node (lf 774704907278172292) (lf 3490125) (lf 6494001601647080685604) (lf 774704907278172292)) (node (lf 16308920467) (lf 1144052852273938499) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 7527136372163099492404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 13154345028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870385950048390) (lf 3277173) (lf 7674674293757002055728) (lf 963870385950048390)) (node (lf 1515577) (lf 12080234548) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 698136016694919176) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 6789140484234552836104) (lf 16443662547) (lf 16443662547))) (node (node (lf 88859811120685952352403462) (lf 1335416) (lf 1044943972449714246) (lf 88859811120685952352403462)) (node (lf 16980123837) (lf 15033368672) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130504671069667342) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 6493992581253686394892) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 107762072190996) (lf 4765048839)) (node (lf 105015240155303) (lf 1135012670153392192) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 7822203208151649861676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567))) (node (node (lf 11678113930) (lf 3359063) (lf 8560118002699601379364) (lf 11678113930)) (node (lf 101716973740181) (lf 138548935098396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 918834387595395126) (lf 1712209) (lf 1712209)) (node (lf 61029808201775) (lf 138002668814416) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10537312397) (lf 3441021) (lf 8781695110963702595632) (lf 10537312397)) (node (lf 4362543145) (lf 12214796342) (lf 4362543145) (lf 4362543145)) (node (lf 14430036119) (lf 1130512367248523272) (lf 14430036119) (lf 14430036119)) (node (lf 112434676557187077582389300) (lf 6789194527430081380360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 57727649128487) (lf 954870333855924252) (lf 1071984262045859944) (lf 57727649128487)) (node (lf 8523341871) (lf 7896125283639350624284) (lf 8523341871) (lf 8523341871)) (node (lf 778327) (lf 16845488142) (lf 778327) (lf 778327)) (node (lf 139104999932092) (lf 8560181039900245147660) (lf 139104999932092) (lf 139104999932092))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781388847497343172622) (lf 1204357)) (node (lf 15772000427) (lf 131952334995496) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 1135006070465789992) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1130494776001740822) (lf 843877) (lf 843877))) (node (node (lf 109960357789828) (lf 3506487) (lf 6789194535126662774806) (lf 109960357789828)) (node (lf 35737416622121) (lf 116561319460942) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027399365) (lf 7822239238048180518958) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 1130538758212337712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5704687637) (lf 3195235) (lf 6789194543922755797030) (lf 5704687637)) (node (lf 65424767508519) (lf 105564659515436) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 963880279473832008) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946225) (lf 1130538762373087342) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 319523) (lf 11677319203) (lf 8781587028970692018232) (lf 319523)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 12765696389844770111562) (lf 1130494775330652172) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511223) (lf 9076680864566774104072) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 7305739393590442262542) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 107213927071788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747322053) (lf 1144024264971190312) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888517) (lf 3260741) (lf 108861718052886) (lf 24740957888517)) (node (lf 105564995961004) (lf 117655797940291) (lf 105564995961004) (lf 105564995961004)) (node (lf 1679437) (lf 1080959575597367342) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1130512371275055172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 188423) (lf 3342701) (lf 8560181054193896308774) (lf 188423)) (node (lf 135802102669463) (lf 11677581358) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 1135023662652096590) (lf 64327135158293) (lf 64327135158293)) (node (lf 132506789224625) (lf 8559955857719852957704) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125905692565637) (lf 1597518) (lf 108864805060676) (lf 125905692565637)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 1144050111280234678) (lf 1098953083654602760) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 26941189316623) (lf 1135006070465912884) (lf 26941189316623) (lf 26941189316623)) (node (lf 98531217821735768159698950) (lf 1135023662652096552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1130500274633703462) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 747687705345048612) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 95667980976156) (lf 29140480991253) (lf 29140480991253)) (node (lf 990906280989720716) (lf 7896125296833490157620) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792429645) (lf 1044943975603830854) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3825393673) (lf 3277175) (lf 9076626843361478115376) (lf 3825393673)) (node (lf 35737953558569) (lf 131953475846196) (lf 35737953558569) (lf 35737953558569)) (node (lf 65427317907527) (lf 1130485978969063432) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056519836713138) (lf 8781388844198808289288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005875298439) (lf 16912449603) (lf 134153707094086) (lf 127005875298439)) (node (lf 12684992669) (lf 138554572243056) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 8560027917512914272268) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 1044916484659019796) (lf 13355786375)) (node (lf 131404458762415) (lf 918844288233209928) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3490135) (lf 101166076067876) (lf 1543675923)) (node (lf 103916265447589) (lf 12080021544) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 8265105215404137693238) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 1130538760359821392) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832345229) (lf 3359103) (lf 9076870037741356564528) (lf 14832345229)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 792708308456046600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31339370061861) (lf 1134992876326379548) (lf 16375513196) (lf 31339370061861)) (node (lf 17114341567) (lf 900814488306286632) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1130494775867523092) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 127552744914956) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7305658328797149446158) (lf 1204359)) (node (lf 1417261) (lf 138549404860456) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 100063611633704) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130504671606538262) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3522875) (lf 7231952421693516349462) (lf 5033271307)) (node (lf 62125695672361) (lf 13087211598) (lf 62125695672361) (lf 62125695672361)) (node (lf 13490495625) (lf 9297978763947629002798) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 1130511270958104632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525670547) (lf 3342691) (lf 792724801130463270) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 116559775957036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898653896) (lf 9372081006510169096264) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 16846323828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 13087703092) (lf 1044936275868319800) (lf 1368227)) (node (lf 1564851) (lf 123158993305676) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 882790748511567884) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 891787500258377736) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 9076626824669780443150) (lf 4630618117)) (node (lf 103915728511141) (lf 1135014320024813612) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172896167502018) (lf 1008918473160097832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 1044917584170647574) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1144031961552699459) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 1130531062973005892) (lf 7315742795) (lf 7315742795))) (node (node (lf 5838921751) (lf 3285391) (lf 8781587019075087368230) (lf 5838921751)) (node (lf 135802505322663) (lf 131953073193006) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200348022960848916) (lf 9298239993616737894484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507124760752) (lf 7231799291609604079624) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1026919682161262724) (lf 14362001475) (lf 114362363281476) (lf 1026919682161262724)) (node (lf 4094074909) (lf 138552693194836) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 698140415144149006) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393833) (lf 135249057988616) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8560027921910960783380) (lf 1543577607)) (node (lf 61026049777679) (lf 900827140743299136) (lf 61026049777679) (lf 61026049777679)) (node (lf 127008023044231) (lf 131949449314344) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 1130511269750145062) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301723147) (lf 3293521) (lf 7231916400593078714404) (lf 5301723147)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 9371900851529957670964) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 1130534361642156102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 153935386148872) (lf 3424633) (lf 8560181059691454447664) (lf 153935386148872)) (node (lf 66524279136297) (lf 105565330604086) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248672278) (lf 1130494775062216712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 6789149491433807593480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1035927981061849222) (lf 17047249022) (lf 9076843033735778336848) (lf 1035927981061849222)) (node (lf 4362592311) (lf 139654889193596) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1130531059349127182) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347548) (lf 96766418878476) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 6125057705276382412822) (lf 11208417415)) (node (lf 131404458746023) (lf 109964249989192) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874249) (lf 819749698234925100) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 882802294390292528) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3440987) (lf 9002893903664964468772) (lf 12013707411)) (node (lf 134702591025301) (lf 13690830888) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 7896125303430559924288) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 1071984265065775208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 157236471185422) (lf 3473791) (lf 7305793459875714990136) (lf 157236471185422)) (node (lf 12886417590) (lf 131954281152576) (lf 12886417590) (lf 12886417590)) (node (lf 15101239497) (lf 1098963530357309448) (lf 15101239497) (lf 15101239497)) (node (lf 134705544077493) (lf 7231952413996934955016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57728185999397) (lf 94568939094056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 94566053412904) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130511268542185492) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 6124994650483552600078) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 9076473702282449567758) (lf 90117)) (node (lf 57728185999369) (lf 109955994943523) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575609) (lf 900815587817930792) (lf 12953575609) (lf 12953575609)) (node (lf 193520556818512) (lf 1130531059751780372) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2751537159) (lf 3277107) (lf 738672809508896790) (lf 2751537159)) (node (lf 8781505959783715651726) (lf 954875284275494988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 8265060173910305767468) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1044931880975925296) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3408225) (lf 108862657576996) (lf 1220629)) (node (lf 9002857885867424759956) (lf 16107044904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716465226540220488) (lf 1144019866925072448) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 16846225512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1573020) (lf 10469531676) (lf 7674737348549831868472) (lf 1573020)) (node (lf 1007677) (lf 13422411848) (lf 1007677) (lf 1007677)) (node (lf 15034122440) (lf 698136016963354636) (lf 15034122440) (lf 15034122440)) (node (lf 1135041811574325428) (lf 8781478916191355863048) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1597579) (lf 3178761) (lf 91268994875406) (lf 1597579)) (node (lf 59926672416805) (lf 878297596391964716) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 109956397858856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 137998776500246) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3473729) (lf 8781478923887937257494) (lf 11476787339)) (node (lf 11216124826914795126824) (lf 1008922877850550356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15638012041) (lf 7896107279136445759534) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487591464) (lf 138001058201656) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 810733704834072708) (lf 3342697) (lf 7674674288259443916838) (lf 810733704834072708)) (node (lf 101717107957911) (lf 138550008840236) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 9298113888429124780108) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992432) (lf 6124958618387998687240) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 29140078338053) (lf 13087801408) (lf 12348915768) (lf 29140078338053)) (node (lf 1466523) (lf 14227767374) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1130517865075179532) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 114358336749576) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 114358739402766) (lf 10000343173)) (node (lf 846773498580123812) (lf 1135014320159031342) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1630279) (lf 116553870327848) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1044925283906158628) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3162443) (lf 9076897045045469675542) (lf 112710479093893)) (node (lf 16308936883) (lf 1135039060579942512) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 7527091336166825705524) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764498567338) (lf 1130537660042870852) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 100065692762246) (lf 3482023) (lf 130853024677926) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 105565196386356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416773) (lf 85221278965768) (lf 16443416773) (lf 16443416773)) (node (lf 7852679219) (lf 82472499068936) (lf 7852679219) (lf 7852679219))) (node (node (lf 56628003282983) (lf 16107462768) (lf 8560226107782356140102) (lf 56628003282983)) (node (lf 12953559221) (lf 138552827412566) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 792718756098211854) (lf 6241755165) (lf 6241755165)) (node (lf 1693419988264484920) (lf 6789077436038792790028) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 7674674278363839266836) (lf 4764852231)) (node (lf 97318524510375) (lf 105564055994432) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035945575395639430) (lf 1144052852273938472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455))) (node (node (lf 95667109314694) (lf 3424597) (lf 96768029491236) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100948774286038799349235726) (lf 9298059833138968330294) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 16845946950) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1279072875734867988) (lf 3375485) (lf 9076734929752535203888) (lf 1279072875734867988)) (node (lf 3825639465) (lf 117659958689846) (lf 3825639465) (lf 3825639465)) (node (lf 16577650899) (lf 882790748243132424) (lf 16577650899) (lf 16577650899)) (node (lf 68727329300533) (lf 8781397851398063046664) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 57727112241189) (lf 918841536836894748) (lf 130855843250256) (lf 57727112241189)) (node (lf 516151) (lf 7527046286976412385308) (lf 516151) (lf 516151)) (node (lf 794719) (lf 1130537656418992142) (lf 794719) (lf 794719)) (node (lf 139105000128732) (lf 9076626823570268815372) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 6789140487533087719438) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 112155286634531) (lf 7181033515) (lf 7181033515)) (node (lf 12953526449) (lf 900818886352863272) (lf 12953526449) (lf 12953526449)) (node (lf 1843421) (lf 16845537300) (lf 1843421) (lf 1843421))) (node (node (lf 9195012228) (lf 3506485) (lf 6494001593950499291158) (lf 9195012228)) (node (lf 26941189365801) (lf 112163273244748) (lf 26941189365801) (lf 26941189365801)) (node (lf 15638012103) (lf 9298113870836938735660) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 1071953478740197424) (lf 15503777959) (lf 15503777959))) (node (node (lf 3557007381) (lf 3514795) (lf 127554355527716) (lf 3557007381)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 1080973869248528456) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1269868) (lf 1974385) (lf 1974385))) (node (node (lf 1835200) (lf 11544059948) (lf 108863999754296) (lf 1835200)) (node (lf 417835) (lf 131954818023496) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 1130485979237498892) (lf 1007709) (lf 1007709)) (node (lf 66528440377399) (lf 7674728314962298044424) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 1089541) (lf 3326217) (lf 8781442890692871716878) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 918828892922937388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 1080973869248479272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1130538756467507222) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3178821) (lf 8560172038198548529174) (lf 1155085)) (node (lf 132503030849709) (lf 1135023667417153620) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772262603) (lf 918829986730311726) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 12349300792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954862087519248516) (lf 3244397) (lf 9002839861568947552294) (lf 954862087519248516)) (node (lf 135802505339063) (lf 105564793733166) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 639585921125171208) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274414894044026257412) (lf 13690830915) (lf 135252279214136) (lf 88255274414894044026257412)) (node (lf 2056347) (lf 983118) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 137998105411596) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 130851414065166) (lf 11074117765)) (node (lf 846773498580074636) (lf 963877534721294388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 98530627489893313900199942) (lf 138546787237928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 11007123492) (lf 7315693637) (lf 7315693637))) (node (node (lf 918820095354028164) (lf 3359055) (lf 6789149506826970382372) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 936861435992506508) (lf 864790092555223092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 16845930564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117659959222406) (lf 3309941) (lf 8560118009296671146032) (lf 117659959222406)) (node (lf 35737953558581) (lf 116560312827956) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130481580922486792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 7305649318299359805448) (lf 16443662515) (lf 16443662515))) (node (node (lf 100617059360903) (lf 983107) (lf 8781695123058330501190) (lf 100617059360903)) (node (lf 12685058221) (lf 138553498501216) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 6789140486433576091660) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 108861583835156) (lf 9597689991)) (node (lf 97318524477583) (lf 1135012667535679552) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 783720901215895596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535))) (node (node (lf 11678113926) (lf 3408215) (lf 828752498637864996) (lf 11678113926)) (node (lf 99517816152213) (lf 139648446742556) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 9298077847537477845046) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 1130534362313244752) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12684861589) (lf 3473789) (lf 127555160834096) (lf 12684861589)) (node (lf 66524816023593) (lf 138550679928886) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577650839) (lf 936833943771676680) (lf 16577650839) (lf 16577650839)) (node (lf 112434528969722038816768052) (lf 7305703361494888349704) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31338833174537) (lf 963856087936163868) (lf 15570141288) (lf 31338833174537)) (node (lf 1040447) (lf 918820093944234012) (lf 1040447) (lf 1040447)) (node (lf 8523604047) (lf 1130485979774369812) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054572732) (lf 114358605185036) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 90169483231246) (lf 1335429)) (node (lf 11745452171) (lf 131954482479144) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 900819985864507432) (lf 581699) (lf 581699)) (node (lf 876645) (lf 792718756635082774) (lf 876645) (lf 876645))) (node (node (lf 13422895238) (lf 3359035) (lf 7674638250666331865110) (lf 13422895238)) (node (lf 62125695688745) (lf 117653516173379) (lf 62125695688745) (lf 62125695688745)) (node (lf 128107132035269) (lf 7896026214343152943150) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 11812429872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004465157) (lf 3228003) (lf 7305703377987562766374) (lf 29139004465157)) (node (lf 65424767508503) (lf 109962706092076) (lf 65424767508503) (lf 65424767508503)) (node (lf 131955422757064) (lf 1080973869785677896) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 16846274670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 11678277678) (lf 9002947957855609290808) (lf 352291)) (node (lf 1548459) (lf 13690847308) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037)) (node (lf 66528440279127) (lf 107761266884616) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 7674674275065304383502) (lf 4630585349)) (node (lf 97318390292645) (lf 1080971124496269356) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840344261) (lf 112155421147176) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3293509) (lf 8560226081394077073430) (lf 42334217805837)) (node (lf 131953275027628) (lf 117660831383638) (lf 131953275027628) (lf 131953275027628)) (node (lf 59928820162629) (lf 95665565319214) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582792) (lf 936856485035114564) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 450583) (lf 3162479) (lf 8781541983078813581350) (lf 450583)) (node (lf 100617327796375) (lf 116559910174766) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 1008923970718318670) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124957392) (lf 81372987424776) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 810742502000967812) (lf 14227767363) (lf 8560226106682844512324) (lf 810742502000967812)) (node (lf 4362575901) (lf 123159530176596) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 9127690248) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 6789140490831622602772) (lf 13221798021)) (node (lf 61026184060967) (lf 1144021519816441908) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023060679) (lf 117655797940264) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 828753601303609382) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707908) (lf 3178833) (lf 9002758795676143108132) (lf 918828892453707908)) (node (lf 64324987412517) (lf 98966515908636) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523139655) (lf 8855355988668131672116) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792429613) (lf 1130531063107223622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825377289) (lf 3309943) (lf 101166881374256) (lf 3825377289)) (node (lf 4362543159) (lf 12080578612) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 9002749773083725561864) (lf 2007157) (lf 2007157))) (node (node (lf 819750800901554310) (lf 16913031292) (lf 135253218738246) (lf 819750800901554310)) (node (lf 16980091053) (lf 139654083887216) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 8781388846397831544844) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 127553281785876) (lf 10134610055)) (node (lf 131403519221903) (lf 109964249645128) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 8855247897879028072492) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 16845684774) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 3539287) (lf 7305793448880598712356) (lf 3422740499)) (node (lf 103916265447573) (lf 12214255656) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434569) (lf 1080963974181027894) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090799) (lf 13959913552) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 130853695766576) (lf 8117414155484147122316)) (node (lf 105565532897460) (lf 12885540928) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101255893) (lf 137997836976136) (lf 15101255893) (lf 15101255893)) (node (lf 139104664461525) (lf 8781442887394336833544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26940786647049) (lf 1135014318951071772) (lf 16509747308) (lf 26940786647049)) (node (lf 12819292335) (lf 918828887084204072) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 792718756500865044) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 9396125708) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 7674593210272011567118) (lf 1335431)) (node (lf 59926672416811) (lf 138551552344104) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630403) (lf 1144014369366392872) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1130511268676403222) (lf 942187) (lf 942187))) (node (node (lf 9814001136676590682123) (lf 3350935) (lf 7305739397988488773654) (lf 9814001136676590682123)) (node (lf 62126769446957) (lf 138551552344142) (lf 62126769446957) (lf 62126769446957)) (node (lf 128106595131529) (lf 9371765740242601426990) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 891813891691561016) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 117110136283283) (lf 3178857) (lf 8781442903887011250214) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 117659287601196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 963882476215320652) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 16846340214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 12215148598) (lf 8781695115361749106744) (lf 1400995)) (node (lf 1564843) (lf 131955086458956) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130511268005314572) (lf 1810587) (lf 1810587)) (node (lf 65428660084791) (lf 108860778528776) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 101164599672846) (lf 2483200005)) (node (lf 97318390243469) (lf 1144021519279570988) (lf 97318390243469) (lf 97318390243469)) (node (lf 7822338331541218279556) (lf 1080976068271767592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 882795697320525860) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3227975) (lf 127553416003606) (lf 95118293049483)) (node (lf 3691421747) (lf 123158389522528) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 9371900848231422787630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261412394) (lf 107762542280772) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838659591) (lf 3309935) (lf 114360350015526) (lf 5838659591)) (node (lf 135801968320663) (lf 11677925422) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879316) (lf 9372026969911710318676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 7674521149379438624776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8412526040113556504708) (lf 15033172003) (lf 9076843027138708570180) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 139652204838996) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393785) (lf 6789041407241773760524) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 90169885884436) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 105558351306816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1035945575462789314) (lf 1135039055815114792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863536651) (lf 3342673) (lf 8560081973902582349860) (lf 43433863536651)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 43435743043599) (lf 9298239976024551850036) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1130537660177088582) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 3449251) (lf 108863462883376) (lf 1286299)) (node (lf 8120639543) (lf 109963377180726) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419007622332438) (lf 792718755695558664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867109) (lf 7305658325498614562824) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8486322024707295297670) (lf 774708756574732316) (lf 127557308317776) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 810733698323644444) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 85221681496078) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 7231952416195958210572) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 6493992586751244533782) (lf 13355901063)) (node (lf 131403384938639) (lf 1135017070347386952) (lf 131403384938639) (lf 131403384938639)) (node (lf 12101532530700077023300) (lf 9371765739143089799212) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 1130511270421233712) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 3473755) (lf 107763145932836) (lf 14161191059)) (node (lf 134702859460757) (lf 639016) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 918839885153534016) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1130534363923857512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 157236471513110) (lf 3506559) (lf 7674728341350577111096) (lf 157236471513110)) (node (lf 12886417588) (lf 12885884992) (lf 12886417588) (lf 12886417588)) (node (lf 123159665344712) (lf 1130537656016338952) (lf 123159665344712) (lf 123159665344712)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 57727112224777) (lf 107213926793256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 1135001672419213352) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 891797948303196180) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678942) (lf 6789077437138304417806) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 82472901722126) (lf 286725)) (node (lf 1400875) (lf 109962102112296) (lf 1400875) (lf 1400875)) (node (lf 12953575601) (lf 954858784151683112) (lf 12953575601) (lf 12953575601)) (node (lf 193520556802128) (lf 137998642282516) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 40134925950981) (lf 3326259) (lf 9002749780780306956310) (lf 40134925950981)) (node (lf 8781505959783715618958) (lf 963882483530252364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399367) (lf 918828890037256236) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1130531061630828592) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946329107) (lf 3440993) (lf 114360215797796) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 983080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078771784) (lf 918844280381472840) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788374702) (lf 130852286480492) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1835164) (lf 13087506460) (lf 8560181064089500958776) (lf 1835164)) (node (lf 516147) (lf 116561655005256) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130481581190922252) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3211529) (lf 6789194530728616263694) (lf 1335443)) (node (lf 59926672416781) (lf 810742501865848876) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412128261) (lf 954873077803057192) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1130534358420930582) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3506497) (lf 9002839852772854530070) (lf 13624270987)) (node (lf 11216124835161333678120) (lf 1080980471888609364) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8560226109437932765320) (lf 8855337970971087274030) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 1130534360702631992) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 954848892909928580) (lf 3457387) (lf 8560118003799113007142) (lf 954848892909928580)) (node (lf 135802102669491) (lf 139649520484396) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 8855401037858544992332) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510795824) (lf 6493893499862860808200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 55528894341157) (lf 13422362659) (lf 9076870042139403075640) (lf 55528894341157)) (node (lf 2056371) (lf 14362001486) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 1044909887589253128) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 1044913186124136462) (lf 11074084997)) (node (lf 792728653582860428) (lf 864790095440904244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834058006599) (lf 117653516173352) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 90170356236324) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3391821) (lf 134150485868566) (lf 112711552835717)) (node (lf 12282388627) (lf 138551552344184) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 7822239241346715402292) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 1130538759554515012) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117657878806662) (lf 3178869) (lf 7231952435987167510576) (lf 117657878806662)) (node (lf 9076653869361651826838) (lf 109963242962996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295802005) (lf 698134917183275016) (lf 14295802005) (lf 14295802005)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 88859811084653856798556166) (lf 16107724912) (lf 936857581392625734) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 139652339056726) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1130500273023090702) (lf 8389369885) (lf 8389369885)) (node (lf 1693419988130267192) (lf 8559964867118130970636) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 9002839851673342902292) (lf 2617434119)) (node (lf 97318524510351) (lf 105561169879104) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 6715398563727063498796) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 91269867864102) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597698182) (lf 3490133) (lf 7231952429390097743908) (lf 9597698182)) (node (lf 93091568025198314593222676) (lf 131951865233436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 9371846809433940754486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 1044949473161969744) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1279072875734867980) (lf 3391869) (lf 114361021104176) (lf 1279072875734867980)) (node (lf 66524279119913) (lf 123157516910646) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967038151) (lf 1130511267736879112) (lf 14967038151) (lf 14967038151)) (node (lf 68727329169461) (lf 9002758780282980319240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31339370061863) (lf 107212853329948) (lf 134154378182736) (lf 31339370061863)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1130538755930636302) (lf 6376054863) (lf 6376054863)) (node (lf 139105000128700) (lf 101164465455116) (lf 139105000128700) (lf 139105000128700))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 7305649321597894688782) (lf 1106053)) (node (lf 11745468587) (lf 112163272884264) (lf 11745468587) (lf 11745468587)) (node (lf 869299194305118384) (lf 954862082686615592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 738675561106538518) (lf 15101305041) (lf 15101305041))) (node (node (lf 109960357789828) (lf 3359031) (lf 9076545764274534137878) (lf 109960357789828)) (node (lf 35737416622125) (lf 1135019269370642508) (lf 35737416622125) (lf 35737416622125)) (node (lf 13490512009) (lf 7527082325669036064814) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 1130534360165761072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5704491029) (lf 3539297) (lf 11006738468) (lf 5704491029)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 1144024264971239496) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 2056300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15033958556) (lf 11543273516) (lf 8560226100085774745656) (lf 15033958556)) (node (lf 11585104751533025017898) (lf 13422755912) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778323) (lf 738675560435449868) (lf 778323) (lf 778323)) (node (lf 69827109511271) (lf 8560172030501967134728) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 872488965) (lf 3391755) (lf 96766553096206) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 918841537910636588) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 109959216431144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 10403102742) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3195205) (lf 107762206408726) (lf 24740957888523)) (node (lf 132504104607919) (lf 1144030862041055299) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758980235) (lf 8855355985369596788782) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 16845832248) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1237015) (lf 3260781) (lf 101166210285606) (lf 1237015)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 1135019264605880396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 8781289765007005958152) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99517413499013) (lf 13691805772) (lf 7674737355146901635140) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 16912449614) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365782) (lf 127552476479496) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 134149948997646) (lf 13221601413)) (node (lf 1433647) (lf 98966986227764) (lf 1433647) (lf 1433647)) (node (lf 98531217785703672605851654) (lf 1080980466318344232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 16845668388) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3408207) (lf 7305658340891777351716) (lf 918828891447050372)) (node (lf 1482805) (lf 10469310492) (lf 1482805) (lf 1482805)) (node (lf 990906280989769868) (lf 7896107282434980642868) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930605) (lf 936857584546742342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675913) (lf 3162487) (lf 828759095707631664) (lf 1543675913)) (node (lf 3825655861) (lf 117659824472116) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275))) (node (node (lf 127005875364007) (lf 1597560) (lf 127556637229126) (lf 127005875364007)) (node (lf 12685058205) (lf 139653010145376) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1130511268139532302) (lf 15101304989) (lf 15101304989)) (node (lf 1007723) (lf 7231862344203410636812) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 8560226080294565445652) (lf 10134560903)) (node (lf 131403519221927) (lf 1135014321366990912) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 9371729710346070769708) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 1098969578946330662) (lf 7986864231) (lf 7986864231))) (node (node (lf 95667109314694) (lf 3424599) (lf 8781478931584518651940) (lf 95667109314694)) (node (lf 134702322573477) (lf 11543085096) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 100063611830326) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 1098992668690514000) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14832345237) (lf 3506557) (lf 1071953475720282160) (lf 14832345237)) (node (lf 8120705081) (lf 139650191573046) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 1130517864806744072) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 7674638242969750470664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 57728185999399) (lf 963877533110681628) (lf 134155988795496) (lf 57728185999399)) (node (lf 12953575607) (lf 783720896249823272) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 738675560972320788) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 1044912086612508684) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 6494001589552452780046) (lf 1597573)) (node (lf 15772016811) (lf 10939727912) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 100060793061416) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1130500273559961622) (lf 827427) (lf 827427))) (node (node (lf 13422895236) (lf 3391803) (lf 9076590800270807924758) (lf 13422895236)) (node (lf 62126769446959) (lf 117660831105102) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912455598217) (lf 8855256906177794457646) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 16845766704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3260771) (lf 7674638259462424887334) (lf 46732801187861)) (node (lf 65424633258007) (lf 112161729380396) (lf 65424633258007) (lf 65424633258007)) (node (lf 131956429430988) (lf 9372026963314640552008) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 1130538762775740532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 417827) (lf 13087653934) (lf 9076734934150581715000) (lf 417827)) (node (lf 1548443) (lf 116561923440716) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 828747552983023628) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 7674737322161552801800) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 8560117990604973473806) (lf 1409392645)) (node (lf 97318390292621) (lf 94568939716652) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713432342661) (lf 954875276826345512) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 792723704772952100) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 9076734915458884042774) (lf 9887652997285959254020)) (node (lf 131954281685166) (lf 1135024762163740739) (lf 131954281685166) (lf 131954281685166)) (node (lf 44535388872717) (lf 8855392014166615818286) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033566408) (lf 1130517868833275972) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 712727) (lf 3211631) (lf 108862791794726) (lf 712727)) (node (lf 135801968418983) (lf 117659421818926) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 1135039055815114830) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957360) (lf 6124994647185017716744) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1026919682631049378) (lf 14228676692) (lf 936856481880997956) (lf 1026919682631049378)) (node (lf 8389140541) (lf 131955623329876) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 10403020812) (lf 6510321741) (lf 6510321741)) (node (lf 1144050110474928310) (lf 130851011411976) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1105927) (lf 3473695) (lf 7231862348601457147924) (lf 1105927)) (node (lf 61026184060943) (lf 1135007169977540662) (lf 61026184060943) (lf 61026184060943)) (node (lf 118210990497927) (lf 1144031961552699432) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1130504672680280102) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3211601) (lf 91270471270436) (lf 1171471)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806791) (lf 9298077846437966217268) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 108862053908550) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 153935386165268) (lf 3342711) (lf 107763951239216) (lf 153935386165268)) (node (lf 66524816023607) (lf 138550545711156) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672326) (lf 1130493675550572552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867123) (lf 90169080578056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1035927981531652258) (lf 17046986878) (lf 1044949470007853136) (lf 1035927981531652258)) (node (lf 16980091037) (lf 16912449656) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1130517865209397262) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 90169349013516) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 9932996628) (lf 11208351879)) (node (lf 96218744414351) (lf 954873085252239432) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 9297969755648862617644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 828759098861748272) (lf 7986798631) (lf 7986798631))) (node (node (lf 5570224147) (lf 3359067) (lf 8560172045895129923620) (lf 5570224147)) (node (lf 101716973625493) (lf 12885426216) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 1135007169977974838) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 16846028880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4228046863) (lf 3408255) (lf 134152230699056) (lf 4228046863)) (node (lf 105565532897460) (lf 116561118134336) (lf 105565532897460) (lf 105565532897460)) (node (lf 14430150857) (lf 1071941932593037320) (lf 14430150857) (lf 14430150857)) (node (lf 139104664461493) (lf 9002803816279254106120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727649128485) (lf 1144000075715338268) (lf 134156391448686) (lf 57727649128485)) (node (lf 17114325175) (lf 954857684640038952) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1130500273425743892) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 8559955861018387841038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 8560036925811680657422) (lf 1597575)) (node (lf 24741897609229) (lf 139648916504616) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 105558351282216) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 891797948437413910) (lf 942147) (lf 942147))) (node (node (lf 9597722763) (lf 3375425) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 62126769446953) (lf 139651063988302) (lf 62126769446953) (lf 62126769446953)) (node (lf 15638077641) (lf 864786794020339758) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487820840) (lf 1130512370469748792) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 99516339626117) (lf 3211625) (lf 9002803832771928522790) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 123156845821996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704933395) (lf 1080976068271784012) (lf 5704933395) (lf 5704933395)) (node (lf 62129722499121) (lf 630578721870413832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1466531) (lf 13087719478) (lf 9003056044246666379320) (lf 1466531)) (node (lf 1564827) (lf 13691191372) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 8560226073697495678984) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 107761669537806) (lf 4630683653)) (node (lf 103915728511117) (lf 864786790463569966) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 112158239719464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1130511269615927332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3293511) (lf 10067214358) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 1135030264486920288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947084) (lf 1135002771931463726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 138001863508036) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3408241) (lf 1044926380263669798) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 1144030862041350228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132506722107568) (lf 8559964864919107715080) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1368103) (lf 15033172035) (lf 127556503011396) (lf 1368103)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 738675560569667598) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 6051198665889813790732) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 792714905525813268) (lf 4764803079)) (node (lf 91277957880799342247591950) (lf 954868679756505152) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 963880284776317062) (lf 1144046255204073512) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301723143) (lf 3293523) (lf 792723701618835492) (lf 5301723143)) (node (lf 64324987297813) (lf 10469621788) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197556239) (lf 864791192066850870) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1130538759688732742) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269907) (lf 3506553) (lf 8560226095687728234544) (lf 1269907)) (node (lf 35737953542185) (lf 112162400469046) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248573974) (lf 1130500272620437512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 7674593206973476683784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940786663461) (lf 878296495806578716) (lf 1071971067906326608) (lf 26940786663461)) (node (lf 532543) (lf 900805692213231644) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 137998239629326) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 7305739392490930634764) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 7231862349700968775702) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 1144024269602144328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614661) (lf 7822320301741961707564) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1130512369932877872) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3539291) (lf 8560181053094384680996) (lf 12013723795)) (node (lf 134702322458773) (lf 14227767336) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1130537662458789992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 157236471513102) (lf 3539327) (lf 8560172056890246201400) (lf 157236471513102)) (node (lf 516157) (lf 138551351017536) (lf 516157) (lf 516157)) (node (lf 15034138836) (lf 1130538755527983112) (lf 15034138836) (lf 15034138836)) (node (lf 1135041812513980596) (lf 7674674271766769500168) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31339370061833) (lf 95668450738216) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702576) (lf 1144008871808172072) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 1130512368053829652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678910) (lf 7305586271203111387150) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 6125057700878335901710) (lf 90119)) (node (lf 3154485291) (lf 109955995164712) (lf 3154485291) (lf 3154485291)) (node (lf 12953559225) (lf 819754091852234792) (lf 12953559225) (lf 12953559225)) (node (lf 1843423) (lf 1130534358286712852) (lf 1843423) (lf 1843423))) (node (node (lf 4899282953) (lf 3391797) (lf 9076536757075279380502) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 1008918479804039244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 9298077842039919706156) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 96767426002992) (lf 16577781959) (lf 16577781959))) (node (node (lf 3556941843) (lf 3473761) (lf 1044925280752042020) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755400) (lf 8855355999663247949896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 138004682096748) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15033958556) (lf 1335336) (lf 891813888537444408) (lf 15033958556)) (node (lf 516139) (lf 117661166649416) (lf 516139) (lf 516139)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 69827109511283) (lf 101164197019656) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1597587) (lf 3227913) (lf 7231916388498450808846) (lf 1597587)) (node (lf 59926403915789) (lf 900827139401121836) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943860034904130) (lf 963880277192015912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1130537656955863062) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3522881) (lf 9076626829067826954262) (lf 13624500363)) (node (lf 11216124835161333661736) (lf 116561319755860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5302231115) (lf 9298059828740921819182) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 1130537659237564472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519248530) (lf 3178861) (lf 828753598149492774) (lf 954862087519248530)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 9298122895628379537484) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 6789041405042750504968) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 130854232637496) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 15033172046) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 8781695088973470040072) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 9076842997451894620174) (lf 13221568645)) (node (lf 846773498580123788) (lf 900827139937992756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 56630687948871) (lf 131948912164904) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3457357) (lf 135249997512726) (lf 112711552966797)) (node (lf 16308953267) (lf 139651063988344) (lf 16308953267) (lf 16308953267)) (node (lf 990906280989769924) (lf 819754096281436212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792478797) (lf 13154607172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117659959222418) (lf 3195253) (lf 7305739412282139934768) (lf 117659959222418)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416725) (lf 1130480481410842632) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 6493992579054663139336) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120682653817520134) (lf 983075) (lf 114362497499206) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 131956428636256) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 828747553117241358) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 82472767504396) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 101165002326036) (lf 4764917767)) (node (lf 131403519221931) (lf 107215269593152) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 137999850242086) (lf 7986815079) (lf 7986815079))) (node (node (lf 95667109314694) (lf 3539285) (lf 7305739405685070168100) (lf 95667109314694)) (node (lf 101716973740197) (lf 10469965852) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644899552838074382) (lf 918834384776822838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 1130531063778312272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10478164998020038557708) (lf 3416479) (lf 1044931877821808688) (lf 10478164998020038557708)) (node (lf 8120639541) (lf 131953610063926) (lf 8120639541) (lf 8120639541)) (node (lf 16577650887) (lf 891797947497889800) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389332) (lf 91268592222216) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26940786663433) (lf 954848888547205148) (lf 135253889826896) (lf 26940786663433)) (node (lf 516143) (lf 7527091322972686172188) (lf 516143) (lf 516143)) (node (lf 8523604055) (lf 10403037198) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054572732) (lf 107761535320076) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8560027918612425900046) (lf 1138821)) (node (lf 11611234443) (lf 131948911853603) (lf 11611234443) (lf 11611234443)) (node (lf 1597507) (lf 98964099989544) (lf 1597507) (lf 1597507)) (node (lf 1843409) (lf 747682760361295894) (lf 1843409) (lf 1843409))) (node (node (lf 109960357789828) (lf 3424567) (lf 91269531746326) (lf 109960357789828)) (node (lf 62125695688749) (lf 1144026468625399884) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595147913) (lf 819750794927980590) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130537658700693552) (lf 1908841) (lf 1908841))) (node (node (lf 3556941829) (lf 3162467) (lf 134151425392676) (lf 3556941829)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353737) (lf 8855401035659521736776) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1130537662861443182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 303139) (lf 13087637548) (lf 936849884811231288) (lf 303139)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 747682759690207244) (lf 680011) (lf 680011)) (node (lf 69827109511255) (lf 882780301003620360) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 7231952417295469838350) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 94568939372588) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 1135017065582231592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3227973) (lf 9076689879462610255894) (lf 42333143932939)) (node (lf 132504104607917) (lf 1144030866671910996) (lf 132504104607917) (lf 132504104607917)) (node (lf 1053954476615417994) (lf 918829989548884014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 891820488761327684) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 188435) (lf 3309933) (lf 107763280150566) (lf 188435)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1080980466318344270) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 78074452492296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125906229502117) (lf 1335374) (lf 8560181070686570725444) (lf 125906229502117)) (node (lf 4362575925) (lf 17046683726) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365750) (lf 1071931485487726600) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 82473304375316) (lf 11074183301)) (node (lf 26941189349415) (lf 107214464286772) (lf 26941189349415) (lf 26941189349415)) (node (lf 98531217821732469624815622) (lf 116556286296104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 792724804284579878) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828892453707914) (lf 3457359) (lf 8560036937906308562980) (lf 918828892453707914)) (node (lf 31339638579237) (lf 94568469331996) (lf 31339638579237) (lf 31339638579237)) (node (lf 990904631520952460) (lf 900818889574252596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 1130517868967493702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825393685) (lf 3252619) (lf 8781478938181588418608) (lf 3825393685)) (node (lf 66524279136309) (lf 123157382692916) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 1130484879457419272) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 738665112927502344) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005338427527) (lf 16912769148) (lf 13288439878) (lf 127005338427527)) (node (lf 16980091061) (lf 16107110512) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 7305649320498383061004) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 114359142055956) (lf 11208302727)) (node (lf 105015240155279) (lf 1144019866924638272) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453641) (lf 7379508371979579588652) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3473751) (lf 9002839860469435924516) (lf 1204243)) (node (lf 134702322573461) (lf 11677319208) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 9371900852629469298742) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 1130537660848177232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684861581) (lf 3539325) (lf 11812044848) (lf 12684861581)) (node (lf 8120639529) (lf 109964048269376) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 8560081958509419560968) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112241161) (lf 107212853674012) (lf 135255500439656) (lf 57727112241161)) (node (lf 12953575599) (lf 864785690750451752) (lf 12953575599) (lf 12953575599)) (node (lf 1040479) (lf 747682760227078164) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529086) (lf 9076842996352382992396) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 6789149494732342476814) (lf 1138823)) (node (lf 8633859947400709554314) (lf 13087211560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 963870381587218472) (lf 680003) (lf 680003)) (node (lf 876647) (lf 828747553654112278) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3506491) (lf 96767089967126) (lf 1006739467)) (node (lf 35737416605737) (lf 131948912164899) (lf 35737416605737) (lf 35737416605737)) (node (lf 15638012101) (lf 819750797746552878) (lf 15638012101) (lf 15638012101)) (node (lf 62129453998121) (lf 882806692436803640) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516339626131) (lf 3309923) (lf 8560081975002093977638) (lf 99516339626131)) (node (lf 65424633159703) (lf 11543363628) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430984) (lf 1144024264971583560) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 16375832692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351843) (lf 12080930868) (lf 114361557975096) (lf 1351843)) (node (lf 2056381) (lf 117661435084876) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130504670935449612) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 8560181037701221892104) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 8781478919489890746382) (lf 2483134469)) (node (lf 95119232770189) (lf 1135001675037114412) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377247941) (lf 963882476215304232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1130500274499485732) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 114359276273686) (lf 9887797112474035109892)) (node (lf 131954281685164) (lf 1135024766928781398) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928820162573) (lf 954858786567913518) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838659591) (lf 3244399) (lf 8560226090190170095654) (lf 5838659591)) (node (lf 135801968418967) (lf 123156980039726) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879364) (lf 1080980466855444564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085498367650955440) (lf 6789077433839769534472) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1026915284114751620) (lf 14362001443) (lf 9076734940747651481668) (lf 1026915284114751620)) (node (lf 4094074925) (lf 14228062292) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 16845471756) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 134149546344456) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 7305649324896429572116) (lf 1006706695)) (node (lf 25841409253391) (lf 900825483422752832) (lf 25841409253391) (lf 25841409253391)) (node (lf 127007083520135) (lf 123153356161064) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 882796796832153638) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 3244369) (lf 6789194542823244169252) (lf 3154239499)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523106831) (lf 954862085102796852) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630988) (lf 138001997725766) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 153935386165256) (lf 3375481) (lf 7674737344151785357360) (lf 153935386165256)) (node (lf 3825655849) (lf 139650057355316) (lf 3825655849) (lf 3825655849)) (node (lf 12617996332616565440534) (lf 747682759421771784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 6494001586253917896712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1035923583015338118) (lf 17046683715) (lf 8781695128555888640080) (lf 1035923583015338118)) (node (lf 1564735) (lf 17046683768) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 6789194529629104635916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 134150351650836) (lf 13355835527)) (node (lf 131403384971431) (lf 1080973874818842696) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3391835) (lf 8781532974780047196196) (lf 10134659219)) (node (lf 134702591025317) (lf 13422362664) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1144014369366933558) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 138004279427176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 157234323701774) (lf 3441023) (lf 135251742343216) (lf 157234323701774)) (node (lf 12416630964) (lf 117660629778496) (lf 12416630964) (lf 12416630964)) (node (lf 15101255881) (lf 1130534357481406472) (lf 15101255881) (lf 15101255881)) (node (lf 139104664330421) (lf 96766150443016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338833158153) (lf 94560953106467) (lf 135256305746036) (lf 31338833158153)) (node (lf 17114325167) (lf 1080958476085461032) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 1130504671472320532) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310388959) (lf 9002677718788222386190) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 8781397854696597929998) (lf 1204363)) (node (lf 59926403964941) (lf 139646432993320) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 105561169854504) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130517865746268182) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3408193) (lf 8560117995003019984918) (lf 11476770955)) (node (lf 11215908654132681343016) (lf 963886874261880899) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027399305) (lf 900815588220796974) (lf 14027399305) (lf 14027399305)) (node (lf 108807456308923179341512744) (lf 1044936279022436408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108525670533) (lf 3228009) (lf 96768163708966) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 131952938975276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7718232147) (lf 112158239735884) (lf 7718232147) (lf 7718232147)) (node (lf 62129454063665) (lf 76974940848136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1351717) (lf 12886237248) (lf 127555697705016) (lf 1351717)) (node (lf 2056383) (lf 138552156323916) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 936823496532164616) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 108861181181966) (lf 4630814725)) (node (lf 103915460010125) (lf 918841538044854318) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412670170696942895236) (lf 1135019264605519912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3342663) (lf 9076870023447705403414) (lf 112711552835723)) (node (lf 12282405043) (lf 131949449314339) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 1144009971320422446) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1071964473856475204) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 3441009) (lf 127554489745446) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 139649654702126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509764628) (lf 9372081013107238862932) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913395) (lf 675614718144200712) (lf 7986913395) (lf 7986913395))) (node (node (lf 30239724216359) (lf 15033983072) (lf 13154222148) (lf 30239724216359)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077753) (lf 6493920523659648335884) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 9002803822876323872788) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 963875879145463872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1035937878814244998) (lf 138546787581992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3375445) (lf 8781442902787499622436) (lf 5301985295)) (node (lf 93089501971846011145191444) (lf 116558702215196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197523471) (lf 900819986267308086) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 13288824902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 3187075) (lf 936845486764720176) (lf 1269899)) (node (lf 4362543157) (lf 12214452278) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 828747552714588168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867061) (lf 8560036922513145774088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31338833174565) (lf 864776894858919964) (lf 13959528528) (lf 31338833174565)) (node (lf 8523358271) (lf 954848888546983964) (lf 8523358271) (lf 8523358271)) (node (lf 6510338127) (lf 1071941932995690510) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050138345532) (lf 7674674273965792755724) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7305649325995941199894) (lf 7305658333200028598407)) (node (lf 8781505959783715651750) (lf 112155421147171) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13490512069) (lf 918828887218683948) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 936845489918836784) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 3318163) (lf 891802893421166628) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 14362001448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298487368) (lf 105561169969216) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788374758) (lf 1130538761970434152) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1288081174635397134) (lf 112163272884259) (lf 882806689282687032) (lf 1288081174635397134)) (node (lf 499763) (lf 139650862661696) (lf 499763) (lf 499763)) (node (lf 14363033800) (lf 10402988040) (lf 14363033800) (lf 14363033800)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 57728186064937) (lf 100066497314856) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047669808) (lf 819750793317302312) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818524) (lf 936833944576983060) (lf 193520556818524) (lf 193520556818524)) (node (lf 1148555360443547838) (lf 8559964868217642598414) (lf 1148555360443547838) (lf 1148555360443547838)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c0e253598f5e1bec31e535797562f3c36e8bd6a4fb01f493e53558e8e196c31e48a78832229a9a3c317268d4d4e2058182905319cc2a9844e868b23fc414434386860e641a253518caa1ac29a3c191268d4d3e0c8831103da071c97f86a29073253c41c534d8ad211829a5c011001a050a9a4c00d02894d1e3358065038d116e20d845aa68b128c049430980ee117a182c30907220c129a1d1ff02f5498603e9260a683159c22d533f8926195c355533d8b32164c1fa87fe8297010404580170199051e0a58019028d4cee0cb804b03651e0e1b7836919951dfe3c186250efd4ce628485c909a121c64a18870a66f19a43505335840e097a999c65f03754cc604e80c8a65f1d1c3be532d8cb61df2995c32b064a0eb2994c3f306794c9e07b8144a64b46348c8870d231d483612f87cb2419248e44d8922834f063c01b8227034d4c8e07b8128a64304841815161813a038a3dac09d01991ec63d8862d0f69457e8af91610e1a4572965c3ef25954c7e4be8899871a22a444c488f92b6223a98ec09d019514962928750928f25844a3531b813a039298cc19b041e00a245bc05d116d4c5e18881c6a62b006c31e53138cee1136209844ca623104c034844e929324e44a4530f857e0eb2986c1990d0a18f2985c70510454c26342806f03ad4c1e9838b550eba2d2a983c75f0ec22ee242ec08910ba4c164b08824a607247c43fc94f10fd4c0634f81c525ff1c1448d48d991fe236297ec95f10f54bee97388d2916f104c2268089116e257c41152f988f211b46b452f7841a09f297ac4f515f54bce29b92f192d2238e4ad88e2a5df106424c8047087d4bb631e87d30e9a16ba975c4970d55259633c86ac902f259440b89030bfd25664b487c1103320644ac442b882210aa974c85b25cf257c45b52e58622304a971c18f034d1f6e3e487daa5c301b404647498fa61d2296fc4110c8a11cc21552dd841a0eb23a4c7490b5d1f9e3bb87e681a703dc09240cf819e003c06952d1a5a217fa96dc7d10bea1ea43ff52d98ffa0cbc14252d787c604cc0bd52a187ce037c0be477387b64a823b6c7730eda18f296ac3bf0daa1f7a969c60125a30ff4967c909121622923f4c7d10792172c3f452cd8be64b22965c20d05520a0a49ec5c10d9624f2964c7d107e22002963c559258b496c42952c38baa1fa2960c2ad0e69049e0938011025502560cb80450cba0bdc0dc4093812a003404952bf80a210ea405c01f00320392404c00b1016202295ec6bd095d118e03d8462a57718043f992b992e2240241fc95b107d118e20d856f0d0e118a95bc3f710054ad632b8438a5671c5433286a2a563191c0d352af83324aba947c41b251d4abe19681d8a55b0fd43fe4275833219fc0eb40a3814609d407152ab8caa1ab2954c18b0b9a060a945c00900024a2a163c2c707594a9e2e784cca54b0afc19f529fa53e038a951c05102514a861da83fca53f007c0a248038fa2200a22ec41b08b94a7620c819700a600a24a5c5230b5d24ce4af8932902320444a54ddf9bc2377c2d7529ba52a247294cc65f00a610f294bc8ff11654a564b0885ca5271d1c3d9445d8ad2121422e4487890e4a4633e9282a51f15a4242846090c703e41d64815902a218a054c15f01514a36134826307594a2e32286a124a610b2052c0a501c94a2620d845ca507106c22f527d88364a0a427d27d109d4a1e36d8282a50b206c42a47d98f921f62907c0e5003e050a467d20f119d4a0e345845ea5031a240ec41db8332076a07ec0fd028549fe07b8142a4fb25cc480527b823e0464014527982c2061293bc68724eb106c2315273a4ba1802938c41b0d16118a937c5230a9549b64578833929e20ca465c973119524ae4a7892aa4d71d1c3bd52698b96499e1e792658f9e1fa2931c9611159498634581d891d325cc474525f908a240a40dc81b119d21be4b3886ea4bb482c48148f1921623c292dc81911d92246478890b1121496645988ff10c1495e1e29236a4ab22244ad88468ffb1f443fe5253915a258448e525182be0392927c295165949363af83bb0fb9492e40c888f06354926106827e8d6b18843d746b38d66188435a52478c42188c37f5245903a25b2921c0ab246d490690f86cd12d61c944a0c81b1281487e1de921ea47f25c44b1522b877248aa91ec34724770e841435239833606741d65237841a091a8fdc7cb0dba47ea90bd217171548d625685aea4671f3c1e987eaa4631a54393490f8f92243a917c00f01c948b603980e490432084446831aa4571f242e2875f0fb948a690a83faa44f227c422c9671089221e4b38886a44b107420f85aea447146c29d52218a36156290fc5c50d9a1f7a90ec2bf243708341e583aca43317140b1521785362c4a90ad20b113d484e06f8b82a42320844748558921f17143ee48a78cb610fa383c85b0e0b257c43240eb8e0a18ac38340e981d2005c075481f903e229a43cc81f10f1201e403890f0c3d483690687f2a41f250c4bc520d92f221d64a18874927b1c943ef893d2417259c4b2520980d60392903c3fd240b05f4901c89d240325cc42751ff92f6215e485885692e325cc4b851fd8156091a8fdc3df0bd61fcc1fe884b92e225cc44e481d903a212a200c4f50bbe18021ffc40106fa0ffa8fcc5b90766058a302c4ab098d180e30285850c05) (ReplayFast.packedGroup 6 0x440696c9312a023190c3df86a4a01b404480684d92201404626b84d520214b6645f886d03894b5613692b18d0a075a94fc30b028d49363458460a48319f4230521f8d024d62907c66b269d24f63e4893c92e70fd496c49678f9249024b0c0492801257e335930092b719049e849518cd64f9a4a7c66f26f5250e039929e927301cc90749258832501a48cc06b0115245e38893c8922b10649aa491380d24e62414c4131051242e03493b69213063c95848ff8f924b523f3c7cf0fcd23f632b92ea8fc31f243f041ab831e06aa0d4c18f0351109e208842688531044214442f882210ba0e4c1910391113e209844e838b06440e247ef8f961fba3fac7cb0fe91fc63e587f091f71f2490f48a98f9249323eec7c90fb9112e209844a88a3104c22847df8f921f7a3f9c7cb0fe521664548858909b22a442648e592162422464c90b11c9226e48588c89083242c42042bd91360af2409c89b102520d644d88349057226c415452191fe1482407c8ff101d22f647f88bc8d77250c35d48c79286231a460c943118122264ad8888910b259c442488392ce220a04dc967013523164b388c4912b25cc44a488d92e62232406c939101923e649c895091af253c46b483192c220c2254c95f095120164af88048d77249435d461f9232187a47bc9170c3d23d648a861e91bb244c30f459191fa1642461c8f90b21225e47d8590912b23d42c8488591ee1642290c8dd0a4112a646184a8871b225c1c64883912a0e3215ec8850579203644182bc801720340054805900a002a407c80f0015204e409800aa81b19dc03484d70899502e341845aa777018c9dd540980da4bf29c1c06927050c2620d8308a667065c999530983324c22292c7d30a49069e32681a6a62701a498952bd883a4af2961c7cf25854a862f692a0a57f106495f445d80f6117295ac41925694abe03c92aea51f01ec94740a380ea028a080c15d02011d463e98750842f066c10b47fb8fa21fea3ffc7d10ffd20063e8880083af06640eb41d583320752257c41d095d05ce0ad81728377065c0dd41b9832e06e20dac197036906de0cb81b683a706640e9443b883210ea220c41908811b0e3ea86c28fcb1f3c3f247e38f9e1f8a230c41b08c10b2e0ce82ca8a5b107c29641b3832e06ca3f5c7cf0fd5243e1e0890e887b106421e4439883210e2940c079250115be343856e905b01e441652db87ea4b6a94cc419253148ce2ea9232a80f130c21e53e587420e6c19f42ef86ee0f0c1bc41c78cd606449f281c684970bbc1d64245848a0e4c12554058e1a1a6a9bcc7b926f1500e04b80e0a80305a409193ff803e0322980c1e926014ff63419282a7f74dbc22653f980de022a9fbc2b524360ada90ec06d011509e61f9921c83b301bc0cc93090d0a09dc13c81d8a7eb01bc9c6486d913621b29e8c1ff27a14e9e0f693a6a7e712b426641d983b24fc619083aca7df01ac04653ed8116003c07353018322094c38a9300a7d74bfc34f53e9808e126497048ed8b2223b42ac53e783da1ef498b93e5a5fe1a82940c19906764a02917d22f01154d769ae869ea7c70cbc1bc416b83320cbc34481d482570bcc0b5812aa71b06649c653418d0e4d02470c96711c110b6208842ca7c306440e353a7832219ac9d353df865a0de29bdc191277609649bd5261833249829adc19126b54f762a2857ea7b715542c888ed91da256c47c5261865a49829ecc07724e94f5e32286650e2a1a7a9c6c68927194f56218857ca4e301f493849239056248c34f53d3924620aa9e8c71b0d3d4d36436861f1136246249ac07b269915be20d807b0ade1182488c6b70dde187c49a896112214aee2f092baa79f05849e6c3f9030524a64b08928a797193c29a876a906f257c41b4937929e24da9e4c2250c9612e419553c790ca0a8a9e2c24d05454f0e2a1857ea6ff195c2a2937e912725cc449838ca783102c15b53bf8e8e1eb29dec4df27624eee33784df08994ee63198702a76f0c3c9c1448f8086023222fc41b0cfa123c22f53b5833249824aac79f12aa21b221fc419087d4ece021808aa763038441c88ba8c47188c38153af8cf61ab29d6c6ad0c7a08543798282a5fb01040454865a5fa21929d5c39304f94ea6020808ca74f0c3c0e353a58ad60cc40a353a386620de29d0c40b27394e7e17982e907594c5e0c8931686571adc36c4325864a0cac9b8539d82d2060a9a6c67d0836122c9a6539b8c5e18c4014539988260c5c414938326d34da445e44c5898a13042d7539782d201240654339866a0ce41d64955913625529cac9611222187a459c19903b1204640888b2929b257c4a653938cfa12049c8c6570d6124ee45e86ef11fe24ea9c7c16902494c5e33a9316a71b0cbc0ec538b882200cc2165389861605229bfc41926fd4e1e4228850a60b08541d648ada60a22b29c2c1910cea0c5c0e3537f80a24dfa9c1c1910cee071a416c67f255d026e416809aa703106432b937f892e10fa9bec24d01d94dee45e93690389034e0b4804901a54de639f879ea6ef003400e865b0a8610fa9bac16926e7003400c854502494dc611e823507594dbe93188b8a6db003400c854705f204a29b5c7b10f661a04966536991fe21aa9b0c8bd26c21a6a9b3c59f098d4d963198708a6c74d74350536191fe24829afc6a1089a4d76973891aa6b7)) (q (ReplayFast.packedGroup 6 0x127435953b18d16075a9d3c23307594e860998b5e847f0bc411f538f8e3e11b434f53898d624d8633c8738a6bb201441780b8a6b315343078580a63f4d742265309806e0884971530389460114970529380ca0c3c9f0526d8cba06e27e0cfc11239442615f83f3068143e615193030c2143de3109282a1bf011404850d9879648da840c659036d41fe26b9358847f08fc0d9507d9166075c0dc8279036d415e32f81b88fdf4c7c3f74fd3893e024a7e7c06f25f93f3632f81b69f9308ec0db445f80e2117a7e0d295035138f612482b0907301140454691803e04a2268c66b03de0712265c4cb0b2e1342309c7050c264e0c00f93888c2b19dc034825309aa4402309c67700d21c149be81c483b309ec958412ba81e4baa06bc68906764a4a05bd013268a035c882869109ae41fc9fa80b7221243648408553174902de882869109ae018c04984650cd2113445d893711ae20e445c883124c641fc06b806f25fa110c86c84991f8202dc28285f91f9250ac095857d0a5e0764984824d20fa0384001842c83b3135c0318669089a22e493181d91f9a3f4c216800324d9076626b80630cd2113445c9263012e4bac93690f6825719a403792fd09ae184c30a86430c8a415c87c8e3d1c763f3c87b81d90086151c0954fc981261194882869109ae018c334844d1176235c06b907f117220c441c8499016e14142fc80db8816062a05bc06f25fa1c4c7e492d501b602dc87b4fc98e3e437c7e49309012e0934070535f87da10329a7c039096a440a94fc5ff110a240a881c50311aa234c93192e7282941fe882809308ca035c037869122061264885806309ae19a422688bb25ce235c48d934f20fe4a7ca18850303fe4bf4a03507f8e3e1a5483f534f8cd21134973891b253e1c7c34d86110c8a07fc872529fa5fa50aa936c063277609549d850df8e3e1c4c86f51038d22018c88284d701ae01bc04984652766126497e93fb15f60d5c1b4836316be2dcc5a4840921ff0afc17f507da0fa3f3402f9402a1eb085431e50f3923a1a6a86cc32d028d41fe86d90d90cd21134a1b92e7287141e697d844ca0b34d84226505784aa1bba82ac6690c8a4d7a06dc06f25aa4bf47e9409f813e085a06bd01321aa024c251809308ca1a44882940d117e21b433b80630886035c82a82510392036c0999078a0ab035c8714fd18c96025c01c8225017249b42154691a866024a077d24712c9036e94f81c881af404c04984a301ae036c86a910509ae024c232940d117222ec931883111ae03bc24c90f5016e3f4402092fd0032416488340ef88ca4414a0684d701de102c1bc830b269e1a54348849921f64154259910ca0ab22ec46b88b924c6109c27f852f20a717e42be4fcfa4c6018c20990551f9a03c404b944b101103be2329103281a22fc43688b924c6018c26b9089274e12649fd90e500824bf4322801901de4b7c213803d0a5e4e3c82940ef896643aa06dd0d5220a024c06b943b01b6123487e40dba1e611947e7848d20fe50bc873840b282203bc335841100c20644078803d21fe4b7c4558705100a036c0e44fcfa1e61194246907f285e439c2059411289a03be82b93a101de3f3aa26c66b00c200f487f92df115622bc38288d727c21a54281542f80c250bc9d3543ba81250eaa24c4b325bd50eea1d848d219950ee879806d0322018424690fd28763f3a879c48d21e5035e04984a301ad50763968964a82719549d7510380da504a06bc0d72025420e1fa83ac81af50f404991050932035c86a50598966192c213842b0a5e00f49c7905881af035c88540b7812e00e425a80b70a0205847dec5f90309035e232910301ae5034973891b283a510c7de908281af503445f886d117250740c88063082601b4a0480d72891504618583789f7b04d45e040ef825e504206bd26300c206440a28147264e03bc18581c901ae2024a258fcd007a3ef2a25d2eb006a415287fc4b321fd5046208806103225042a24c06d25fa3f4404b8145264e03bc82c80351025511e320871926c151162fc818aa887190438c869aa88301b4993543f8d0649d2a1ec48d012550ee208809725d600e4a1d88aa906b02dc41a88daa87720140778144a827504c04550f3893243caa1cc91b26f550de38f90e2a86b05a40935433891a440aa18d37b21f550be43588bd281a440aa16c5c9098d504604b803928214fee8748fcb27f64392a15d0db21b24fec7e4411b82360402a14c6430f7e1a82975c03925d5509e327842ca84b151421f5079a0fe135c83c542384a20712a10c38f068d002e00580e0a83f195c21e541d8cd619dc87e52d98cf61ac283dc04700e2023283cd07900c241fc840907b03d24b62a0dc06f011d506633d93bea8235044975400b9072002aa0bd36f089d4fee01c92eb0cd24fea7e0cfc1210241fc83e866909ae018c01c93fb25d51a9646b88ae8d470a6c8fd46118d4a184435148a792361a6a2a4c549114d483e3de920e815312b40544e419c7e39042d7523d87e648f2a0ac42b0c221132a09c0110289504640288aaa81f494c9bd5407a1ca12d47e554018142130495e53e7a6f6191401e891d24c610b29e8d20102f54f26334844ca76f0184128866b03894e6646c8920a6f7191434f53598cd21c7c2269355a5f614129a7d31326034da49c152eb896a4b7a96cc67704a2) (q (ReplayFast.packedGroup 6 0x3912521ca4304aa09447344a438b5a168c2cd85a91b7e094c6ef4a2b82be03b224aca23072a0e9c12385ad02ba0e742cd815f1d0e364c7458e35092a089c26784190052066413f8e4f144209640768dc294470e541d382470b5a05742cd815f14463a1c6c98a431c6a089c24a84cd099e106401481991c9e18c431489f903c63a0c3959414892b38d4113815d02be28ac25b84b91cfe39e420c8029033218a4727843d092a356c0f089f89487364c74385ad02ba166c0af8197253a00a42678e79097226b251fcd8f1b0636341288223144128be0ae815f1d75288e7328395074e091c511815d02be28bc11182251b1a065c014822502be05741118d8d253a166c2d684cf1b1e0e9c1ce925104fa360c52182510daa28fa521cd8f074e0e541ce859b04fa360c128926514853aee0db81970c4e00a2517c395074e091c5118e651d76166c2d684cf24a228ba9bec3dd07f528ae0ae815f145628b40144d99a6fa12dc2598d98a6fb368425c8eb2945f0e9c0ae839d02be09f45109559005228bc9be8a2aaab328c4516937d81be372c25c8d829dab3b540ee81f31aad3b5671881e71aa53aee1ca83a7048e057c0ae8419005228bc1ce92512ab2288406f8de69ccb0e541d38247144605740af8da91cca3aec01481971c8a08840ee89f89d770e541d38247144639946d4815f0832106c75d8ed5007219dc03495651c8a088432981dd25c64df442d55658c4e06da9bec705284607149be8dda944705740af819900523c2c511859b0b5a10642678223145a36d420c956389723b1a511c627144608944c74a23836e3632510c15d02be288c51080289b5f088c6c64d9582be057494e8d99008a013c6a28d8708ee4f9c29a8daf0cba054caaf8d94aac304d40bc47e78ba20f3c3f3555f85ee06d2aaec0b302c9556e3ea86bd0b5d55660cd819904f9555e2dc94c0aaab084c141555388321074263476f8ede1dd431e55518bc252b495c85feaa9f18b43108780a95b0f94a56554d909e180aaa5c0c302e555260be8231909e17fa116c231070208b28d9d1b31f3a11ac8e1554788ce11d47bd52f18b7a1d943f092f1244555161ea87eaaa8751842d755098bb25422a9fc3b1051a54faaa0cf4f220e07bc86842858bea1ffa140c28507360a0247fc5b524e623faa9fc207045d54f628d8894a99f1be4a9b53e5a7ca09fa4bbc7f112ee0d84a67553b8f1e4882a9cc5f32a6f0fdc400425f81be1bac12f55358cba06daa99c68903a954c62db88a8aa5f14a4080552d87924992a95c07503a554a6059822eaa07540c4b455278dbe54961f585ef0fe5548e34a829922d554862fa92c8aa3f0edc0d0836505c9528e12f94a309c9533608194cca9570ef4a558765109a25bca85551d8b821f7aa8dc1cb06ed54663a6852caa2f044483b55158f1e544e4ac890eaa231f044bb87f08feb1fd48ff817ea50f0354943550f84be21de42b887682cf542c922816685c30e2c170550d8cba1faaa56c5e12959542e36a85c10fc154261ea9264aa0f170447f5505894e12f2a81c8e30a7554060e59328a9ff0f7ca69c5e729a5535e2f594d6a97725bca5d54fd861606fc1ac912529c2466aa7dc3bb0eca1f72a7cc3d324c952a62f483eb0f1e52a4a5d54f787a6538aa7ac5ed07d6535aa79c6df0fe553c615f8302a9df167c26654ed8bde52baa50c5bd0f8252843ee54eba42a1f7aa74c4a70975539e34a87c2a9cb223c42954e38b964992a70c68503a9537e9ca88b8a9bb25c43f954db83c2445aa6cc84d11cd535e36e87f2a9ab482c3ee54d38f1e1fc2a68c5ed01be05faa67c7610f8153363a98302a997129c27254c980ea00a2a63d28509c95316343845a919f17ac25388cea9871bac3f954c18216058aa5fd20b1151233e3f988cf09c952f62de875d0fb952ee3ae890ea7734dac34093b892ef20644bb54b991c614daa5bc3ef050552d6222855ca9671e743f854b182720c6aa57c3e5295b1e443f854ab876e16ec059811502cd52a691f87f08d5f19e435754a7837a09faa52c67f03a9528e43c88d0a94320644b4549f918e2122a4ec8f112f5526e32e81b4a93325a440c87c4a92f1b5447f80b3292b25ac46384bca927211441e54918a8e1dfaa47c04f0365523609687850681522e32c81b4a91301ec9445487808a06daa42c6770389520e42e9308a90303e4165547f80e60512a3ec27b01d951ee2f987fea8f301dc9fe547785ea049aa13c535284d249632f84911249076603a81d8a8eb0b340d454738c5a4ee2a38c04b036d51be32c8964a8af197ca2b546d8ad249d299fc72b267d50de0279436a0fb197c029907ca8d7075c13c88b2a8d30d14a2e42fd809e197417e81b8a8cf013421d542588fe5092a32c6472611518e32f80530881518605092bca8bf19a423880310c8e5152a2ec02d00ae0222a2dc0f705ea04a2a2cc2f70371515e029843ea8ab248c04445658aca15842d754538c1e102c0c6545184b21342a27c545257d4c7e332871309aa4c7aa26c60f0af5512e32b8493124915260288548924b0134492535b8ce24d6aa1dc169266150e602480c8a86f1964a19c2f5037150ae16c942aa86301ec948542f8ca610aaa15c651035150463379410a82b124c3575411805a135445b540f89561b0aa03c2bf0681500e338805b04b2022498581c4a7f7) (ReplayFast.packedGroup 6 0x133c5148be30c1e49446418d490bc616e42fe80971912240405c8465105e20cc9fe88af1ace10bc0ed88050a3a225435c84db095102be1ca83a7048e12540768007008e36d4112802b1442358c0c780510922353405a849127fa359c20981db24a2352404b80ae83b7057c03180e51a9102d6326819f044a069c0d58ed503ea0b743428d6f26a235e2057c0b51a99011e6da85ad0b36011c26781db02b602ba0edc047044a366458a40af8c1e0612003cdb501da12540158395074e091c00380af03b60e7424392511bad121e02e871b0c820804238866928a90e7602e8413044a00ac04b839d090e3adc02980511c8638040c781f3034e02d642d885f100a20cc08280b4890f11ac644439d8e36190410084710cd2248ca2e41db80560e741128ed10e360804243886710fa0a8c126849300a237ec5158dcf276e396c0a681530d0a076c70e832d1d35124e2d6859b099e24c475744878c8216b40ae85a30b3616a40af9263252a069c720929d1d5e11f625c847708550e762d6859b0d064a0c232847d099e0e749288486873b0894644839d1d6e093438d8201054651741a28880890f08944988dca873b015c6448eb7073a080412884d1261651721cec1d71cad02be0038225092a0e541d382470b5a166c2668a23096e366477280530e360804882818f28ca216c42f887f054609345158dd300ae20c2003c22501da12540158395074e091c2d6815b0b360e8c1ce819f031e19340f9930910b6124c24384cd000e104c02e948308d611bc7598eed00a20c1c6ff82dd17c231c405781051009001e2d6859b099a07cc326930910be20cc42d818f044a00ac1ca83a7048e23f42328007106300ac0ad8b15159e263425b8d99015e014440281051bfd001e0038057017212dc41848fd83e619349848861068a217c41982252906517400380b9096e36646e98ecd090251e2243c39d03e619349848861068a03b424a802b02be121c47e948328ba017402d8dcf28fa396a47ecedf08d61cac33c88fd1d8d124e0f9864d2612217c4198679044a00ac32a84930172001ca41846514461cac3554a23844a0e541d382470b5a166c2668b14892707cc326802b096e558c511846509261204a41805d1d99288e2588543256920c66e994791d9919c64568088873b0e741128081072a0e9c12386711daa2bb2338c22501da12541ca83a7048e16b40ae859b0b52057c94e804f0cb2133c33888312abe1fac2a58a2303ce395c6f78e6d097214d46404a2397e62fec6cc86cb0e562fda418c2251ca63a5c0f38a2e8ce308940fe8830873b08940768495072a0e9c12385ad02ba166c0af839d03fa19c494e84cf1063558c5f9467183b236f404b81fd044a00ac5f68825106202e425c8670873b03b433c8225092a004c00a8395074e091c1ce81d903ae31fc32c8a230c664eb2644c4b91fa131fe63f872b27f531fe1ca83a7048e16b42cd84cd220a28fe25b8b149447076433c801502ba057c94e8659261a288c6e38e9709723f4423286b094470e8c2d4938d144524be49792970855288eaaf87509443288402980471aa528866b180451c7524c625c8b1481db0e9c1ce80ed24a20a0a338ce3b00a237b40ae8153029a38e4706832d028503b6338893101da28fc1ca83a7048e12545108d931445319e2f1954897db00ac2d685a30b3616a45f6808900ba016472089351c192fb60a981511bda383402889351c7611ac71f4a43a7a60222511c15f14462fb251fcd531daa08040eb867f1c8503b6498867101da3b540f981f503ae19fc6b740ed947e0e541d38247092a19c45108d930e22069c42f887f1486057c0768de6947f24c41ca83a7048e12543388a211b2636346a281f3072a0e9c123815f1b522fb2498c395074e091c24a86711442364c4988d8d147e07d40ee8da504ea363a51fc64d0e2200ac0ad92e310be21fc5158d8304aa4f3415049318b3616b424a8047099e0e541d382470ce228843888d9302be24c451f81a710be24ac43f89171486038c6e54a4384aa0a8a51fc04702be38ec25c8c67144709540718dbc9263011c4988e3b0972319c1298a231c6124c602381f503ba24c425c8eb704ea395a498c1dd0c9a010c38886b70056056c5f186d91262205451181ab021637ba510cd930b5a166c6d68e47147e35d402384cf1d7e12e45f981f503ba288251fc1f315d928be25c8bf28ce312541ca83a7048e16b40ae859b02be4a7402284cf0ce23afc6d68d75097208945f981e70402288673482751df119c62cd85ad02be057494e84cf092a013c0228395074e091c35b8711144235146c386711b1e075c331867f1b4a08046ca467183ce19c2510c15f044a288425c8c67144603b45214a2398ce168c1ce81d70d12200c64486eb18fd28861128d631442395c0eb867f1d6e08045764a2184a6079c5f649378ace0d02338c15f04a619c402d81c510d224dc37780ed1b06137c26c8d9d029a368422e8d88892b0e541d38247145e288c1ca83a7048e05741ce815f092a28fc6c98a2104fe06644c780289443364c0af8a211b5e3c1412a80e31bb536be510815f01da05740af8a43033200a420c95589b5309540768d829b27364c6d78da8947f12545118395074e091c2d6815d073a166c0af84cf083200a40cc827f1456290c5108d93147e36a26c9c221044a)))) (q (q (ReplayFast.packedGroup 6 0x1f72abac7a9100554fea9f83b110de55d2ac1c7851005530e2f594c2ab034fac4be548d9d3e52340bd557f8b2a1694267557d833a53ea943d525250e359aabdc4b922f555e63ef92451ca553be2c994ee906320c413c55778faa08441d654c9818e5322abac89f07f9481e2f49206aae70574160921aaadf17141e0956f02c555c689d90b7061e465aa50c75d2941552e08e954aaadf4914487556d90e22122ab5c50b0e65550e1e581af049105c60b880c72a8555a603c81d6aacf1dec1815565822e047401455638bda4b5aab0ceed05fd557e91383fcaabb0f741b68c811cc1556621884caaa931d4c990c3cd2641188e3108622a1eb0e841c983a721e955161d08393060133c609a8cf09023204480a551d86020c0ca87c04f036d542e2678491099953ee1608028a9e70f2c90d9239058618f2a76d2a107ce543aa66c75d0f8153262eb8172a98320fc0ab54118f4e504210bc4ab095a085aa59c213050d35d62cd85ad1aea133287ad23921ea0eb2a42c04b2101520e16183aca8fb189431087b2a69f4d3c183542f879650baa32cc8125ad517e04584a4a74f0f2c17393a6a8bb1d3431e545980de074aa28c431098d50be121942785ce0eb2a12c12102e5508e1e585d7018e05cc17a8244a82b1bf431e54118f4618f2a02c211281d4fae40f83faa7970f740be53c787a24ef60638246a76f1beca074fc980963f229d8c13d0bd205ea9d6c5a5098d4e6e1e58121018e05ca9c7c6cb2a3919862198660a6b70da41ff534f8742092244dc757272921ce44d8872a6830f2c15581af041a090a999c6f30dee18f298fc467269d4aee3e592ba9c6b11b471a4d438cd6350a98ac06327794c2e236931ea61319a49c7412b88e604aa82ac46920a9393e1f494f29c7717749104e398cca393a510c6431c7519463288e389247288449152f18cfe1ab26c6c05d1b1924c61dd8930a58f17a4ab04e3f8baa133a057c657015d147671f851ca53b0ee4a60449583f61252939c05b28a11f3603094228a43105c29046bb8f9a1aea15ec195057920360ca880c9d6f0ef475b4e9f8bde3a7a749c3e51d25394e1e08e52a49b00fca17521380d25212880c65d2abd41fe2de94faa02b00f4a134fd1877e542a06bc56b01ad3f360289424847f012c11f4f0583d24eda77cc41b268120a603388289ddb014c7e64ee58792538a76ac5d92a893b4603e924c9d9b014c9994ebfa9ea4ae42004ebb8b6a13ec30042e185c208a275bc5c32ab93ace2e183fb244e5572757c5b9077217fc92f9556823f047c0b94e9f87d61fc274dc3c10b8a21149058163299a243a74bc5bd021a0f040b14e938bce52ca745c5f307ea1ffa743c5ef240225c40bd83130fe139e62f085fe9ceb16640b94e6d8bba16e42ff4e6986da0ffa732d2c702f539862f4813502f5396e2ff92b90fe1027613f8283013a532272bc3b52979394e2e28164863f0fdc37c87fc863b0c7c1c2831c8ddb1adc37644d180b61342727c6412809391e7238e4f040207bc80a4e4fa052079c80e4e479e463c940f48f289c8b3c8c0ee8f209c87402480a81e11e49374e0ae815f1ba5390634186fe9c7f11c423b8eae9c77199c3dc86a09c730b740d44e3580d24c7a718d2631b9538a629a82dd181938769bb92829c274fac0e24e0f861e071a6dcce131c1e09446dc4a2194423b342348eb29bbf01a46ef494f80d2253a706c03f0ca64b8a6ffc075263537b600e93148bfb13542fe4ddf8cee44026edcddb08d611d47664ddb9d5e11bc7594dd78222043456947078e0e24226e9c197009600a26e7c4d7116d372e322842a9b8f49cc3ef482f905e080c1008e74905f20bc7414dc39daa393c71a81e11ab536be4a4876a9b5b36bc6d68dca9b5f357c6d78d6e9b7b36f46b78d5703da357a6a9cdcf1aa6355c0ef8d5e9b7f371c6df8d6e902320449e54dbd9b7a370a6e7cdcf03ee07ac7184dcf9ca6078471c4dcb9d3e07ec71c4dad840636b26e3cdc71cc207847214dc783de07ec7184dc39d3e07bc7294dbf9aae078c6a94dbd840607ac7304daf83f2080c6a94dad9ade07dc72149239dca248c7684da982b64d4a6d2c6810e05367632e94588953196c2544d958e0e4b8a6c7c3a7072a056c0af80cb019e012c1214d8d88d611326c4c73127f5361e2a1878090bb194c01f885d25c5360e13980e89af3090c6bac5ad02b6166c0af80cf019201342634d678bde05f26a4d08117c53516352842a9a8719040f7869e995717141e087de991304f43ce8e2899074a84640d20307f531fe03e93b097f709645984bf788da41fa5f6c15b03052f8e5f18e4f040239825f1c1e703de3a0a5f0cb09147f17bca7691ff25ad28be0168486945711bca084a2984a64f1c9ad46af8e561aba511d2131659288623684731d5d24c608892f09247119c75b48fd97022b640598b1291031c5c26a85029063056c0c3482f83fa3a7a254c49109511ae60ad81848bfb19bc45b451d9ace11a46b144a98a8610e224ac05d28bd124e02e844e873b05740ad804f0249076e0ae815f273503b612c8caa815f125c35840079d26001c7854047812e02e2003c395074e091c24a80071b6a08942d6859b008e02bc2668a3f1ad502d62338d66815f001c1ca83a7048e125407680471a8636d4112802b0b5a056c2cd84e9015e1084208864b0972) (ReplayFast.packedGroup 6 0x4592b2cc14f20dd48be035922ea4db49b43f255f7801e57daad6c00f001a0392ad4c6592b515176912945d0b5d038e6f6802301c540d6ad682032cb1402e805903503f656b2165c80b059553961f194e4a9930f44a644177826605dab47c1ef223d047e2e983d10182047a07ec07901f95a360f18f9c84c30fcc1304899a91e589a167c36321e108761db821d05b20b3c44c568ba4023982b44d49b0fc95a1e9d98043003204a2b42c259223d0b8e1d782e2a5db1a1c97656838222488aac7c853111e563ab40c207076e220aac7c2bb069a563a9b2c62d26c9044e08982e2abd30facaf494d28d23003c348567f818205ca169c86f11060b4c11555e7826a42a212dc85110aa220c43a82b92bce096ab3ec3d3258559ee010801b01c559e600f801901cd13062e785af0982152ab20d6410fc90b7e08182deac430facb10558187be5602b3bcfa320de053485b5287803e032a3c0d20112e24a1a3a5c74b0f0159ce1d79672aceb0eec9c7497d878225f29f5d5d50db125f64ba897d10824faa90cc2c506810b564b188430772486416a890eacbb597444e567387be59c61b083faacdf04d40aa566da40225c46b3952501aa59b271fc419083a58ac71f566d8db60a1ab35c7470f5d595e1e487eaaaeb0fd4aba564b8cfa18f2afbc00d01cd1e062e8878082ef0f8c4469201063205dc0de80d504f9222eafb884690830f04b254813acae5952089c8411115042608481131025226644c896f0fb559a60e5827caccf0ccc13e5665841a48dcb31c2432cc3012cb2fc659037159769008d66acb707ec8a54261a40225c4a4683a1250d0976130838704b955662859558acb307dc8075657909a25bc91556558b8a4a72b29c3b90b7e04540b1565187b20fea921c84524854a1e1f59286a7630f8c9d85243a486394ab27d53329c2200ab26c1fb233d415e0299056ac972114905921905b6243aa72c13d0bd20c6ca72817aab370ab4acd5649834243c2b23c6550ef959164b6881d2539590e00880190115590612382432c7f012c936563d8096012417f556daada2272b1dc3df29ad505637d9414ac73191c0d456378266425ab1ac00d024958ce1e787eaac630c0c0278300ac5f05a4afa562d802e0034066562b804600540644e8787ca3a1c42156298bde0fac0bd4d6787d6359ab13c5cf099e16942a55625ac16011417f562388ca4932a4cc695293252f2b10c3fb24065632a59c62f0d0252cc014561f83da3d9aa4cc75d2931587610980bd0151586e0668172ac2b02acb0a56198cb21954182561789ae456a904c27f0502084c9045615820605cab09c6db01aa0a02a9bd5370ffa17d434487b2ab0356043f956118336066413f472392821c8ab07c5f510053f5e8a690d7044e3f5ab06c3cd284a0484afa4dff850637fc13f560b85fe57cc0db560980d64c6a982c7d5260956f64b895bd0f960f8c90089711ace0c5406a8893040a0a0ab03c3ef0786103218ac3e50bde3a7c18a817aa9071f4ca415605850609f4b01c6851165252e2e7894aac034bf40208017019157fe3aa8806aa97175c1e6954aabfb4ecc97e81728d6b1d1c35a877aa9631e54a5855fb87620ff2afcc8532bef20fc0aa55f5abe651c417f548d8bde0fac9008971291957ce17f865d06050af615e861eabe3081caec55efa4024b1aaf6c5c10d961f82af5c3bf297912ee29b858f097557a64bd88571cc155b64b88e9e845f55b411755e7837a0cfaaf2c3df07f9578e0398142abc316642d584c6abbf48541fe4fbb86de3eeaaeec5bf021a14faaedc5cf098d569608695a4abb31b84a7645598f2a146c09e8558a0130fc42064f259e4a40940fb900890e33d647a281f91ebd212642488710459574691383faa9b71e54a49c51b1ccb17a473250dba9260562864c5bf2ba13d1e7a390db29b63dba7a3cf4703de07ec86455d7a43a4bf40378346abab24ac48f55d38b7e0eccae8c10d02c5573e035806f04f95736459827c8f831e443e055cb9eee447c0f090e29e8f3d1c0f18f56ab9354240c255c7821a488aae2c3ef05521032ae1c62f0c6a1bfaae0d3b30086006409255bf8d0a1c02892c1fd0402079c89255bd8db65492a60d4c110a5405e1e092189ff3405c1898ff8ab771e7409c8f40a6870fac2f793432a4912862508092ab733eb40fa8f549abf360474a82011e0520be4178d6f1ab607fc6af4f9588d23e52ac9c3eb2b2556de7b38f7703d23eb2adac2bf067956ce0a68e0aab633ddc830d061029a425aabcc3c10b8a55e2ad7c30d1ac207fc6b8430d9aba39dc1018e8484af0c3412b5589ab123d9a9d3c6b712561b6273ac3cb274e08ec17a8e74a737174c9cd55ad9e423c9c0fc8f28ab573ab478182031b0156862e28e97021a5682ad4c6ad12ca19ec3fe55a78cf61ebaad2c3c1243252ee42694baab071b6cac14e938bd20fac749813d2685568e3f7919eab43536491147efab3e07b40f58fac87c30bac1d6425787c20c4412b87eeab3f44b47b381f721a904761e581ad023a0bfa9f6c06b27d9567603c92d4ab370fbc2065593841a09f492480d50db6564c6b35599850609f4342959780de22caacac3f90315564e8ff9524ab234d2c90e558f82660c6aa12c5d3284956362f792d6ab17170425b87de914f201c45355899eaa078c7d6558787b20d4c1fd5585876a)) (q (ReplayFast.packedGroup 6 0x5dd62b49488aee70a8c43d887f0e0a247c909869d0c8639ba808c7d50fa24042959ce9d00d23952808c6830e113906340870892b71f543e981970832197c31e46a18faa1f443508e551d3219ac9eb937b1d4a1c2c72046a188361f542d587d3075616842cc819712b64bb431e86630d061a847608ec50f7a4aca350c64527ae1a843de8f1092b719744ad866b1cce39bc38d901092b7256ca148f08aee33b4c75c846b1ae15dbe32286431d853516259864b1a8a141abb6c1e900d2384a030c06103d20944709576b80de437abb4c4fb0d96371abb3d76717a21b545cd57678d9e1b345cf57658c8a11a499b548185d65202bb1c66b0d415d8623384b30c961134000842aaebf0bd499d4e138cd6384ab33c3a12ccd5d76086888b219124361ef85b712194aee36f92baaeb70f742f192d2abe3037caf85759877e1b346e3484f8bc616dc427565186aa5942babc3f10ffd5d5609992d7069a57e2b1fc2f72c7d5d4e1e5921b2aee1c0aba8c71714515d3e1859382ab3f567c0f581df1ea95d3616b82d920ed5d2e25584ccae931194049449b8936024aba3c71d17155d1611d8eecae87016c0f38088a62308eca42492f8cee4c4248bc4b9007224bc48b5741807e06aab9fc1f71f655cf6aaf91f8ae77173c26757398086506ab9bc1df1eb913de5c584f717355cd60fe81f721b95cce27e8b80ac6b0064b1a573187921f92b97c13307c608c2b96c5cd02e55cae80b938702f55ca694e93871cc15976b2e83fe9cf30a6cafd490d876a39e472d8903121a482c40f95850f760feab93c9592b095c961da829b0d9a53acafd56ed8e4a50e64a08906a84b50942d887e30b725bb456b83dd287216cc56f94250eee2b4c57383af06c20fec45288e50c055bb6a1296ed12bb0f2496148f191e22572b67c67d08b550e62dc85b315be26044c294252dda16c4274972515ba13c456c84312d9e132c30285a5095a1db42a5923328715c96b9284e90b7216cc56f94252dda2b7427a84f115ca2b6421886a72d9e129426584ad008259f406457258b722b7427485b90b662b7c4c08985284a5bb42d884f509e22b9456c85750862132c30297250d061db493a92332e055c9626592c307a65c0c93a867d0e655c8e1f594d2ace30ebcb38572181be531aaecc5dd0bfd540e06f95d8a06b41fc3b29502a01740d480545598bd215625fbc06317ed4ede10a93b6a9870fa4a61465180761942b8fc65525e1555e1dc9556ac230e9c1ca82468c2701cc309409dac220272170c3b705c153f612694fca207119c8814dc78b6e371a4bbc3df12ed5c761e695652afa0c1ab88c3b32e2153762f094dd0bfd11862b48460ae370efc3ee57198b6e16e44f95717877a0592b8ac1ff03fa07c47a65713871e0d02b88d5d102c944567b681e122295c3e2a295daae1b150c181570ba48a541ab84c3dd1cc15c1e03c9326a3fb3a6c72983a123f95c16a838b1088c301ec2305703802e003406454a9960a2b345838afd29522c22b80c68b0c795bfe1f592baadfb2bd41b68b04adf707ec0f09136a69f4d3c21d56c7ad8e152aa6ed4dd12015be61cc838f06015bde00f801101995bd60ee81f31eb95b9e0cb96e6ade7129420c84330c795bc67a382f11d0a3574b77c1ef1ca13a861ef92ba861b3a841865331ac7a4cc2a12c5b70b722ba2293c3cd2849046e293811aaddb16e42da8adaadd7021c0ab452585861492759c3bd1d6556bea2b823b099544964d684f7134d3a86ad781fd04023a8288bd125222d5ba61d98164adcf066c12155e5876a5792b72d45709955b8e2da85b317295b867b681eb22295b7eaa88b5cadbb195432c8300ad6b5ad45b856db8cae10fab6cd2032bf55b5e1ef92d091932324452534f80a64d3ab6ac8190f855b4e1e7876f0fd5396e2f08e5aada30c443de8c18a24b4494b6881e903fe3d62b68d1251ebe07947bf56cf8baa131ab66c1252c155b2e1e6957d06060c040cb9564ad93175c26356c7a5320c12af7d5ef12010b0615f83f50679046e160811a98030f9c60056c5828e0402b61c3dd07f95b0659493b1166914963b88524ad7f16dc2da8b9eaaf755ec8c756bd908a3adaad1cd991e15509e1cc838f060d481603890de8463178c118817aa1070f7490242f185e2509a438c7d1057e420a3f7d5a30fde5af40f181fb10e15af67a481ef21954d3e1e5804d00a24d3ab5dc3a107260c1a88bd6bb2222445c1018f56ad775aec7b781ed1ed15aee0f781eb22955ae632c92d8ad6f01cc03a95b4ad6b2cbc1468b14ad534ec45ac4befad522fbab59c5b70b6a33f2b57d20125ad5a9e1e6815b29f748e4a7d83ac97df2cacb5396af17dd5ac631686210ef5577e1da95df2b0948a672b83b52451213e300884f02f95abe1458af49a4716dc2da85b31a4557ce3b8854aaacf0c0c3a395f32acd5aa6b548b0b052e2bbab56c3b1076a2c8ab55c35b16b15aa6146829115d95a9e1458b10ad4b3adc91395fa909302cc36788491d6d25e61f38e608e471c8c4bc56a39dda4cec26556a18b3654b2b4fc1a10532438a446c155107620f4446884506360dfc864569d908a394c0558244ad3704d4afc8e60ad33393c91f938ead2f48fc3ef5695ac8a23eab49c3ad064209f2678c13319e1563e1f1958eacf719743be40e3acf6038c31e561b803e0044b0d56918e32) (q (ReplayFast.packedGroup 6 0x35ca357c6b70656197468a863f0ce6104c00486af0f9e344c55f8d410aea34dc7818f190eae229a68acf031a1f1ee478c46af8cba18fc19580091e061adc33984130fa21a6c48d92e7126620a49dd8abf100e1cfc7138de300e61abc3cb8d150dda317424f824d1af6075c0f78e6e8d5f343c249849f1af50cae24e832b2e921abc3988e710a251abe32c86af00121f541d487d3073e065cbbf8a090c7a3a5433f827f094239cabbfd77f0cfe5e1e73981e71d295dfe32c80090faa1f4c0cb89a70c795d2632c86af1e254be697c86e10dd6345297ccd0d0dbe342a250c25318050cae2508d8080131194ba4832b25320022738c5ab0b324c44267432b8656196423286b30d6219e4738948504764be4a258738a5f35d24004c0092efd39c62d585991ce23bb42674e71875216ac1cb8599099a1cc4123432b9ce25d240048465072e0e94bb88d711da63bb482b929928ae11bc9cd8ee70656150c2a29453060539c600497492f06119494c8e710c1e4be2bc1d7831ad211a46b252f980125d247388465072e0e94bc38d6908d24be46b2578780125d247388465072e0e9423b84711d624be6776905728ae0cac9cd85430a8a063420583029ce34be46b684711d9d36be46e929886572494776400988ca0cac902800899270ea41cb8247036524b6be481970cbe5c047318eed1d0a079cbcd48dd8b561664ba284cc86575f2c649846508f223746548a1f0d2e080c0f7832b24fa3962195c41b0faa16ac1d585a10b32065c0298eed0cbe415c4ad929928ae0864b8092ed059a1a0c258852f1cce39547388e6b1b3a0cac737892d0e7e36ba654d78112b65e1c3de87b9195259ec78c57878b42106c0cb85990faa16ac1d5865f25da3c6abc0c7d30fa24facbd38ec4a7d71ef43dc8e992cf63b0a64dc41b0faa16ac1d585a10b32065c760865f28ae4bb42a18f110f723c3a50fc41b0faa16ac1d585a10b32065c7658eed0cbe415c4ad929928ae0864b8092ed059a198c34184b10a5e287c64d8eeb1e22150c787873f0ed62514382934708ba389264dc95b0cc6326c9a6d7811e19326e94c84b11dda086448e891b12521c1464d90df8d6e1c3436c4c9b9dd2168420d81970b321f542d583ab0cbe4bb48f9934708ba388a50fce671cd61adc38693eb2f01237664984651d96515c2a197a28c3b0c4460c4009af9235c400486411ae5002646e861d192635944ad86831aee168420d81970b321f542d583ab0cbe4bb46be97011ab21194a2b852f0cc6415c16697c91ae21f4464d8927125a24a4bc3870512922474004869903da1dac6b082f71af5002600493e10d3a1e4450f48dd832e324c6b2865f2e0235640c8895b0d0635dc2d0841b0b321f542d583ab25da35f4331846528ae326c6b9892b0d6e237439f85431af5326e4ad86831aee4a642588eed04325f246b88d732f0e0caa649c41b0faa0ea42d587d3075616841cf85990fa20e940cb84112f96191423b97d32e024bb431e86630d06437c02a807b00ee01c422c8d51068e0a1c6a58d591afa35dc18b82590322324c6478c9b03921b8c3cb934ca1bf5f2c23b846521be36025ffcd771ab20ea41cf827f1aba07a45ff57d3af9611cc23b84652f9e48146b657cf8cba18843228411061243dc02a807b00fa01c46a88d591ae635ec6a5866b2f3a35dc35b82592f9e5f46bd78d7caf9f064439f83170c3e5f3643681c8af973c0cbe4c1970cb2592a5ffc25317fd5e763ea87d10d065e74be3c72f0dfd5f1693e8346af0b1f4c3e886872f0924de9da89371da137e638c869f123a498cbe18df9029a386abe1c03328915c063ea87d308365c02be0c41b1dc55ed675191f302a25ed471157bf9252226c36b57b58ad65ed2bdec6c7000a4e52bddd4572e1b1514b8657b98e3e1c4c74657b7aeca494cbd257b58fa61f44344833b0f6d5ece3e987d12f631a243d6545b809e516abd6c4772cf639bcbd78e71144224744909263068a5e9429797acaf5f1f4c3e897a6af5b00cc80a8df1009e0bd409480f71c225eae02c8088aef3168420c81970cbe16643ea85ab07564bb473884792cf611fcbbc8e6f1be228840178921068a05340448e1100aa15a494457a988d24052bd3c6870ace1eb2bd2c64508ee4e2a76ecedb0f723b72492c3a9072e2492bd1c6412f43190c784567b8fa61f3cb3d579f9d221cfc74753d38d3e4f4cba14f158cd61f4c3e787d110460d149738921125e03ac38586110d3e1e543218f152cf70bdcb3d579d8faa0ea41cf87d10d0651e413e8708924b2494123579b8432256c02d8e850d063bec77b97998e2228a2bcbc7d30fa21eb43d7854d06164c02bcac80b28fd345e3c78f1a9a231f446708d171a221e7478d5301a60224babc9c56b0f59592e3ea87d30836592abc8c4b10f6b012c11d87b4af1f1914765578d92b61a0cbc6977902a6381abc6c70d2ef23a9e0a98e0499531f3c3dc8ea70a865ac2652cca90dba329223ec02d0c8211f2bc5c4b908555e2602d8950af0f1c346b94e0f80b6106c3ea87d30fa2065c4ad863d0c7e1974bc397892f0a38ac78a87bf1c1d5e260a88e20af0f1f4c3e897872f0a3bfabc3c7d30fa211dc76297858ace1edabc1c47108ee3ac2bc0c6410e1a1a72bbfcee32efb3b2c2358d80aef7151c3bd457b8a5e15eabbcc65f1f995dde75687bd1e35) (ReplayFast.packedGroup 6 0x11f40278091088612942bd9643024915ee25a82fd009e022c02a806b02d2365c6d88da71b0a1efc26b905488fb0bf4048844300121f3c17a8f090af611f425246af8122578457c45bb89663812195cd7304023a2206bc6e30dba283c44d8c4c81231abc06b870101220024453849f0656360475686430cd250a448e891b24c64b9c2dd432b914e127c380832b2b5516ee76587c70b75229e357870106563ab447681ed114e56aa476c60f012200243e787d1185e30c461485b707d6396a06bc6af2f1e035a2ddc66900664e2c0a884931b1a10ac28d85e5094e16ec47640d78e0200243e987cf1e32197417e80d70ef614bc7658ead1c1600f421688ab0e0a054c6c094331c5e242c453c8a71ce5035e17e865d0cd21c0404880090fa61f3c4a88ea91d3237dc01e877b0a5e10b445592e71a7a035cbd98e190a9a019c2274d3d8cd2110c004839f0fa20e949598e55089e07bc2a68d610f6250cc19e4951840607b470882fd114e35f46a780d7029e3542380d67b1e32024478d967b0656002438089511a7a362c7014d3d9d72193c7038e6300d219dc0c884130b321f3c3e885a7020614d480a854b11561c149738deb125e4c4c340854d1df61ec418581c90dd61b9469e95ff1a7d254670389511ce538467e98d589c0f1f4c3e88689065e1eba4a8c70b037a59ecbb78669001216643e885a71b16152c753892f0a9a1ec41858e27270607bc4a88e072f52498c48e8d41093e15fa703cfd31ac925467e98d4e8e0359ec19580090faa1f4c2cc87d10b4e362c2a589510cd24eec3d687af0a9a15ac185832f1c2201a4703892f0e0222fc12697cc9c2339646f88e11202a019ca0b53bb8d1239cc34086892cf600241958d8b0b32169c2a589510fa2381c18587b10a9a3a9c4974e07acf6389c03480091c0e4f24753cea71171389e75388669c0f01a4b3d976f0cd200240e48e271c0e2474753d2631d4d389e3708f129c0f1f446a0849f25f23c4a4a8c7d11d72380c80a853511561c149738deb0cc61a243408e631df601a449793130a9a25443d84deb8fa61f443d687af0a9a0cbc4978e629b170cac00487d30fa239c417a948f0c7e18841bb87ad065e15347e98d8b1d7235c477b8e6300665e5c49781e711723a14931823b085612e46d34d8b9b0239cc0f797969a835dfc34f49518616072437586e11a7515ee6178c250eca302a23ec04505ea590c09440918af62544048870b0ce60cac20980092cf6127c765847d1ae235ec32287b90d36247448d926325ce5ea44148d4f1aa239c4a2d852f2ed911f604889511d9619cc19580091bd639c417a863f1c0e350448e891b24c64b9c9c588290a5e516c0938e2308fa05a46c54e079ce218fc17a803300123bdc7038e21105222e4931938b085614bc25c812702d2369a703d67b1dfa39c431082f5291e4abcadf8e6311560dec1bb8705055e0c2c74281e7270537ae04889511d960cac781803300ba59ec33980090c8a350448e891b1242498c97383451052022400481ef040237ac80a8e271cde3a3c957832d00f21a1431081d31e1e4eec7844deb840207bc0048deb1be237d4957832d00f21a1431081d31c0e38149ddcfc904d64eec23e8d848af725440488ecb2cf61c2c339832b001215eca1986af0c8a5e6c297945b2f4e35ec6a0891b25ce51326a0c70b0012350434d544d8ce65132bd3c52f0c8a1c2c33987b90a6a1a6c48d92e71a9e5136249854d28995e6e357832b0e1615eca19967b0ce6104c00485990b4e5db4738854b17095db632280090c424abc3b38d7b1e1239bc9c592531a851d9e322873f0f721a6c48e9263128e5e9421684270ece5ef46b955bf8c9e002480a938b1c0614bca2d457b9e06168400487850b4e110c2b886730c8a350434d891d1236498c97388292b7e183c2bd97a4ab7f024c6a849518d5e3b2c04895bf0c8a1c2c33980091d5a1ef44a882030d36246c97388292eda3602adfcead001219cc385937b12364b9c414864512a25db449083452b7e4eec7178de91b02124c2a69794aedb50ccbb655bf80123c4c7178e73286607646c095bf00660222bb6c8a71c2125460348950ab7f017403380631a9650cc6dd50599bba3af4031864520b156763ea87d104da56faa19c045093e4b82048c091065600243ea87d11e063c4c76586451e1a3504a198e950e3603ac37f824d0d0a5db473954339e1a1f449238645001250cc7e48db70972372c455926325ce247441493371c5e5e6cbd3959d1ce55e9e0f7921d1b015e6e3ea87d3002a0114986977f9b025d260f78e72a86700ac01c81b7283708ec6db4d418f0a3454b3d977681231abc0488d138e1a3c32048c32b012218843578009283659ec6a08d1318b2127cad5541b8ce60cac0048d152ede344c62c869b093e2474ad592631ce23a9e78c8ecb2f52382a738c04f286534de75182031ae5229e022849f28351abe1958f0281230cac3ea87d3032e1abc31e8ded1a6e3c0cb3d8d41114e02426a0c7852eed0246b3d82fd012235cc7538ea2812300540484d37832e1f4c3ea863d06563c0c1958d15114e3c3255fc8b31ce5229e3868ac08123127c04846af86561abc786870d1e051abe195865d1a2a18fc33980090d5e3bdc75e8f090d36247448d926325ce5ea441493bb1c0a388c6ee80f700e651fc41c854d0926))))) (q (q (q (ReplayFast.packedGroup 6 0x11436d800907520e7cbb593ef1cba3744143825916590cae77a848902963bd424486651e1a1c34320800906563594100869f12361c1430c80d31cb1186612984d086573bd424486651e1a1c343208009122e1bb430c8d472c7e35ec4089263123a4f5c34d832b0f72381c6be4811801240546a78e71090a5f3a30cc0090e1a1f3c3e8803304024f5c48e891f24c621fc30c46ef85ea523a376c00905121a3c18693d7123624cc77a84890cca3c3438686b707520e7c41b88ad0dda1bbc2428810915b09341298c7f1ab120de00493d7123e21fc48e92631e1a1c343e787d10066186630c8dca90231b6c375927d04fe300a30ccb0716121b5457d86eb054512260018ee288fb22b4ba14429a4fa5e72195c1e9040235640a5c4892409034e242927c812b02545f989f70d8e201a04ac6c90daa282c40340918c8a405440892630c3243ca001c47d1d96034c00487d50fa61f440cb84290122196433c8ded0c7a005484086ff07520e5c385872d048e3c342598e95000637a40ec978725fa3602048cecb029612cc77b842901223b2c0a584b5141219a425988370e16034c0048e890656283c0ff81e909ae3a8c733905927ea02548f987b91e1102462148ecb029612cc25a80d30122578400487d50fa2254477b8dab1cce08ec7e487b503da4cec32e8ddd1d460bd475386ae906f1f4477b8dab106e491c7e4414b88523b2c04895e1088600240a588d31dee23b40708e850e3a341c36284a491db3bdc3e888ed04e603aa476d59d1cc6192c00487d11bb2491ca068fc91172369c931842491a7052c04895e1088600246128d07094a011448c809102965784612842911a61f449238d1d1f92135c4768d84984b1c6478648d3829610a441bca0901c31f541d4839f0fa21bfc075868504f9000e325806309ae140c88188d511a6000c494926325ce20dcbb080e10c2e0a2c36c4a0f8cd200246ee879b1b8a1a1410081ff1a9637249fa8095255e37946f18dbb0f72511c4144a0981a607645048e5104021b146ac4a0981a607bc0f486c51ab9052e50484291d96034c04895e100121f543e8873d12a23c0c507814b0f6a36440f786c51a8d052e6e08d8503de052c6a54a0f8c8a110c26b86af1a0a22e425292631b96109c01e852f1c1636dc0b495c094131c2c048873d1e0623b63e887d508522544765889b25d6498c48e88ec92a309b4485c6850e1123b676586450cd200246f486c51a81226e03184d7263d1e6e6ec8dc503d23702214cf1301223b2caf084d5085223b444d8ef70e26347404895e11d96110c21484d511da002444d8ef70e26342c25284b51b56052c7e7879a91db0244af08ecb08521cca453c4b5150110a626a87d50fa6065c32c84290c7a2a043ccc4b31e1910a632c84d500121f4c3e7867f0f32226c733931311721e6c9318fc91b5600e425a8429085614bc327877b1e111e6e1d4839f04fe1e6a44dc4b30e1e34723cdce671d121c5c1298cb08f3319fc32c80090faa0ea43e9839f032e1c2c3538799096612d47338dab1f923a2413f8253193d1e6668e8d0515021a9c31e4701896e140a362c04512311abe03184d7279119c69738705082606449c1892f0f361e744038c630d8e3102069cecb0122578420980090faa1f4c3e787d1032e034c01e8f0d0c9619c432c847d0966308461f8a0d14163104215863d1156198c33c867b0d4e30f461d870f0d8a3c443c388068ce33c34069803d02060244af080090b321f3c2d386710cba152c35786690e023bbc29a8c51186a1b2c9f34701a892494c44d46af9dce3bf42598535186919c6786864b01a600f404895e1082600243ea87d30f9e1f440cb86710d5e3b9c2598c3f141a282c620842b18761b1431e88ab0e1e198c3828efb100e4c343408e631dfe1e649c146af8ce23c3404895e108fa12cc38c8c3a8ce33c34069803d012200243858f030ce23f2439e46718c9619a434f891d24c651242128da28bfb30b417ec57918ad034e04895e100121f44069852f08fa0bf401c84b51842283462084290aea15e44559263187a30dc61c8705123a1e3c2fe86af0ce219a409584f518651abe3ea87d3032e196431e867b23e517f6004889b0bfa19c63e88eff2f661ec4ba78e6285fb11f470582fd01a614bc04895e1001219c435787010966109c931891d1e06226e334871926f51c0617e86710d5e14bc00487d50fa21c0473882f50c42523c6d58ef7043208ec744871f2612247448f926310fe10b4000930b1e0e4f14384470185fa3c24338852f00121c0404985791d463bdc3df8669187a4a2c62b84ed20a91c067518d731dee1efcbdb46af8c8a193c77e46718a5e0bf422185fd0d5e19c43278f088d5f50dc32c80090b420e7c3e883a50b4e128c9818c3125b215c41a08c27182604d43ce8e2a8ce300246b9805d006619c49c545fd8cb200243ea87d30fa2065c2598c21141a31042ba863d187a30dc33d8d16829708ec0a540d381a611f60488ef4884b00e4bc540d39c161abc25984b501a6109432c80090faa1f4c0cb8dab1f923a2423e863d0cfe19e4733857b8c2a3c1a23ec4a31411109632c80090faa1f4c0cb8d73006617f47838679131218f2069c4b509660bf4004847d0af63094212809301a6365c6d88da71a8e1efc02e8a432ec9034e7518d7302a2034c711457b8966) (ReplayFast.packedGroup 6 0x65c24480912e02197431f8c7f049a4ed400297c90006020406984e92bc200243e787d10e32035cbe19263123a03b4747812b061a0cbc74886670f721a6a095ca212f5e3a42076d7c324c62474457887f096600cc38c8201054a310461f8611121a351206bc489012201f4345800301ae3a640a8946d1c35035e06980031cf608040028719032e122404897010c7e31fc12693b5001249841978ec527d6199c87c8df904321bba048c00509125f2400180d30012024406b87190c8203b473d8e5900b61bb44af824d20223b02076c0d3000a002400184892f92024406b87192f86498c48e8d431ca20804bd686a081af3ae47428e630066192c259847d0855024624497c91e06001400180d309d2578400487d50fa21c6432080911cb207bc6a186ed1236093438280d7096e366c7e487b50c42373493987091d81035e24480d309d25784bc08c3c81230024001800501a61c64be19263123a350c739400589125f2420d800301a600243ea87d3032e03b475e8ef7006612d43228dab0096024478386830c7a197478480051cce19ac0f7805b01ae3a2411d81b3011220941a2926312424054a148e0505ea3a8a06bc1ef0cd61c7c9e94005832e1f4c3ea84890836024478386830c7a197478480031d7a00ccbe48ef701a6002463f807d25aa076412680051d12377438f80570112209c1a2887f12420a9451083f923e64f8cbda40919d7a1224be48ef70c8a104406984e900121f3c3e881970db61c4c332812b1cce5c0432e8f090122001439b937b1856317462d891d24e2311c2ba80d681233af406984892f923bdc38981970256399cb80865d1e1201f49da868b18fe03b425a8dab0096002411d81b324ea0b342b4856723e644243dc82f5012104ae06980ed1d7a12d46d584892f923bdc3228003006613a4af0800903de016ca01895f1bba1ed474440ed9d7a1224be48ef7000600cc06984e92bc21f4432292df1156498c382891d01da310432280ed0912000c004812b1cce19ac02d976327c20c2c3c8978523e504ae32280ed091200240cb97010cba3c2451097af23e503b6244800301a60024002820303de3a8c733967b2f5e01f496a8f0923e63c1c33387b90e261a6a002ce8909125f2400182011ded000e00180052f923b8a002c0050911025626c8dd0800b00143808d72812302442dd40058e0203b420d80d309d2578400487d50fa6065c6b88d771aca190438c8683082212cc31e865d1af604ac1958d470dae510c48e891b24c6251c4a69449202a109c00280011a9e5efc30d870d1ab21d9c6ae823b26760b3417a87691ac207b404a476783d2384c12690108e1b1a0c9da807d061649d42a685670f3e35f236bcd710cd6199c6ac8d7d00fa4b549c6830d0e7a30ea195c4b30e32190497588af24c624ac48e869b0c2e19ac36c8d59044a01f496a8d5c82571ee4be840ed81a6002435b870f0e0235c46b286410cca12cc3868d5d01da351c09592eb115622bc931892b11ae247436b94430656352c3b38d5904d631fa3b3cd65082206440f688071ac21d54b3d8d7a86571c3c19540ed81a6359425986db09d257841d4839f1f921ed4310865d1a9635ec26c876724ea01f46ac828701d91d9e2b38d7d0f72347a386c0d30e02359425984111ae21994320870f0db6106c27495e100120ea41cf87cf074a169c14488ad122e1cdc6568d47187634ac386827f00960c3403b9261271a0274b3d81011afa35ec17a87670eca334a386cc3b05121b6c1d4839f050631fc65682550f351c06038883886571364380414b9c72575486f40d389125f2c7658ef501a6000c771814b1b01034e244832b1dea3c34320870d01a63c4a376c1ef0f2d034e3ea87d10d061c2437f86ed049a1c2c069881104025bba408c0092f5a1e5e02d8e128e1b0cac77a8f0d0c82121421484850d1e00241cf83a51d4a080c386928f126e0cf47128e6b18260c4c707470d8d161a1c73597891e211bb63ea87d10d065f1a195cef51e1a190434780090d6e199419586ed106e23b44088e7b1aba39dc18684110e1a054470a87d1090a15a46188a030ade309c9ca87971d21204677a832b11da20dc3768f0d0c8200243e78d810e1a498c2428811040630bc48f8033084a372c36a941b17e1247e6548a1e90233c343208009072e0e9474c8033084a372c4088d968e1b199438686410012247434f8d430406034c72a48ed906e1bb43328f0d0e1a190400488ed123a246c93187051d2a59ec069891f1aca35ec21290151a8e24cc6a7491facf6498c78686410012247c9398e591cde109480a8d911be224ce11d975e923f3c3436d926312a259ec3208009126627dc0c881ef123e13424fbce591b82109403b91611b212546320800907520e7c126828709a2396421280331b225e446e549338c8239bc499824d09a124ce7618de3084a01dc8b08db0923f093433286b72f5e498c320891f0e7e4e542428a06923f3b146f2842500ee45846d948ed9e1a1904004869b11a65ebc78d48d3acf6343a41bc6ed0cca3c343868641000600247588e7d1ad220dc4699263123a350c34d8e5d1c0e59ec76e48d3801210946cf823b2c7e4cec76d82f5202a37f241bc0330cca1c343208009072e0e9474e820326f6247493184251b96367c408c4b10476033cb17933a8ddb000c0a58ee28c33)) (q (ReplayFast.packedGroup 6 0x16002805300c23b5cbe48ef680c3014c0028ed709d2000c030847f1b5d01860cb80030cbe5c04347809100c2415c19597790006256c34197b920ae02440cb865f2e021a3c19585a1083216643ea85ab07564bb403082f7000a198c77682190842002402d80d301120d14490869f0c2211fc3218c9b14523a3a048c0051ae50186029800312b6197c20c87d50b560eac2d0839f0b320e940cb8061012235a46b097c92e024bb43418d711ab20cfc6be831117fd0246029800312b602443458ee28123018402980031dda08644ad8091125a3b4c73e8e9d1cba19e40fe805b2ea23b62048c06100a60014347830d00063bb410c895b1dae3a247518e670d065e3402d8a291e0d0186029800509d2000c6d7847f1dad014e002800312b60184ba28d731b56014c75180911e0e28ac69b81eb1dee19fc73340919d4635cc1cf83a50cf21a143408ef71cce0cfc8f982032da1014e00280032e8a36ac01684e911ba518c6d7895b0cc6415c77680530012367478484970af23bdc0488f070d0a1a0473380ed23e607bc3dc82fd116e13d462c4091800600142748daf092e3bdc32f8e711c0a014c6ce809103de05347338e2308164f7a030c00312b601843ea84190fa6197c986867f000a03841868f0702565ee427484d50e6e311a095c0051ded03866c087d5000610643e9865f00c24c344ad867f20ae0bdc74a8f0304023c4c048c05d000a5e84985406180c2001474a871f0e2e3c1c001824f12b50186001895b001201840488e851ca219e474684d5262622ec46b812b0a050246004800312b60184048800501c2093e33c8ef681c30174001895b0cc600240708e631cd6135422688bb11ae2204095c4b1092e4a62070c0050012079c2bd409187520e7c6ae8d591ae219e413f8d7709aa094c64f86a7196101860048061012235746ac8d7703d21852048c68f0006001482b8009065602442bd8e88812300147334061800a0184733800320ae1a3c195805d12b61a0400280d31d2a0024048974281a7000c32f8009005e47cc702920f1ce23a8a048c00312b61a0477682190012208c41383450e0a4b9c43f89212706484c49782a70c2209341aa87951e2a3aa2030c00312b61a0436d8413000a198c82b82cd1dda086432f80090f8e35746ac8d7d032207a4034920f1ac20bdc7388d7b1a9e1cfc3dc8a210c865dcc48e891b049e251c9ca92e70ed21dac49793130b7a14c42a884d30d76225a002c0051b02024400180d312b60024380812b0d0a1b14070870b054a37447698e7d1cba190403042a58256000c06986c512b61a04342809100120a9426b8dc11bca1e6c48993e91b750a96001895b02561a04342870100a6002490e839f0b421f441d285a70ae20d1c24c84268257034c04884e902561cdc15286c508fa2ea2152c7011db2000c24c92050c31024600180d3000a256c33180090d1e5f2433c867f0122126c152447d89ae13546f044279a1234347498cde854b35a46ae8d771ab21adc26a825312764c4a069c00309d236bc00284991b01024638e870f1d0a19e4746400589d2000c4ad8091092e034c3428005054a5d1446e847d084e1226ba48f0288fb1c647814427987612dc6db42a5854a1c64001895b20ae024424b80d30d0a0cac0028b02854b000c002895b01a61a14048849705490cae04083a907560e7c18682012de10a967428e630e3a079c58140058006024424b84e9000a15e4a3188dd0e7900160018091000a4f540018091092e13a4776905728c603b4ba2873c81db0ea41cb82470a4e0abc0c640d38006024423f849709d2034cba288dd02561ccc076412b8e321c3c77d40ed9b6e035c25b8d1c81af3c4c26a8ee281a7000c048847f09d2125c040895b0cc63bb400483a9072e091c39b80d30e3a2c0c10081e71cc61a24186963f1da63bf477d8eff0826017432484d50d6e1cfc2268a9729bd034e0018091092e13a439b8eed07520e5c123847f0102256c331905700120eac1cf8e7d1d1a3a14209805d09aa1adc38786412616113454b830d2de222e4b1f86892f3e4e52048c08109d2000c4ad90570cbe00241d485ab07560e5c1cf83a5032e4a64a2b8daf2e1e150c18180912f9224b4b8086830e6e1c64ba396f11855024600194570a860e942d584e925325c3c6d7800512b600241cf809101a619e43428681068e1cf4ba38d111a2a3a42069c4e901a61ce4ba340d39bea053470a4091800613a46d7800512b6002404880d30cfe1cdcba38e7d1d1a13543878d0a81a713a41d4839f04fe250c39c97471cfa39446e28e8d09ae2fea048c0030b5613a494c8eed0b32133405f8daf12b619e439e922d01c1001600180051dda16ac2cc84e9099a034ca2b85730121034e00180050aee3bb42d5859909d21334048c0c70309001694c857528c5000e004819701a613a4af0800309125f24002809118fe1a2c9da807d2e020c2c31f865d01ae4b5413592750a9a159c076812b1d823734bc084d9175504ae38c84b32f8622ac4579263129a235c48e850302563c3c26c8de2825704ac26c8f110cce4de2095cde11bca1ee471c40ed9d723bf477d8dd91dfe104401984b308561adc33684d90e7e4a5c53f88f681af122404893b500fa1a2cbe48003073e0e9406b927d24ea15a42b385751c420d040a68e03009e0bd4a1a8c9281af) (q (ReplayFast.packedGroup 6 0x6ae20c8ecb0006393401f818f081e4a549ca81ab0e031b2478646ef8ce60c2c196879f1ce6254c45e892e8dcb1f4456385e10f9e2b140018e4d0c5e18e43d78e0706e239cc50b8a6703ba0ed4b6b46d98aee0e5c00183a50a5e009c00a84191d9614d47058129060214cc3e787d10c5e18e43ae8abd15961b643c287af06e229b41ef8e5a8db31f3c1cb8003074a0c04726841b083e15c478d8d15105a128c7398d8103c2286a36bc7cf0dae29ec3ae8a7882931064765864f00060e5c1d281490d8a292418086d90dca119436b46e58a9a106476580031c9a106c771862f083e002445592e7125e39cc70392af0ae11b6655387d1155e18bc31c8aa10f5a345a0a4c4191d96000c726803f0c9e106c77183970fa20e943178027003a18e420f854b0db20b3418081210dca11942ba80090f5a22ac45888b51e364b9c4a488150e7e20a40d4876b1c5e34540a4832d094639cc0f08d808dcb1f3c36b86108db31b6437285750dae291a372c7d114a6293c31786390f5a345c52546d9800639340c784191d96193c20d8ee30fa218d4317840f004e007431c82d91d5a1b64232857500121eb445592971e361c1497386730e7e20a447b8e2f02920cb41858e7300d20724989824d0dca1c2478946d98f9e1b5c53d875f14f11b5e20d8ee30832007400a808d2ef91b160018e4d004e005416682dd0252382a35dc41d083e3c5c78c85ae8d4326c495089948ce3175c06384ce8cd74ae42fd466581be412a32ed52513b119265388a77083a107c53d86cb1e163c342d7464589de26b230dc61b09be135480d461ba272135c80f46199dca060a30bc15b0b9a0c9a30ac2a924ad184e54795071475184653d803d13c1183691f8e568c13182454486d51465182636586cd145917f61f792f6853f219414f454f84463832289c5130a2e172419344e5844e1392298c01d00460392272c4b91459138e2fa85ae89a70f0c8044487938a274c366898e807b00f493c8427884a106c20e841f0122181c30584671dbe3b8c2d744258832181c3058ecb1d8e48921d5c4771f290c362129016826f5c2c75b4105803a005404640b99206180a056c193032a220a04cc9410e4100f601e89bf026e024630786070c163bcc77a9224807b04dc3018091007a0c3420c8903108a482c1d590171ca6243c08180ab0ea6589c4da4091861a024448188452416394c25c8caa812304dc301403d826e180c4bf830d026e269c2e287c9081e24044818905119623a4422920b0756206480b8e53121e32ac541803d0122193c45588af151615d449588330eaa2a1408285dd150202b405c80970132283427184e5112a0dbc86f854f0f850c3609b84270832106c8d88137061a26fc4d38161093e12743018f93237a240c422920b202e243c655802f139a1efc8c0818d0816121c8aa430d884e18341864427883246e209bc9a7026e134c4da84270af226fa269c42709a60f042e295a51566146c864810d0a07211c471853889a715dc2ba8abb2b4a2a8a213c5c5084e12c42768503120614c42ba84d32b4a2a42213c5c50c2e240c2fe8614826f269c21384e90c12184c30885c50c2a185c48140ad815a1b244028807026e11243c9855c8c2f13a420c88451ca602ac26589ac8c2b17fc29885df0aea2a42309c4e90af21544541461195462a1c2e795528c13109c1d589030bfb17f42e295a5157617fc2ef8a988a6314c42ff45fd89d21544ad28a8a8b770f7c1fd457b86d65c422a8c5c92aa514c62ef85dd1529140e1e088452416562c72944d3951613b454c4427896a12ccabc4425a48a32aa1d5c8452416405c29a890e86571d4c081956e864f1f442f99224861b10647638ecb0c12489217ec5a52bb50a9e19393f0854b1f3430b86d8849f04440858bde838f30340868bda8297191c34f40ed812e4c52070c3bf0d9a16dc3ef40918c961092030c2252f31002601f842c800b172cb2b40038006415c1cb83a5000a018424897ba800b001477a800301221f5420c87d30cbe4c34789800312b602443448f1b0012000c82b82f709224a6425880e11dda08644698f191e1a190c0a540e18006256c048867f000a3bb407089251dcd0246002800312b63bb4076892501223b9c33c849702571ce43594091812200140018eed01da2494778905705ee3bbc39f8e5f0cbe3a044ad8663059a002432181e90f725d8c48e891b128e1c14973876b1e0a4d1c2978dd51c3e515c977847f1ada3b3c249854d0c2503b6048800320ae0bdc07680e102561244069800320ae0bdc04880ed01c204ac248800512b610840e3868d19525e8cba48a1e838f3c34001905705ee024407680e1025639cc02d80ed01c2190436d80030922515c82b83ab073e3bb473a80090f9e1f440f78c2f18622f7478d85c511a617f40e383e529b904ae001800512b6198c82b82cd00121f3c3e88eef1cbe36bc46e8ee91de2190c39f849908fe518c3dc8d6d1d9e14bc0f7876b0ce22512076c003092e36246d740e18006415c1d5839f1dda39d400294531dcd0246001895b0cf63c0c001895b0d021a1c0308e731e26064400184912532415c17b895b0cc63bb410c80090122000c24880090f9e30bc0f780d381263602048c4b11dc63c6478684130c861adc86f89271252201c48e87551c71018677a800580060014029c4990125) (ReplayFast.packedGroup 6 0x15e454146bb8c12181c4df408d804e106c00e801508321cac04689ee883f18244df803d0c2e1aec20f8a6d15962b1453d83df0aee2adca69897b10ae251a372c6070dc91aee3048427137d05260a486ba807b18244df803d004e14342a8463588161fba01ec41f0fee18d401e47f78c12183c4df46ab83e607740fa8f5e8c6b26140c18609137e009c00a84190046182c30380cb0d56568c91286350166263a31ac4190c6a36ac2598d9a8d570abc00e8007244a0e5c1d480030481107e30489bf0c0e182c3e7841f244900f64f1803d1519191686590d703ce3d2231ac60f1b42368c30586138c0e4892304c6db0c121fdc4408613135a19144d146138c6a009c15683ef0d56220477a85f90d721fdc2f0860903ae1b6c00e802313ba0394a8483c711ba566c3008a0d25ba184a440c609112d2196094817290475dec17f4811820a25423fbc02703ae2762355c02703ae1aac4ec475587861d52355c6090d5613a436d96fe8f7b088c7ea46ab91ba5424432465da1c6192688581e921a919162da8ea08c6b009c0eb86350c5e1c22304c6450c12009ca8481d70db6178c32485b713a51926300890112e21972322c9330bb5182620e841909d22044b6485db9102274a289d6972a49009e28989bf2b8626640134513804e13a42a88027138a19144d8402792be570c00a8023004e185c2ed80c90a25176e2e58a0b083f0e549324027804e062a0d5c1ab083e47bc3dd919e883f1ee43df91aa835746a48fb87bd23d902e628a91de804f02e4013895f03563b9420f41ab8c4e18e43bd81ab124e121c8f8875d13a5144e3e885f30c16107420c9225099e3c2c193c609158628e43678a8c81731dac289802712be570c317862708361064b1585db017226fc2e385790c920c9c355860f1245176e20e84192e75144eae185f3083f0614013d5c30c2e009c2c1861702b61f442e992250bea1602013c9f32b86185c3e888ed0c6a18bc38195c302b6257c3138015004e09b428981b7093e18bc31386ad0816208a013d5c30fee17d42ed85930c6a18bc3818617137e0f1c0ad83f112be1f44013801d0046103428980e5093a15f40a28a0d075a09dc1a38419083e0ddc09087e70a961d4c50785b70bf6240c90584870fb1283e5618a39158a548c50d4a0d878e056c317801d07425a4cae6495fab861f4431a862f003a008c4af815b07a228341f88703041a0aa420680e52d265812476c8ed0a292836ae1895f0c2e062a4f9c62f0c4e106c00e8015083227ca4afc985012218d4317870312be008c00a80cb0c2a0632505c5cb064d257eb3e895e941350bc2064a07adda180a501c00304851b161f594dc817302e436249f7af9a22fa4f9c6ad28bd27bebc1977093db0ef411281648c2724044818971241654943098aca93d3000c1d483970552090a4f2c3c9081917f615485fc93c31064b1584ca93bb2194b7f49b5876a4e3a4ced70924064df24ccc1d7138a13d44d849958b720eccbad49898b6e0ed4bad497f857e582a4afc03d13a513de27b84fb2e65254620d841912a246cc234895388e23e2a4a8c41b083246b41d591c2929b432408690da929304d41184947ae122ada0ebc1d7128b0fe4a22494388ca160a3b4c3f70ed124ee96783fa926f5af44814933acfa38fa496c4ed0c01249e4f7803d158924964f2803d1535247e06f8ffc922f52fc48149138726402246ec5b70b6a2a320ebc1d7134623744e9890d8bf2572246ec90d11ba0ab42db89b10bbe180448092010d4124364d885df081627342db85fb1202240c900920b1152266445692d71339237680483c7110300f44c241d7912e075c4d182cd09d21f4446e92db0bea26744768881130923b60ad85d7244923764ae85f911da189c31c877d004e005409188dc91db257431386390efa106420e85d7099205a446ec57d11a7106420f88bb8b9e152a45ac3e72e51075e45a862f004e00744d18999133a4b6c4568371055a075c0a282c0916b225c4d1895d13a622c62db972e910316e42fc8880912f225c4d648ad86e2134a44bc4ed13612206b9789be90cb16e42da89e2906f240430148238fde262240ac4ef094e5252408c5d52aa5201e04381588f9b056441f88a107f51f1eb8481352bf11ed61af83fa8ce3107420c86708f37081c3cbc0df29d91e4e27795048ed71744a9647698df20a0a3b3d21526f91d5e1ea81728eab0dc49af470d876a557236bc3c30dad0d3e15d834f0f2a5392377d0e121a6079c7a946e58f9e056c2ec922482c7489c0b146d9a37212e47f546d7857e0dc418146c593c627cc00a8419004603444ee95070daa25b48df8ff311ca12d4301453387da0cf205cc03d151a005420c802301a228e40598eb71fce3fcc42284b30171103e1f494dc8293009c00a8419029248940ad83951d8e1fac2998125081e3822299c15b0a661ae2308c15b004e00740a28e2d0c2200f409a8ab68c2304d44f64533884e15e4308440f8a6a06ae555803d13d105263e787d10c5e18e40a481ab0f5a3c6c207875d15961e3c55b440f8fa218e431787ad1e36106c7718027003a2acc2a981451c5d06ae2a6839700060e940a4852f004e005420c8ecb0a6a382c09483010d8a14cc327841b1dc61f3c317801d083e1b5c23285770db22aec56287570dca15c478d86730dde06ac45c892f157d)))) (q (q (ReplayFast.packedGroup 6 0x1f3c3e883a51e061efcbbb8f190f5e1ad4310854685b319c416c8ee30d16024c6c08ead02a2118471742d9802a19c40cc87d50fa60d04781867f05b218f21a0cead012636041a087fa85af0b5c0d443418cd2000c726864701263604238867106823ab40fb833b2eee4cdc0a9891b1c164b9c07b84930a9a0512338c30b1d5a000c72680931b0207dc018839f0fa20e94739833f067a15bc771938310ce4a54a158f1905ae15ac0d494190c8e3c0a1a0cead000639340498d8103ee00c41cf87d1074a19c418583410fee39cc19e814100f63b8c9c18867252a50ac78c941905ae58e478147f78ce23ab40018e4d012636040fb80310faa1f4c3e8807d03a2072c7718ded05b23c0c23886691862300c04888b685b33ab40018e4d012636040fb8397074a195432b96dd1e325df416c8c0a86830e7c1d2833f00f20d02338cead0126360433880790ff519c63388f1b0fee5e1477147f78ce23c6c7398ead000639340498d8103ee1f543e886770fee21ac9099293049a38bc0398de904b2390478947f79ce619dc3388f1b1d5a000c72680931b0207dc01887d30fa24a5c3fb8f192856216c3829213252638bc039856b1bd21edc12c86811e251fde3e787d10d6a4ddc35d852f1d965e9478146719ce6015475680031c9a024c6c081f700624c5c433929528563c64408807b1dc61fdc33848119d5a024c6c087fb82a238ba3fbd3772ef91ed63e9839f0fa20e9419f833d0cf65e4a372c0030fa60e5c3e783a50dc91cae0018e4d0fa61f3c16682d92c8e3c62372c6551046591a35dc7d30fa2569a2a3d32f0a8e0bfa16bc0031c9a1f3c16682d905ae3c64a488e0a8d4318843d64671873e0e943c2833f25c919ae00a80031c9a1f543e9866b1d2a024c6c081fb03c23c0c73981990cfe18f432b84c79b123b2c78685ab0b323bd4263847509662e02335c0031c9a07cc0ee8d812e7239ca31cc35f1339189e3e796a10759184e00a83f3041a0afc13c957302be5844b1e80292d6e59a2213c3f12c1d059e1e080b302cd08b60d0822c849f093c1b3835f183d093e604836d181d071e12781c6883700546e98006829300449a44091a98647fc9504027857e523200ac027083619ac4df801502b617342138091029229cc30380d72449052633589bf002a056c2e686e50af2189c31c877b0c2616840a44015802a060a335c5f9002a062a317c3af0f69185e2f987fa8c230ecc2dd46099d1a07cc6bb45f787ea20022edc3eb2a9a3982082c3ed020914461b892a4890f1784727441987d24aea046c3f113c9008e816968522e500761f782a92491005620c85db0832121c04689bf002a19c42f185111202480400a8027003a008c07292cb0d41144644b8600890f005404689bf11ba19c4b8c44258cd652b220cc08d2b9100560468015030904161b89406802b0054047c5d92a59005604689bf002a041404784e91286180c481920b0832142c4e6898f13a60efca8394bd150510665138a7b14f257ac53a4015802a263c04689bf011e13a408286031206482c317862708321ab4507441981c20efc55294bd15810056243801483af075c86e90eb03fa3d3a0ebc1d71f0207cc8a641d7ae6a07c47b84015811a26fc313808f09d2007400a840b234606dc04584252e7e4432082c41902b604142e99225011a26fc047851503ae14442ba85f6883b0fac73044198832174c1e392648833174c04784e9011a26fc20e8419099e05a446987530c06240c905898f13a615462db971a8a6356240f081fb227d139610181f91ea910964fd8a130bc65d6450d40e787e21ff2068c3bd2191023e06889e1011d0346047841d08325b22047c08d137e034489280d10836007400a841901ce47148da808f1f3e11ac4d3432783e24412073c0d1004e0c9c399881101cd0c9e068862f0c4e1ac2073ca2714e21b3c53b40d18c4e005427280d1036e4412068c4e501a2039c272832681a3005420c80232a12477c06886d9084a3faa193c32723bd039e20d801d002a1064a2f84e5002a189c0db910508ca009c20d801d00461ce4156827501ce128c8e391e32276410c4a782ad04ea3e8c0f0913a89cb023444b89be820b14c4be08de90b42041427485990f9e1f4404689bf09ca2a7454d8a310bc216dc2fd890324165c6c3a9814889cb009c26f8f12820b166420e8419098e041223ec5e10b6e0efc20fc8170fbd0416013841b011a26fc00a8419004603340828ed71e0e3af47748dab09aa229a082c0150046033400187cf0832041420f91051d6a13946d14425844e28b220fc4ed1359041654d8a810daa28c205ac3a91405023630586070119025623684791f11023604687cf2d424892046c60f004e060400e80230c0e03940469225124a025423e8eeb09be375204ac02708363b6404a8ece811b02342bb8610811b04144d3841b0832376c6b580b51ac500f688296f52229009e30489bf007a060401384250c1226fc01e85cd02b61aec912841f0fae189c20d8639083205247658ee31dea119c2a88a58804f109430489bf007a17340ad86bb244a009c287808d14b1109621286bb083e1f5c30489bf007a173430b86270c72109c53e81490aa315e43bd4425883e1aec30489bf007a173436d860f084e024421281490ea615444b189712a4915461da87db2b0a12cc2de855114e2) (ReplayFast.packedGroup 6 0x36549f0466b8be603aa328c4ef127918f6a3e93ae8c3b11b427f92fb2791182677684ca8b4301dc9444599876a0a74b61454f8b6617fa2a4c7b310e21eb200ac0152d95151e00a971c898f0054b6944c3802a55f225cc01529f512a600a96a689430054ab24493802a5052247c01529e5118600a90f488bb0054a08409d802a0272227c0151ba510be00a9332885300543b7441f802a49ea1a2c015243d0d0600a9318862700543b642dd802a18f2014c01500510b6623693550d5d0b5e2a292a2838b16dc2f0841e834f0124a1d414b8faa1f4448540d38b7a40d2057c0af01a631c43658c7281a71b543668cd2815f335463a86cf19b501861a9962080b307740f98d58808f000c7288e3703c2357201fc0030c12392201dd2f9194a327a004c03b0012011c78180031c9a024c6c081f3098e3a5201dc009008e3c0c0018e4d015e19fc73981e101a5002601f80471e0600ec771800900b2195c2d087d10b4e02bc96c867f1e3639cc0308e2f0ae2154c62a4059800639341d483970fa23b2c2338ef51b123a541218f0d04462ff201fc009008e3c0c01d8ee3007e19ec0e2403f8012011c781803b1dc60b5c2d085a700b200fc2b88e73034e018603480af27d219e46c08f1308de3bd46c4944b1d2a3c340308db680b300ec77180471e06002402c8f1b02960e7c1d28c530f22305c1a3867f038b02bc0d3414b80b2011c781803b1dc60b5c4168e7318a61e449c18867252a00240238f0300763b8c0a581a7a68a5df20a5c0030296393202cc0471e06153403380591e35052e9e193dd1e32194470540678fa61f4433d87ac80b300ec7718009088a1e3c62440098fa201642a680091ce65ecc6188d171859002600a80471e06019c789867900b2153401d8ee3000639343ea87d30f9e1f445028c2f18624d4431e8f190c7e195c765800910ce4e0c185879d0f6e3c6a033c0471e0600ec77187d10db630c4033814b1bbe035c36e8ef50e6230aa033c6db037a0ea41cf8e9504fe128202cc0471e0600ec77182d7184e0164789866f00ce22fc436803f1ce601a40e2814b8fa230c43758c22807f16842d3803e80cf24bc2278e7300ce20b47174059802a309c0238f0300763b8c16b80031c9a1f543e985a10f9e169c33c8a05185e4d4431e8f190c7e195c7658009117224bc739803f905a381c2b84009807e498c94a80090eca06a2023c0d305ae01647038e73008e00ec77186690006393432384712f2e1a047898e351dea052c9ac84928297000c72688bd1242344c0a54059808e00ec77185a10b4e3c6c0498d8108e2016471785710aa6309a02cc03b1dc6024c6c08471000639340188f1b008e19a43238413031e1f3c3e880591ce60b6499b81a706164e0c9808f0d10ce21b43c78789252a187c68c86c912110b66238805d000639340188a42834f00ec77184710006393401886690c8e1f440d382dd0f2a0b6424992e925c50b76980878f19c90b6623880031c9a19a43238413031e1e543c5849311721c049ca41a78f9e1f4468c879119c501660018e4d0c8e00ec77182d70fa20cb423886691862304c3ce879126c6124a023c0031c9a07ec069403b8006393401d80471e06078c16c4047807619ac70597af1e36000c7268397073e16643e883a50b4e19f49a88f19060e0b740578ecb0a9614d466c893519ae1e44be28cc48077016401d93931e0500ee02c831300763bd423c907b1b0100ee02c80031c9a191c0238e0b00764a5448e885f12565ebc78d84291e260d0426181a71b6d0d06333868f095234549a641a78006393432384b11e1a089c86f40478006393402c8fcd0a8a188495f8f0d09620d046db8037044e069c184885f1bd220cc023434180b2151495f831309863bd423c8d8100e24ea2189c0031c9a191c02c97af1e3616ac2cc8313068238bc1a2803b1c16151495f84cd26ea4ea40b48d81024e00c4a3a434590b64a54382891d268e28847398f190332196cb80403b8006393401d87d30f9e06a432882cd265a3c621a0c0592f5e3c6c0018e4d08c215a431093c31f9a3c647058a2125361942189c0931b02117471795b300b25ebc78d85491f9a151478c8621257e288418484c3124237a4a348db680b35ebc78d8ecb0626024c6c0834100b23c0c1a2845d1c5d0d161a280031c9a00fcbd5434580063934329803f0f9e20941a29263252a248400481a9144214bc166877f1e3101660018e4d126a36247178e9500b221741118f0c86833bd41898ecb2bc21e6461043139d960c4c781847701a50c4e0018e4d1d96194c01f83a9072e24d471783131b0211d477a8d891e1a090c74a854f10c24a5c0a68e0b0c1e160c297842f096212e46db8169019d0c4e33e8ecb000639341cb8599074a169c038848f26a2382c1838f190a9638a216cd27d1ce50b5e75680931b020b641a083131e06151c16b8ee30ade1fea16bc0031c9a191c0fb803108e24cdc48e929505ad151e78d83131e060b641a080931b023ab40018e4d0a8e3b8c9da83411d5a000c7268d8103ee187473945478c8e07dc0188471266e33841a68fc086270b6418986bb1e350c4e00a8ead0e560b641a0809300061f543e98397074a1b941808ccf198e293418883131ce638bc33f84610c7a3b8c32b977c86833ab41a086bb1e361eec3728f1886833ab400187d3072e)) (q (ReplayFast.packedGroup 6 0x1b34508419d81c60fdc3e880db133e004c0cd801b00424f3410e84a91316270c4e786cd0c4d06364ea80db031a038c0ce8257130e0c0429981971c9618dc31886290c76087424793cd0efa25445348a630ebe443a299c18d01c60fcc4cf819706d20de487843018026006c04586310c5206640cb86ad0a61095e07180db05120664009801b073e2814739825703c2237212bc199033628644408a00833b0adc0c6c6310c52004c00d819c81c718c431480130036038c0c6819d81161ab44a7898681c7038c157819d133d08760ad83d12471067610e87d101c6036c14493cd02b60f4491c83d7139e0ed41fe889d2402067210ec9d501c60abc4cf80db0512273c4c98773113a25c4a6189ae81c7036c31b86310c52066431d80e3031a102c2028409134e273c4c589930f920efc1f3821d13a622f491c89d51ce6095c12c899b0a664d0a10ec7c91316004c0cb802102b6392c75580c9130236d4180821d132d269e6f38de92471063606d8289139e267c4c98773113a48040c648dd8116360245ec405081222f2440c8812bc922de1e588708c4f18a431d877d11ba47c20cec993031b4a844d740db81b6538c06d819b033a062c202862681b7036c4c38013032e008420483d3079e0f544cf82b7131603244cb898106ba06847e580b31352269c0c640db88164d4c45b80db29ee0de41f982b0945b17543f54829896a119c926936f10512016078805f1009002e02f8097001528ae162952e9453197c7384a2788de373a512c679267d16462e084a70b2128861559236943f16dc3af895911510cb62bc86b086430cb41908100914f0f7473c88a72e490cae195955693df0a344f747bd8b9e1ef2497c3e3125d18e61d7863882cf170c0b343ab88e60eaa50ec3992ccd0a3e14795f09437010c90e4a17878a5712288c3ed0a21285632997409427195499743a987360ea205ac3970169283e0018e32941b000c6aa4a0b800638da502c0031c990b4e1db82d2843b089c10e425784b2095a501c0412bad27fe1f9969293fb1a24a59417182b605c24fdc3cd2c5d27ce1fb953693df0f6ca9f495b86b652c2230c95b20f90bc600182f087530ea423049e58bea4adc3fd87a493c717d43d287fe93c316dc58349dd841a4f1a49dc93b0bfd276e1ee8c00939b262c14489cd13b30f14b7348978512225c82582512285274e0cd819d0fa20fc41d649cd933e262c14493cd07a25b9a4e4c3f7075927166b382552a4926fe2e197108cbb066432e89b1223e078c8b549b183ba07d489f46458c8a07740f98f58935b0eccb9e49a78b9618a431d850d0996361c3f149a387e60d1a2cfc1990336167a4ccc5b70f15263e27a8994930b3d6c0f18f9692bf1b7c9a147238e4654924a8d3cd1489253e0cc81970c69187e3b187590c3d251e2db8948865721144818e6c85b3135c16c4301833a065c180832b05fd250e2f994ce927b078c6ac4935a4ba5762499c5e325ad24be09994da9257359cb099524924f17543f149258bc6242e2db85fe921304ccbae48d38a1a1cf23fac3cd2e591ebe2db95de8eaf149c0c14407a0a23efc113905c84a717643ab4143aada1842012c40707e2275431d840707e20fb431887af11a60fbc1eb8199003600940a189090bde242c4fe8a150f2204cc846825104a61fd2485c199032e242c3c88133210e0774846490b946a0a2c52049098332242c4848791148206fc099908a921728543c8890982664252476c1a121c5234e20383ed1335225e36d802304aa094c81147bd8a165142299c12d0a65101e3de86290c76101c3e7877d11ba3c623dec407072e103420387bd080e06640cb88971ce6077472648978332242402347bd86e228544ff863b0fa218c43d78a1d0f223c6a203c19b033a101c1e488ec880f1ef40cd801b033a101c46947bd92161ef444b49238fe61c3c3004897878628dc314863b0efa225c1e18a25078e276c0cb956f2352443c081974c8f7b1ef448548d3875a056c49180068f7b0f1c4698923032e24943de8fd9124b065c113822521c5248e00980210191242e0cd819d11db23b41d648d39e16242c91c46ef8dde234c88e81e11ee919760cc81970cb92476875914d04423f8248dc6451ed20784888490b878e0f0c4c089cf132e1714b228caa9213004c00d808a91db004c00d802102b6032400348dd9392273c3af899691a707cc0ee8f648a6706640ce853291730f7445c907e917f0a748fd48bd9d5a48e245cc96f103e18ba45bc15b0f9e0f5491c48a7913a16149e84897946a28943af8a36910359b444e486da1060ffa361c38f0679167e1f982868b2f165c40085930b3e49941c986c28b2f0e3c1cd92650b2e1b0a435c45d255921861f9820d02b60f441d682c5246e02ec060802890bf13bca6544fd89fa2e2c27a8b8289fb13f42788ba890bb2f245e6879116c9216ebb38b15163e1b2c5914833ac0a032e00b800d01952096640817a90470afca8048118f9216f444247fb842a503a3fbc15302a2413a3dfd20325411ede32a926a8f4b1e943d082dc8f330f7c1b694d3109618423c5c3b529d60ff23c4c5e10b66205c83f46afa4461abc730476f8be65d5a0b1c3b302c618423b6c3891cc11cae1b6937c8e0357e40bd46e5ae424a8235dc3b306da574486446b5826a524a357c8e310a519c601881e100b6) (q (ReplayFast.packedGroup 6 0x13640c649ab9ca65ba45e185c30b7e2e5c4ef8bb093430aa4b03899386e22f044c6ca3f16c5260e2e183eb137e3a1cb744935853a2bfa20bc41711d754245e144179782105c5a683b507ba0db4914937d1762227c9cd920b172e4e3c5df8943166a2bfc14888c184ae2e9220bc3b517820d849be889d113e4804443920b082d14e62f68ba488f725c490083d1018e2e94950963b166a28845df441787a20eec3af88a90b822e5c06394c902062e9417292a1033e2cd420ac20d0491104e5a6881315c2227c4819673124a2ddc208c18117790e2642889751d3e58a41c1c785025a0412013c3ed06e2009a0c3c3830a7216e42f18187082224d42ff87c907122404481823124022114096898d14d604d494e92d7156a294452a87a9020910460c38539082a0e0c2dc8ac90f9224d20c3c1870a72178c1c185b908f6104c49a88eb1dc211fc2c14187870614e42dc816108f624d40c385d10822595c2a18ec8882b14e42f083830b72105c20a87cb253d1f8e354873c8627174418987e2910317b406f829510d9165e37885968aab02f40618028891f081c2474383870614e229ec3af0ec214f41fd438393960e0c2d885552a5a23021c1c88113a2260c2ec952d13420db42f183829103220429c498d87f2230249ac417082a178c94f48818bc6105420b87c90b6e2214481890a8707105c20a85ff110224041c1889491df16dc49a88a891d7104420b84151d924a7a460c47b0315220620b841512760e2494f45558b6e274229cc47b137914de0df831c8a07081ca51447b8a72140c4408a5f0bd21554537853714ae264c47788f31182216473083e7147a250c5328a6108f6296a440c5550302275c3f489d10a7222044dc48e785521d52440c76f0f0a17a43e484170826105409a855f11d622142e289828aab155429c88811561155647384130aaa1f2c20b8413082a179c3c793da91cf14e44dc41678eba059a29cc9e3131a170c2b985030822105c20a89b3021a14e446f88e7109a3a5c86489d10706274c4e1498d93c615cc2088417135626cc2df810d0a72239c4268e9701a22744b3e898c93c7260c0c085031341232625582dc8a7b232429e447b8822104c34984f308f5277e3bb923293b3116c9448621001a10f24ead2bf28ce5cb2408c45b298a20424e6c43b0872003487b48118dea185a281c503139a26e2281c5730a0615cca8489cb136620444e849d38bde2252281c5031305273ea8493cc939b17a44c992c52e11140e2088417136616fc08685032ba50d561aa9228938b536486449c393421fa44eb495186da25424d7c161030526a64ae92c307aa060a4d3c07125f9267e1da937c93370db491448c38d9632aa408c411082e1d742de92f31cad1db63ca83e3027a39922aac555293a5c8a29bc5770822105c29b88e1137217a44c988f310b25c243b688111102230c3f4899713be16fc08685389187104453780050ea657740c089f4910317a44c988f310b21072408c76d0aee15e44dc85e9132623cc42c9709026a29743f4962915591db62bb85790a6e26e42f4899311e62164b84876d10222aa452e85c50302279a408c417082a20442df8a6b030227c23b6c5e9132623cc42c876d110114de2bc857711d614dc2c28993153e16f42df899b156914de2bc85770a6e17b42f48a928a6f23ac20b841513262a7c55888c3156a14dc46f88e7112a21343e58ab90fd2297cae9899b93d6265e1ea94e28a6f104420b85370a721d4c0868ed513d5230e2088417082a1f243ae94b91185264e20b8413026a155a29fc3c3261d14f629e85870a7d19c618b8670931f08dc178498b8a4e04841e6960d046e0bfa4c3cb9f09da2eb24c0c2bf28e20c1a4a8c29d07fd253e8cf8fad03d644fa491c20d07220b141218a21122b012c01448dd8ba6107c2a548bda40225c44e24881882a105c44245558b0e16143c7855481a741fc069896d0b1a23942a7486b869a0d4c665421f80924a1c092421b870e087c10d955f02c9218614d898e8f7f013cb2f47a5841a0a1a3bec39924751dce45288e5113a25c41ef85e10b6e248c4cc4099813225aa332c06913ee4c4a009c01313c5197600989e48c77004c435463780261e92318c01310c1184e00986128c53004cb2545478026151a263c013098d189e00996f28bd7004ca2e44a1802612822cfc01313f9124e009849288bb004c22e442f802610ba214c0130851107e009841e868b004c1a2453380262452189c01306250b7600982dc8053004c014406580ca4e12170c1a105c114c6375879a895307cc7b3419783ce3d52012ce4503ce07cc80340138026065c4ec8024833307940f88f44832f065c4c389cd052e267a0cbc9870332004c0cb95cb0cba18c431484a30d61123e1f4920c86035504180913d03c23e92180c1fb03c63d8212bc7bf0ee508763708664833b43b47c181e12251066e7f29197096e468a0c6c0f1006a002a071d59f225a43c40f08f8681b7077c89f4021a33e44b40f190f0803714c4ac490d503de442a009c18d01b6038c144801b0042004c1da89d5135e57941ef85eb113a25c43f986db01ca167c030899a8027038c00982ad133d063607180130336066437c83f7050e006c01080e481b7036c4e7401381c6036c0cc80130036065c0c6819d081610244e982a90116354c7858a1913f2) (ReplayFast.packedGroup 6 0x228c2de920b12822ec43ed821b166a54e45d286db0e4a13cc167421b840e27bc16980ab0a4e2d320b2c18d177a058c5bb8b1b00c2250c0b28b34831b51140b1c0b12a1202c40c08bbd0bc6058c5df8b1b17861b341df8dc709ea2e920b1c0b111d6018405883c702c62cd44a1959b063e2ef41a487850b6e06245a68a1f178106264a18bbd055a22b410d4163974a17b405892a1240224040c0890b177902c629c818d16ee0f740b18ae1163601844db8189177e39e444e889f240221140be817b051a2cd40588bbd29c654e41e786fb0dfa2d34b298313176102c60c383dd1cf2227c422829b284a21844d6971701e202c4005428d963606245df828f174906260c68b77163601845d2828d166a250c0c4428d87ba0a34b6c92a0831b058c5708b1b00c21fa45de85e3284a1fa45de895d172e2e9475b925f1259058e5708b1b1786058c5bb85390b8a0f74b928bbf077a01840b28b3512862ef41a892d082cb0a34460416395c22c6c5e185c50a72058c5a681652d2a2efa0b2cbc315c2058c5a68061174a063459a8943177a05942e282bd920217fa0c6c7c907ce4a84428920105aa5a020b2cba524024a840c6416395c201840b18165177e23ec4b6881d057a2ef496686db174a259c06884f317620b3e2bc8b86857b23ec4b688e50b8a10045d2416595c201845d28165031b2cd44a1818482cb0f0c3e483bd049a0f9c10392a101be03a4428902d1106102c15c8e9a82c70184144818d240222b496b8b6280c32f140308b3501222e92084c1870782171480b8165271e03c401a935c81e70f0c15f8e9b071101865e280f300c254240844061978a03cc5e180611636058c0848383169a06045de85b70771086eb978b6282c704240b18bbf05362ddc15e841082c7086c1c1406197862f1407981090512058c5a683bb00c22efc167893516ed0b3e10683ef0f02258c9c7861f172d01865e18bc501e6058c5a683bb02120a241678b7700c208341f583f30f022bfc44e835d07f50b3e18a841082c704240ad82890bde26845bb8bc1059e058c5b142cf876a52bc425965082c702d413c406180c22d8a084c10916ee058c1a88b1a82c70b3c5e18413169a04245bb8ae1051259f45cb85c302c62ec42e894f882c70454b29816310860d241a5847a88270b3c5e18ae102122ddc14483cf08262c6c2bd92c3172d15ee1f58eb31d6e02cc4c18349108611ee1308b6288270b3c5e183cf02122ddc57083eb15fe0a745df94f714422ef40558bc10b7215ea167cae102122ddc1d982890bde0fac2098b1b041a0b3c5a6897d0fe61b6c23d924310820e3c3088781113911ee1f58851113e359c1fd80d506960a0c1f98b62882704241c1cb7706a30a5c57f42cf876617bc1f583cb24862bfc4ba8851113e1fc4b1483fb0f0a04b41a4835122122d8a084cae102122f0c7728184823f3ef45de41098212047c5a6418d8b8a210c4b189ed195504261f782890786264c20640f3978a03cc08482cf11d626dc1268b4d16ee06345de85ef07d60ebc1fe889d12e21fcc36d92011ace227c905838307a211ec5cb938f177e0aacb32873487072d345bb83af1636541c5cb8ba50d4613645df850d15fe0da41bd9196831b061c2f783eb075e0ff444e89710fe61fc433692011ace1ebc4cc877313121d643b1818c859f04240798bc508261f3c1e38b4d07062c6c35b8aff2d12068420582ce8d6f1f3c1c18b1b078e2d3457f968911d90e0e1f783c702b608341549593142e0a9c1c14413821210440798bc308262f1230fc20d05524f1a209c5b7169a0ee65e088a92416104a1c1cb63028e58da18ac2ad0b6e0fbc2f7820d13ba1e045cb8901125a2e92084c0f3169a2f142f783eb136e2b841dc8fbd177a0c545bb83fd113a227c9008971108a58a46b387f10fe6594c02f866d176204245e183830e862efa1c1c5ef07d625c43f986db29ee2c6cb528b9725861fec2868733071e0e4c189867f2cd904260c383b907fa227c42285c52bbe1e2c72990170d6e025c084861e862b3ef45de8ae101e62d3408f8ee51785047e4098bc081e72f142f783eb01e6056c1e68315177a173408f8bc30f9e2f0451f8b6307e60afc13c9305163606045bb8e6906da0ec444e965d2b0220944b880d50db604b43f88785247a0734263411f8bde0fac0c08b772bca0ed4030889d113e2d8c900897124160fcc15f96290fe21fcca46812d0f0a1b6c1a483471782072c9148bb10a4e046c2aa8b972a0e4e3c58d8bbf041a0aac08f809c862b03cc5e285f9031626845e0898d147e0e0c5b185b3057e58345d842bd93422c6c0708963241648041c4958d16c5063626c891081e72f14570818d16360ef40798bc3057a2efc18a8b770e8747ec5d2431597821f9c5d88a3f21922d8c4228388857b03cc5e183cf031a2c6c1f5821b258622fa079c18d16360b344db80f316ee086c5df88fb12c625c4a7a8ba484370f0c4c9959a81e7061c2e283bd0bde0fac3e595fb0f16577c44e86d30d92086c9008971112658a43f887f301e60c543a1866d05790e0e1f595510462396c1c18b62931b0dc44c64937926e3aea45fcb972d4a2dda0c6c24d0bde0fac4db83cb15fe26845bb83b307fa227444f920112e22114b148d670fe626ac0c68bbd132a2efc45f8ba4932b53dc1559243178506360c3899523f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be458485b513a128d65d492a1167128ce5818aef1612278497a8418881f1b7c2074a31ae5e2db2515cb6717a655445e74a19824e268450c4a1f96522cec51f8b3e843b03ac4cc821c94331dfc4b6930720ed28162fc8582843b0a342da8b9b165e08745c9428d9412281420c8ba9051a2e6a508cbd12a4e2f62504cb3916623afc59f4a0597a62ebc1658ba094034a6412146718cea19c24f5c20103ce44fa460c42f1bfe23024ebc3ef055208344f5837713d250ba4e9c20103e6442a44bd3bd0309090610695cf041a275c12040138de2004a427c71b23bd0f863cf83e101c51d2e42790a88047225c011443582662d9a176c435094906c64e99164835b1f3c1e2823305da54b43f283ad036206b43a542ed8f9e08cc176926c93fb13947d644518cee1142176c2ed0fc927de05a83c5141114661e280eb0fa20fc420689f906ee0844a17401387e2004a27bc5f90a3213dc4fb49f981d6369414249f78d66279a4fac0e3268a0082491c1cb1246106c1d649eb85520f142fe9237039627aa318c2a90bfa072c31849ab855208341e289aa89c71f4427149f1aa9e1ab22c9c59326cd27be2fa957493db07fc1018f6c932b0d6c1b38c0690cb265438147a98bea1ea42b8810510c927ae0c289df834a05a409fc13f145526ae30a89ab0485091eb31824693132624b7081fd13bd253e88f916b03c6438a06dd10501b63df40f0912281b707dcb9b40218042036c0f681f921a91e7e4a7879f1f0e07bc89649e7a20a279c0fc81df226d279e8c681e322450bb617683ac87c31efc11983e081b7036c8854241907209024f2d15f13c6475438a91dc93c71c4438d91d690c7057443149df83ca3d724ebd5cf25f9274e89d81e71f45274627d8418939717d4a6745958b2a4eb24e4c291167d270e33d966a937f2e842768bae8cb710e432d934e937b0f641ed8c8e9373175426349b78eba577a4d9c4f516a126b63d483429357012c98e492da60e24b45db49a395b22e14b298b4482a7465c83781531f450d061a080bf005126866eb8adf02162d2a4ccc99909ea13b45cd4999975213ec5c949958422091a4c9c7d1041a27224c6c3dd2ce126267be912303ce452247bc07f11ee0754310844092db2f545db88ed16a5259e1b696aa90d725b4435896719b9260e6d2880092db21ac4b6497d828204fc014496d86da0d7c663496786ce33024a9c36b05220ffa49acb3d01222eb2496cbd50eca2d4a48bcbad169223b45d140d397762d5c0888bd91776034c5ab486b86b621aa488c2bf068d0d061a08028921f024c03f490b8b6e16cc5dc479f8f3e253a47cc497093a132a47bc07f294a129229dc75d0a7500ee075803b23c50f8600183e091eb46cc1d58953235921962ca852910c923b608880d286830d0405448eba4fa51e492440438086094a0d2c0bb0349230610682ab048122fea709533084d17ee2db85df0dc217eca1c9230895312a486a486180320034094484f829a419a425c42f0e7121060e689a2903b1d843e24817839648f229ec35f022214f2407c2c526e1069606080288347068c0d287f090131b8442f480581964c6a3f8c6a30e491f6e42291fc8f5f1a541b287c48f3f080cb0f478b846608e41d642c78fa60b1a3b9c18302b60f4406394c9075a520412447438f3e23e435b4187830e2012005c18700151c960c388f68d6f061c47a46a3830e203a308c187101117469ff81448af70ab41e2820d0e721cf412186f70cb21ac229cc71b1e0111ee2f68412882f0abc804441387c604cc208c10d2e550ee615589dc8707031c122435da4ba180a1a8c4310b010d2e1b38a1e865b520c2a4431586a65192079c37101e50b562f68d3285a716dc48b8924859f587401442cb8bda1b8406f92a1250a217a146c5e109da129c95080df0dd6531a10dd58f25ad06361e2887106e211740d7954482ef0dec1a1411f902e22a206ed4bd24ba153a058c4f52eb101860309509016201841e994e3023d018629c8bc3016201840bb8bbd01ba105c0c08b7681bb02c4570818d16ee0f7410d8bbf051a2cd416580dd17490b2e1e0885124022114905889d202e394c48783fd07f60b6c055828921b22d3206ec0b107ba08644db817d02f6036406e8109113e166457f428d852a23020c6cae101620f140c68b350552490c42892d717822d8c40987551699063657083c1049a0634428884521922ec42bc8aff174a03a45c3809301be021c797421b95c20f040308943166a0f9c1468b770596480444e821b07f90b2e0308943031a2cd2146c06112862cd42e283c101620f141f892cd0ede0abc37a840d174a03a495080df10a22114b4e90c9253a2ec45a68579035e2bfc196816b0126391a0bbc177178506369508ba482132114905810882ef16dc05880611f7a0f440c68b35041a2e940bb8b7707ba0ed40c48bbf09ea5da49698b9705124f1a0c4c20d07ee1be41558dff144105de03083f701620f440ad87d1041a0eb415c8ba50b6e0aa450b834903122efc2008901120605dc9058b6304f22d344548bc083130fdc3e883ad063e1da40c4874f26560b2a0c6c5b70319086e1488afe831b0f9c5d2816581be319a0b1c3e709ea037c42740b18162058c5e183d5031a538c5de41638f922c6c0b18b7707620f740588061031a2ef40b28bbf053639e43669725113e) (ReplayFast.packedGroup 6 0x1facacd8753137e0d2415683ef120a20644808971240224ac3c082770e761a3c3e28baa91ef059415683ef1206482c48089712402008c4ca892b0f0209dc39c4783839a072c3c148dda7665892242cfbd120248042f192d7011e059415683ef0bc6240c905890112e248040118999132a09846b3892b2a4a1e041b881cd03961b6c1098783140a25b43bf930723ca12148e884df12951e0e1e385230ba6107c09f81730052013446e857526a24b0216fc6f711ed094e16f82528a33000c28c424f849e0d8c3c149f99202480496b8b6693eb178c2da85fe93cf0ae4925422f9d6e02cc11745b182662daa23ec3570a6d059623e8b2f288a16c40b249e3881640ea2d8c5b12a5a5afa2a8c3bf0bc22e7406e85ff090e2e54481920b0aa254c43a98b4702421b5a4c5c6df01622e6a2fdc3bf01b9059623e83e7131605942fd498b81222e4a2fdcd212e5e17ea23ec9e31316243423e84ed175a2ebca83896325b648044998b5e88fb278c10c898b09da24345d6824108f9278e4c584ed00462c5a4ebcbd12a0e2c7a4c5c023121a262c2efcb3d161623fc2ef8b3093a32c3c47f8b6a9333074ca838b0e932b2f64a838b249317243401186031202480495085e312972c5c47f8bac917f22fc25749238816038a47bc6a70e75230636e8b38917f1b041d648bdaa5a17647de45918f921642012c0251c85225e38e89e2904b0dbc4ca40b18bbe02c2332c6770cc914fe1d0898a86670fb429f40fd866603f23edc02300c1120e241907a8f530aa4b03476b87ba2092377c0b5285d184e1e586128dbf008c58a4429879e10a43f246d9853a4d6a2fdd2db19cd002e078800a8b07083c10884ae8a430f2c3ed451585224d6a212c5210e49103e1e787750fc90c8e2f08424854f2ea459886df175d09065c986d5162d06ee0dd804f0096094a021c0410085008e2fc94450046090414fc2a9078a083444b4241a88a008c2fc86b905520f141f7840d041a09044e5829f0eaa590420789d6853f008c12094450bf21ae415483c507de1034106829f26820bc4a4188c0853f008c2c194448483511401185f90d720aa41e283ef081a083412683f9043217ec120851513323bd48b283ad054e4cac191913b0362479c85b829f00c917eea2280230bf21ae415483ef041a27dc2c1c2a9078a0fbc1bb840c8a33083449144198f222b52207c3ef05520914ac981cb26361852201cd8f2c21034e568809115b9008ea22802301a61dac15785f908061d5420c85230fa217d4964818502e2149a201d4450046034c3b58519048a100c2f1840e8a330abc1e2900925b60dda27bcb3f01be2eba24ecb3b0f222ca2243d6df1739106650f81d30b6e28c4b97809116bd103e2ff890112064804905828d035602445d695311691100e2db8934851b2cec59e9531164d09165eb8bd905a62d5a0e9cbd916d628fc5ea40d383a6511401182af0bf2034c3aa8185011e0a32069c1d3288a008c15785f9030a023c3bf890b0bc6034c122896d0bfe4c1c48088bd22e90f8651b8b3e851b242c2f185ff120225c450f8a3129860956b978b5e848b2cf459988ed164d087659d80df1755074e01194450bea4b2400983f10ffe4b6c15783c520121f442fc8377035e09140c2856302e106ae59d92a1175500ee0488b088047511401d876b007659f44cc85f90a2a008cb7181ab25b60a320d5cc7f2a5651640e98583001a01e447b403b804606ac10e8c7f25b615d42fc86b3012600ea10ed44518fe17e4a2c88bf03aa15d433f803b89fa145c01d91c71f4611c48ed41aba88a0f144858a3d03564b6c1f6821d081a0a242f18a090bfe24049008971146a121c5088baf17ae13d42fd421d81d6242c20583710efe25b4983917523ea03a45048255209906aea22890b004654cc45f81d514565ac433f821d03562cec5eb8bab09ea106210ec023288a22fca9585f908160ddc0c29423043901160fd90e2804717e435c9445078a0114011967d0a2a266420189d107c21f9c10e93ed2bee49b401e440387e2103a1f0c9d1140a26642fc8515147644ec8b284a303d2476a011c045288a0f141f0840d07e20fb407580e90046287a1f0c3e1008a17e435c94450806103c4e885751471103e2fa92db0a3220021f0c045288a0f1448583e1081a0fc407580e9004628221f0c90b008a17e435c9445081e4fb424e87550a3254840118b2907c22cea24ec40f27da28641bb968725b6532410e440f8bf21ae40229445147a28e44858a3b09ee12740d886d90eaa1464a908a2b09ea2cc42078bae8db31dfc4b68a19260e53243df86ee89ef011451e8a3b0bf256dc27b9423030913de3bf896d260e45d410091ec87c3554459f41adae5e2d9a022c5f90d725114202840b008a59f40d6851513320f8427b89e70946036a1f0cb0513a24b6c8cb835b15e50116a22840b080a0a242fc86b9008a0f842ba86b301261e7a1f0cb0315de2bec5198b0725ea1b843e885f51002281c4fc86cb0d7a252a022d445081610142fc86b9078a28f42c189f504760f849f68fd30932123441c8045099601b44cc8185043a477cab887a90db22d721f0c23b0f3e0f8424b849d099626640a94a3d96062bbc57d8163160d28ee2fc8515133206c251cc5f9012613f428b81b093a328ccb3e89d0946f4a845d7494b92962be24e8cb0315de)) (q (ReplayFast.packedGroup 6 0x1ff433d87328a671d14941444987221b0a117c3bd045d0fa6aa7838f29de132c29987fe8173042c0aa80b90891097e1f4825e8bb307bc3e145d586e20afcb6e86ad25e219ec28840b9817220ea08ac761022a594c92a951e8ab30dfc410440f82660d6cbae438180320034b6642d58baa58cc9db89b90eea1bf432e428d90ee4cd2105c17b2402227473c41c38bd20b520e0c36d0f8d06ee1ea85d92a1a06ea0bfc597051a103c99e40f585261b8427784a70d9617043e485ed07ce217ca5188cd11a20e04104820b118a482c442885910f21e4ca7495ed02fe097401c864f0e8203d40e081c30fe114de3ca8359027a156444885369013553c955419581be20220c9c193032a224a4a5c6dd0a2514ee28d853a8c1b0f7c30694d292771794a9e456390021ffca3986811b4a1ecc2b1955a91cb0abc201820d078a48dc40289e913fd164642c8590914b1174745488b8b861b3c0598eb7293e1e4a418c2bf060d0f4e1e986550fd51f7e1bd88f706f11d16341927d050118ee1a4899e8c63056c1e889928b6b04d4224c83125391006445929c8173161c90840af815e10040b285f9129502be0b28061015e02e45ae81352e5e161c2db89991a5910062009509089110060b28061015e02e42008995069e5cbc2db8d2c8aa326642c3972e889302bc0b280b9089217742a885b52eaa3abc5f34551998615445f245b582162f9c1a78bea88932fa466885e31d5d100666188b119a90a362cb84c70c421122057d445015e0dc47de815b09da0f3443881650bf214fc2be40afa88a22f47de84ed0172059414680af08021d140b280b909da3ef41468401015e5764480920101725c245b84401815e349c67c8cd11a4a16dc1ee862f114a239420040af80c25afcaec89032416240490087d112921804963837d01aa16d45cf87df11de02bc3188c8c8b6b34b46948caf01c218c4642428d8172059414685b50c761d162db96b30c72335231dd5d9120248044fa89d711de5c2466445b59a4e33e466885b7076a0f742f1835f12750a3627687452d7e5764481920b1202480496380d50b6a0a32207c40f08b9112637a863a888f111c22487f093eb5c2467e49d7ae1233ea2dac2ad0df216d2200c4011a3527461f3968a937f1b745c9499987c61e5473244ed921a5afc27680b91741265667488ef19d5261e4c3884293170ab43aa488b82160d9c445498791d248824b9c21d258d244e429888f0a6d20c6085888a8ed30f0436a8207045d105e1e284168bbf12840b945b58ed225cc48944fb867e0b140a24393872610321c5c7652d050a5614a8bd08173251405c42539b4a1c0c3428510823b0dc487f40b9823a3ef4a2283c70716059403095090b6a17742ff8903241624049008601258e5cbc06a825313ae13ec42d85f90171094e2da85ff1206482c12989d10bbe0ab437c89732b351bbe89181ef231906b637787a8831b079c847411d823a16d40c6972f16b1063608e838b031a1d147de95090b6a06240d685dd0b6a2524b97837d2ed22daa0c4c3c50311063608e816500c216d42ee85ff1202480430096c0823b0e2c3e885f9130e04744738830823b16d40b2898b130e0f2c1c583710e8a105c7de9509132900561fa87d107960afc0ad83ad041e55dc1b8811d031a00540828079254926562ee85b5129218041be8b3d2ed22ce24c3c38b0b6a05944c38fbd288a1f44318806101aa1774af785fe930f05947de80610b6a261a4c5c0610c022caa4c3c5dd0bfe240c9059509051b1804146480d842623da35bc80d0d6d1d160b28060884b1d14212492ba6464864094478390c604a21c5d44507161e0c0b28fbd125601842ee85b50bf217fc481920b132a252e3f3857c92572f5c5ab816500c223bc0478bd88f0716d40b28fbd00c22f5c518878317b21f3c49547838b6a1e0a495c5dd0bfe24049008601258e2cfc06a86308fe7040cb37478391de2d5c518860111ce2cfa276c1650dbe01821c5c16500c216d436f425389da261ca838b16845b541c574422b876e0a641b181a1045a08ac055838b04a508b614c822c8e571e5486346df87d62522300c3e7129116e636e9342862b0f7418a41658bf205940c545518b725cba243c3b10e5512168648b9482cb12140b28fbd1726262c0478b9e8647249492e80e082cb121c1918165139626fa243c7831f7a0f1c0b284850aa2566c30096e3090d15467de84850dbe5afc2a847839f7a5424b5f8165090a0ab401187830aa23ef23c1cc8712962492191c165139612141918ba08c031f9c1bb43239f7a059424283232a1216dc2f082ad07de180c6918d2d12020fac3c08a3f240225c43f9821319d624ac36d8782864724342f086011f7a008c24289990aa20c8a4ccc02302ca0ab4242855112950c8e642832318ed15462a88b9e9297240c9058901190e3214a98826106e231c247fc6cf053623fa49bc1110ec2547a47fc3b12d4a0e1c1174485890a059447f84fb0bc617d42da94cf129617fa47fc4850bf2062c2f185b50c02240490092d70bea0594a67894b133224dc47f89f5011e4b6c56a49f5a5b62daa4ccc02325b62c3a4a5d2db13f112164fa84851f7a54242f18903241624044b88023132a275ca7a84fb129525b6b828b7c890b27d42fc8485031523de1f9930e890b3ef40b283c7090a13a427688f70bb2) (q (ReplayFast.packedGroup 6 0x1194481920b0b121d2c0b489eb06de0d5c63c8cf301c233d224fc07901fa49fcb0541cf84c6552c0ad83ef07861f3c0e784b884f7028c2058a0508ca3ef4aa582cd04aa0f0c12686652b22022c03892c304f6284c21a8891215240148588547211d09eeac88a050c06241441f85890102127c081827a893f127c503418da402178c0c646658146102c7de954b13ae178c50986030ac72404900818c839f09b40e787fa8a8f13641ab866484f705641b7835716d1063696b8af2814717e4166825507de0614aa587550a8e24e42b189190bae28140c680a304f601d46ff80a52a1506362c4899521024fec0c695ca8ac70f0c96141b18ac656c40c6c1b1086a06347a147fb8ff626e221ad3a109ea10d232fc8f90d65158e2f18a130c06240490092d71ace306a2a3c2cd04aa0fbc1e1840d0eaa151ca5b8281074217e40c2954b27f24b0c502954b129e16242b192f12102195c183816927f6132a2b1d3b5008a0bd40db865f0c42129495784e92b62180c480920112e2158c2f092d72a4a2d9c38a871123d516262f1858913c2153c48089712e5e2d9c60d94f51829253e3a996b105ee5c7cacb80450bc616242a789051032287a2a3c3c3059a09541f7840d0bf21ae496187550a8e09dcacc82f101de01142f185890a9e24043c08c5d18c60c8c5fe4547859a09541f7827d042a0e841e1840d0bf20614961961d2a960d244a780ef248e1bfc0db86830a8e0c1c32481030bc616242a78905107e05640aa8081025a01fa4a7c3ef04fa0854b5886fe8c93253c4d88648912328cc9a1889094674d0c5e94a2ba96e0a040e783a8943f2c1458487c115e512fe25f87328f271b2c3c949b19362253a50cceed0a8a0c1217ec5cf05ea3bb417e854a80a3518c02849eba076462c50c8fe493a7274c1008fb91f36154c7a149d3a3de47342a990ba808b01144e995b8808b45ac0228f76932b56dc4f5968f22d51d2e3a58994943303b48d345898b12310a0a9c0930a2e13f40a94a13a5ea2c0a028c051060d28268b296172059212e28587e31095281e85b9659232d275e3cf908101c51b163018bb509ea2e8a261c4c313f516c63c2951282cb05945d645919ca65c5c591458998a231340588bf48ac72f4c14c8b248aa3164443c44f184760c12147cef900fd09560139445002a0f0c2a683e7026a18042c38e650f0a0a3c1f682bf06e209540828511029201e40a2815d0eaa0bfc001878b2c150a3e30085b7051e1f9c5b5855117a90a3e2a6905284ab040c1f385dd0a9a180409a85870e0239941a48785280e5c1c9524027804e0182116ceb70459094e9508163a70e3a5a013d445002a009c0b1416589e22e3a013c01504a605944ae8a070b6e009a069c0d315d5009e1f385e318ce17fc12a802709ed09561f38c6701be0952129c16512ba008c1f385e30bf24b6c2fa92c9002628244858a110b62319c1df80df043a03745d141638ac6094c07580e9004617e40b1857509fa145c82191e301be0a9a0b1c163051d158e3f382530bc6158c2c485b313ae2e8c37084f50dc9158e1f38c6701be13dc15386c484a705942fc818504a6175c35c85f507e2158a508d72f161d058e2db83e702c627a4633416382c60c8c58b45b187ce16c4118428f87ce178c4fc817d240224042a78d391a620a3c6454a098b9e1de421b926f02420612503cbad01222f624fcc0df175927d60488d0293df037c5b949e981be2ea24ebcd2f012234ea4b9c1030e0103d606f80f4802b005459349258b6e1b7c59f4015802a5112013c0271201005605785f9030a00544ae83c3124a32f42db897318d60abc3ed942320121b7c65f497392ba32f42db85e31162325c15f837112e624044b1854f2e36552465b497387da4804a468cbf25b625cc03049258786275c4928901240227a415787db28464024af484f7258d27a60ad89d7124a240c90589010bc60f0c4f483ed057e0dc4a4689ef10e22c2c29f83bf01ba2cca4f7c5b718da0efcb8d80dd0ea64c8465d49e993ae16dcb978b2893af257459e4015815e3ef44ae8b3b13ae1f6c9cd94c90bba27a408185ff1202240c482920112e223a4470920b107e4ec4b9189ef13d204d44a4966f06fa27d43a987bb002a38ec65d49f5a4461f7465c49ef993214ec64849d793de2cfc51f89d707da0afc1b8948d1202249459e49ef93de04844fa80610aa2275c36b875313f216dc59e49f98bc617fc4a4890306fa482c3ee8b3c8aa304d42a849f593de094c2ba89d709fa553449949ef8bc627a4b9785ff13ae2404900825300c239841be8b3d01ba32d42f1832301ba31a2129c15b0fa2094c4f749e98b6e16cc65c49d7993231941918c94879f0f3c96147f7846e132a3a5c7f70e95266684b915b0aa645da4cacf431f0e053c799498781c6522c3cf43518b4a0d42468c98721910d661ac94e686a3173c1a8854a8fc7142c3f1425384a61afc19948cd8f2a2db23e0c35b0f81083e3c7879d16d102a610780a891931f6c58648c589ea2eb2448c4f5175d221608194c890f30f9ca68473594261cd242fd48b0e6920860f790068ffb0f743f8c5c52e491dd606c805f02111d1626592a7086e23223a0c391284107b63a0874503da080c7b04745a27a07ac7d24741a3323e040f791268d8701ec0a2465d87d61e3c35a464f8b2e4b0c189838f0dea) (ReplayFast.packedGroup 6 0xfcc163842f055608341f985d50a32090a08fcebf1691009e2db85e1023d0056486818d004e0a7c00a852f0bc6008c59e8b3f13222c2c12a87c90b6e0eec1f58b31038a319c1188e5b29ba1b24369812f0cda1374212929e853f243401387db04ab008c4928b3c804f243412a8027048a02445d58bad05a62d22122c02304890956051890d00460d2c2858bd9045357a45ea418d921a063412a8229002a2ccc3c48b3c8453024448b418d80462eec5ec825511da2d5a057c94716a9008ea228023031a3ef404780af0706028c1a88b51161a178cbac8b54815f22f405780230bf20a7c191822909ea23141698baa84530c8c11480610bea178c19583f117aa2c8c3018907120a250440c8b070d2a0d92114c323015e3ef42eb83c70bba180c09a890112062414900886f107e39841c3837d04520cae1ae9759164108a65ea8b23160e0d9c14c81a102aa585411443238706127c5e84023815e257401142d181be2b72011c023002a09541c18b5516a20d2c19188c8804702bc168802300c216042db80af06561804aec8ad115de2414a648363107e1fca2c0c02300c20cac2ee8b3d15d22c1c09a83e729920d8c4b9450b8b6e18044778b3a893f0b4c5e7435d86ba54c220bcae510262f3a1c1c8bd093e3ef40118417055e17e405794c9070650dc39e850b0b01127e0518fbd093e0f1cacd8377093e272c05782ad063e17e43d1884b0b01127e05182d1002a127c96d8b5511622d0224fc0610697127c5aa42d181460fc416892db0bea1ffc3c285e30b160d2c10d8b688b17086c5b542d185a2018224fc5b70c010b4607482d1167623bc59e42d1815e18041f3858b0b6e242c7308bd5164627e442883672d365a0481d82d1093e404a35bcadd01be2b42332c1a115f5192699d948f02e518f64668bd68c6f27e459e45fb80da05122f3d04103f240ca2eac2ab2491173e4f78b2a8b3f0edc0d0836305c905d61e087c9026a146c08690c92e56210c90088e9127605d4963439187225c4a281c4a70a0513862c784e08b3b27d467f45898bca52d22bec3671039158e1f993e48a8f0f0c2ea453b8b7a14ea292c5ed0dc914462df95c689cb179ca9d44e380061e2a1c5c5bd071513061e4959a8387178c0e14255859a0952013c2cd004d02a605f80a8897316f44db449f9d9a440499d889888632c942188b1e886b11dc0fd945488633afc58b4427adaa24fa1b2c29906ca1c9cac187c287430a9c37588c086a326cc5a4432d92b25c6a17ece93161d0bee2aa817285e33afc5d5417582ea136c2ab42d585aa27f47c342d585aa593487842d583ee139488542cfa4d6547214dd1830aa64652140d6dd0d6109ee0af880c84c3150c50c424b8b3e084c19641d385f6092a0e7c9ed22ba07f47ce41b185360a6457a40a38bf2062c05182cd04aa063605785f9053d028e05180ae82a70fcc0e58910815b073448840a3a88a028c16682551316054c2db85e30bfe240c9058fbd01460b3412a85f9015a063409081b100c225241be87dd0ea60d443de85808363272c518418d8b6e5cbc2f185f90362063467b41b1939615f20c6ccef0bf631ea056c5b72e5e0ab41f78b0f16d216dc2f185ff120225c474f87871206482cb9787c9077e5c6c0e2875b0d9225c490083eb0f0258a4a928e9f040a04bc33680ad0d6e224a0a9c0a31f7a054c1b882bf2c1a028c7de81530bc625741668255031a153c5dc418d86e20ab4456895d120209845ec41538bae0b3412a82ad0bf2054ca6789cb0b3a16042be843110960484af9415392ba074a051c0a3015d046e1de975c8163181437f40a381460b3412a85f90316061435c83c307de149c090954b0fce046c20595f50a7e0e9415f82c302a602c4030818d039e275c049891908620a1c7e986fd065a06c20c6c26d13e5054e2fc81850146149caa5812103160f0c16682550236102cafa82bf0a7e1f9c0a981470bf201840c5840b07de073c3a593f912320a1c92380ef1f9200820a9c5f90aea054a08dc5f9030a552c0518527017a062c3aa82cd04aa1ae4090818d0fa202c40a3811b005201843f381cf07de0f0c20687550d721604218827b05024fe47e986492a6a0bf2140c3ef078610343aa8995008a0bc40db82e704ee51f4140427b8c7a4fec0d8c5930ffd06362fc818b0eaa028c0c28527017a552c0c680610f62051c08d8029059a09541f787550fce048429381cf04f637fc1d081b1050314943aa83c3276a01d49fc899914561de4183865913a506c613d82cd04aa0a0406a8919132a4fec0d8427b81de491c0db864927f201120c6c5f90aea145c27e80930d66459430191db1f462404100818c8163173c29185f509c6130425587790ee218dc2498426814717e42be82cd04aa028c96d82d512162844b978b6716d602c45af41cf8bba27842b185fe82f3451c7b5820322b1028e2fc818b0146414a08bc13500c103b63c78c1a81470b3412a80a307de0f0c2fc80ed057e0dc40c289fb0bae552c0b9811702f20cf42b5851082f309ac0e582ce81db3ef4aa5815b059a095405183ef01da03541358265123205e44eb82f1124505e62f18a130c062404900966d02f204cc60d40ed9f7a0b3412a961d140a1194aa580a307860934205827b04da4fe49da81cf093e12e4301843511221d2c80290b102d203b47e344b9940a)))) (q (q (ReplayFast.packedGroup 6 0x574b244073881601cc75180e302fa0a7c205815d07860bfc15c90ff06ba0fbc15e82bb07c604cc2f692d710a6223c4ad8285063505f60ae840b060a0f0c87f82e1055a0d343f682bb083e1a548d589c3233d038e15d810300e60aa417d82e1055a0d340718027077e5264191812102f9038e20583ef078601cc785815d0fce1f940e982632a120b84ae080e280e70aa417d82ad069a01cc366895d004d057620582a902ba526c15681e905f60d3403986cd004e0f2451641e982ba0c64154949b291e468c83a82db23e1057615682a902ba0d3417082fb004e1b348d1819f86de0aea0aec289033e0f0c156834d05520bec96195090696212417840e5819e02cc7f6409da16646340a7906c80eb0c641b182e080e7216c772834b05f61b3c1a6406b87020e541f7840d07023c2c1d3815d072a0fbc12683f900d60864201961104860314b04963f08360274039807500ee03940d782f503d237bc6f98dfb1a9a079c909886910fe0a84385871b12ca38020f4cd7f029a38b20e3cf0b132a2c0c091c5391cfe1c6474140e5ac2203141d38395048605740ad85a9049a599482b81b9024607a445d863f038e3c2c6f78df31c02353438d851d0dd901ae1c0815d02b60394928800d00ea01acb8181b30246370c5668aed15e2042c6c9840681cb057c1b880e507020e9c0ad85a307de003403a806b2e0609fc6bf86b91dca0e8ca6785011a92370a280caf317c22c121d1cf0b0b5a166c42d8d75099e28945f18b0315da1b34583438185520ab49e0925104d60aa4156850507de09cc1c08507074601cc41182e1259a1ec21d1c39507461404006963111ba504c6de45078a1616b41ca85a30b360e8c95288030a0e3c2c280800d11ba354c77696a1099e216a280c9190a01141e0ae95e30a0d142e1ca815b07464cc2283cb0915e6322403043818a0a0aa41ca815b074649441c085730d71141615682a904d60e8c0af83ef0a0a4f04916833c8a0b0ab415493c102ba056c92895ad127201ac091874a83d3370c0f4800d0835001e003841b074e0e546bc41e99b86597c5f18d6f1aae07a46ad45019aa642046de44ff874a000c17f404380864fe21a7c31906ba13fc1f882bd0bda0d3a27fc35d06320a7c2f7841f043513f62c294d4869f0aec10d834f050b1e14142806089eb17b4b5744ed878a0abc12144dd89ae0d42186c6570e7905f6013830d05e100d6365830c80170f04461830d2af2258c01a9201032605ec005817c898f225c4f287170e3e47a224fd0cf03ce3d32218c5ed02f50ede23a83b6884b0afc1f99305098e02b61f987ab015910462f481350821005600a861c883f005442e42d9802a0b621dbc0151a890e1e00a8cf0870700545fb4365802a26ea1aec01516c90d6600a8b3686a30054280434d802a2f1a1a5c01517310cb600a8506865700542824323802a2eca18cc015169d0bee00a8b1c85e3005457142e1802a2c02169c01509fd0af600a8ba6857700545e4429f802a2f3214ac01517110a0e1ee86ba84ab0f041dd8ad280db01ec03684a4846315e4a31422b86de201a114d635264d083e21783a90505082635a86af0f765a6a0e2c795244223c41ac41bb8fa61f5416e41a3a2323dc40f5914c82cb0a4c1488b78825f0fdca3d411f8cb21ab2070c289123a088c1128fca81bb1dd40bd40d98b7a0cb206ac015110e21bc5a78b1d05c22c02057c0af18a21d7c60640af8eba1d8460840a3852a2cf204dc2090135017e3c783eb2a21009e00a8bca8047083c31e40159f7a017c2fc85e30316028c011802716ae0fac00a84ed07722c341f783c7117a0ab45aa80af0b6e0efc03080d916960af406a95bd1681036601380a3002a008c27683b9161a22f45aa83bf01ba2d4a02fc5f92b2a017c01380a3004613b400a8b4316ae0f1c5a995e9147e01845a080d506a220da02fc05f004e028c5a88b4b0b66047a02fc0270146008c5ab4027928a036402f8231004e16dcb978b6881b3511402f85b704621b7c030802711da0f1c2db85e1004613b400a8bb701aa0af202fd44500be22f400a802309da0ee459183b7055a0fbc11887cb07d603645b5834d057624cc099885110a64d0c441888f0db60814a53831881b308c4a2283c700be22f400a802309da0ee459180d90452018406a89010c0615d40b240d9917a17840518bb90222153c4818887160e2f54983859e81ab25c490085d71ace58a4a928e9f01aa04b436d87852c3a205c20f813f05f5017ea2282310bc2008c276801500be16dc01383bb0bfe0714481920b0c3e1f743b187590bc216dc2ff8903241624044b8829f01c21b244e08ba90dbe5cbca928e9f0dce1d0a02fc2550462028c01185f904560184169851709fa180c480920112e2359cb1495251d3e017c09793570cda1e1c17886dd01b21b8c4e08bd1163e068c0dd910485e32eb458b81bb0cca4412169c57505a508ae11882552bd2176c20e8135179e2f545908851268621bc443870f04562c1212ac25528890b4e11882d3179e2edc2d982f085a7511412a82310bc20b4c2a786c485a724044b882d30b662ed4a7a8ba285a70a7c48288191206221c1698ebf176a24dc58142d397462ea43b087af15f50a7e011843084ab008c276861f00290916af48b7a846308c43eb80a3048908c601184ed16fe25745ec418d841a) (ReplayFast.packedGroup 6 0x17565f682788b470c2c5898b450b462dba2dbcb8d052a16cc44e967316dd16ce4b885b2890f0a542438975171a16ceb918142890f0a544228eb715b206045c685b3240222742438b6e8b670a5420e81428b472d6c004827902b64f3c56c459f80c20fac730885712f61676a698b8c8a2f1f5c77285168b3749942e595c88b1f54240c1458baa121f5c30c851683d33fec84d909f0706427209dc0610b1604f45ad41098bd20f741da87c903d20ff444e889f2402064c422817b1ca604ec04b81088b1701841ee8009076a1c2cb84899d0c7248041a4889d07fa0a2490b924f0c262d122c3c71f23d510ee2b9843a8b03454c8cb871f233d15f631189648ab3024415e454f8bda0af208ec3c3023914e615c8525908a405c72981030156558426542f18b8a0bc228ec3171ff5029e05383ac8a2f57240134507a3e60a1614287110e1e458a057c0af0a0e317a28ac6250d41142e5078a0b03ce28321a6d1670e1e45a20cbc34d2b9607740cb45078fae02bc6278765181d03860708fd68a0b194c0d441d395d22bac56f8ad503a62b9a280c77f024e268427ec92d20ed13963bf8127134224b483244dda2f6460c2358f7c85ff259c17f8b7a89530f44b3f434d8952447a04cc0991955002e1e0834d0bde1f2c2e186cb0782252c00544b98b3a327225ad0bb1f5a0534839443586d20dbc6804425a64a10948d087192335109699284250e264662212c70f2649107e33780568837106c794901d03c2403a20dc41b1e46078c790441b83f6208220bc4172262078487e441783f607bc86644118d7a1332203cfa309ae3cba1f2c4332671015e02b84d720f20f221e9d1052df65a347ae43c988de13721d5c623283905de488817687470f2c4184395860e0afc1bc43638dde3df21afc379116e0dea1a9c4970d650b062e583d2812b0b0447a83ab01290d362f7969881db1e54076433ba2fe463c25a8fe0846308c494c42ff86d20d4c60c42f18d96205446142db93b612e2160c8f5058211d42338f9685833e3423791ae8523037ca63887884bb0d9cb4d422b8bd20c52108c5f307360834108898328f5067e22d94c50d06185a05cc19f29a5010e021822b00c202e431c8b78845708ac5bc80b9808602e45e8834d0302105a115c34d01722f4402188b905fd02e605c818307aa538c1a6413182221d841af83dd075e17bcb3989770e02227c450853d0f9a1e340988887103200cc172857d0ca610d20a1c57300c102e6021834d0fd22f4c2f7814300c204d45e783670f1e060405c8ae482870d3419d8bcf00860d3417f810b069a594c423883f0aee2c0c1158b8a8087010c5b3825d17a628fc5e7404380862de45a8825d17a60d347728bd101e60cea021c25d17a60fac5e7834d00862b94581836b02861e3c03085730d762ed2021cb5104ba2f4c2f78bcf069a056c2e683cd147e0db4af48b6700c20e545e8804305222c7c1d8842507425602148cb51072a2f443e78bcf04ba2f4c51f8b6702b609e41b14043869a17345a883cd05e2010c17c817304ba2f4c5e795e900c228fc5b3836d0bde04b40a0876b13be0ec458f404396a20e545e882f104ba2f4c5e795e900c228fc5b383eb0bde0b6c0968b030ea60d341b683f92a221e141a1910900862ce415a829105823da2178c34d16a20f342e683950fd62f42160c577010e2e2a12ec3a30ea62f3c5a8834d04ba2b940c083cd16f20db416082f124d22f42178c3b5133e1dac27e889e85830db41ee834d026a0184a71857317a248a45da425d84ba0b0409992db16cd0b061d1834d0be62f3c5a882c116ce0d6c9e78b790fd24b243b782f117a21d1c59c83c1092624243bc8bb484bb0e8c3a98bcf16a2018409a82c116ce051c1ad8795125e1db412e8bb50b0e2de43bb972717a10b065a882c106e24f3c5bc43a396a20e8c5bc825d025a0f240a3837105810f265a883a316f20d340c08ae507022f441e08bcf25b62d9c1ad890905fd0e8e1a68b5107022f441cac3dd179e0d341da836d2aba48a417f80608703172cb194363967202445d4433b83022b9216dcbcf05822f4cb149201113a17bc734836d05121dac4cf83b117a22c7c3e786131672145458142c1869a2f3c9348bd105822de41da836d05b61daa160c34d0be61f44964876f04ba1d5496d833b02920b0459c82671606151c90e831b9b7a0cca160c34d25b601842f4926917a2060457285c507821dbc3d187850be64b2434086db07ce25e4208972b1cca21445da81030b1e211490586d71ca61d4c05587e11752149427484b70e8a2e6a12ec34d0be64b2436d83f105822ce41f382f116ce4b6c15f83710eaa0cf40308289037a398442a887513d20972178c34d0ede1e1409982f110a6223c23e8b0285830d340c08ae50fd22f441f883c316062ea42f682c10eaa10345b3834902660bc42098853176a20fcb75857917150b061a68b030ede1e141f885f325920f0c3e8840b04da099c1608b6707c604cc17883571c2e214c4f383ac85ff15cc5da42f1a5ae0b6e2f68ba8854345bcb48916a850b45c438e91e082cf04340b34243a59a4ee43b741d386b6074a005c6cb001507a61ee920683a71e441f2875d0f8252842ac8956833f5274272417d8bde0faca60817a82bb0d7c08887c681c71dfca8b407386b20b840cf82e100e60c6415482fb0816)) (q (ReplayFast.packedGroup 6 0x1c648b641c7973a0db45b840bd823a093c1bd80930179070e1d082a70dc22cfa0cad19b231a1c5c8a5418baa9e4a0a0c4c1350b710616345867f00e905fe05e811c82e713e408e410f82e6043c8a441738e3e1c548c8416d9ee6078488d4111896e55ea087c713229d041e222811c80030b4c00a88d5000238c2082c30d0881039e011806081c70b7c93a40d596122bf45838af50c1a2c1205ec4dd2a8e3de42379178810f021c08e4095861a10fa047c07b287d023619d8fdb09663f7a03ac4a5012a0472039c4230239009e0c5818500ea023c1b883ed079a009c039840c804f009c030808d0ab20a7a046d2db011d009e0c28075011e0dc41e6815b057657a414f8871040a02f4013808d02fe0af414480732a06010a05ec2bb030a57a414f80bd06461f4403a808f06e20fb415f83cd02b61f5c06a88df12c614ec08194f12ace5ac4952810501c657ac17d40e384f255a206ac5bd0f92146c09a85e9240223a444a92c70aae136c15e40bd80ea023c0c2815b079a21c41b8853e813715742c6855a811f062c15d82e106ba04cc047809b0f0a02f4429854f25ad02f61ae835b2b92009c41f88192dd6533408e85750645026e047878506ba0f8c03083870bd20d6c170817b10a620fc447881902ae176418e408f811e0fc41ae87ff0bea01841c381470e55023e14f82bb147e0d7203ac18b00ea0a7c047855906b1023e1a78185011e010c15682bb07da0f1c18c80752b360a7caf480612b92009c3af80bd05f6026c2e9816d01c60c8a05ed2372b26546c4ef409b85760c64ae480270ebe06141a7808f008601d414f95e900c20f1c17082ad0432068432490e3221e1dfc88686d5044a0d2c7ea80bd018625844be905b0aea42240a680931ea901d61a78185078e023c021807505c20aec18c836525b6542403081c3004e0af409a83bb0ebe03540c4835907ce21e406f969b10a2215442981030222041c087920b103620fca64832302ae0d2c2e980830b82154425381730fc2147c05586d10d8e026c22386a309ce1ba439240d585760c640c2808f00860d3ca8480270ebe4b6c0308135078e0b841f682fb0342039c06a807306b2103437c833110be1cd484240d5811e010c1a7818505c24b6c030813505f6039c3c2831905765424013875f057a01d443c828b10a2214c06a88e12416496c055838b1fa21624191834b2ab20472073c2bd01ce0c7c36d835907ce21e406f828b0519023e0c2819506460aec18c808f004e0eec1b3949905c1017e2f4805e832b071c1a58185057a17b418c82bb06ce174c1e395c9004e0eec3af96750b82258c4b4896b1196222446381950f260d64055817302060b9430a82e103420bea0e3c2bd06320aec1b381c700e6093406f80e913c5071e15e81c706b203a406f82bd06b21b8438582bb05c20a4c34a902b0afa40a20e3c1850ba60f1c18c82e113ba0bec324969e827b0f342ef413b8eba568208ec13b023a0b8c09e83db134506f6af48142827b04f414a87e90b3e2e4209ec13d023a2d1209ec2e307b62b64b2a8b8e823b04747728294823b04741ed8ad905c62e3c74b8b84823b1f9c5c78295027a1d5415f83ed05c60f6c56c90171ca6040c05586d7023a1dc407981bd11fa4a642718f0b0c1e36645c041bd87b62b641718e5301560a545c8876f0f4e183c3a2413d87b62b64171813d0206405c3f38b8e827b2d6c1f1813d090e01849d8885712f616745c8413d96b60a542b98061276204f4429888f0ede1e142f987d10b8e0f0c9b5877105861d3418383030a965ae41a4840b25323bb4307831d11a6024c1fe81bd038e13121fec76f259a1a041f887d107861dc4161830706065ae420588d32c225d4a171c3fd168a0a5417187e9108625c44228b8d17223a7c1c4879116b50b8e5c785991706210c900806127622d6c17183fd109a25bc14a83db15b2168c4a18043168a23ec4738b128b47210c90092a11946288c9634599852a15cc2cc42e3972216645c683fd108648044228295083a15cc1718ccc8b332e141ed8ad9171e52ec5c644878ae60a521fec3db15b20ff4426896f24562e321fec58b171d0b8e51f82e287b704ec0c08294827704ec5b7431386de5262171c38916b503761ee87f1113a227c90080dc827704ecaca8b8d279a0b8ca84836d194e0ed41ee955d245201842b98ca085c72e341b68313076a0f6c6418b82857315cc386806082770c4caca82e312860ae41ee8043114e5c9409d85bd0ae62e12189d59507f22e3c4cb818285c7121c5c842b9890e2e44aca8313132e1f441ee8b13171e0ed415c937d0c5e0ff4ac38349168a0a243098b5a857318c415c9595132e2e3c4a18043113e221c90589b5170253240638b8d02060db472b8b850a4e2d143af82e286270fdcaca85f315b21664a7b926910021ffc63786810df6168c44f88452ca60c4c63e45a3931a2e322ccd5951286168c44f8b8f0b32010a2d1cad9171e56544a189a500862e0c06e9201113a16662cc8af681bb17b41ee80dd2795121e24385a31719121e5c795950b96499c4d48b8d07f216dc5a28b810262121c5c245b795ee0f7c5c68951113a25c4a6b8b828b470a541ef83b506da0fec44e92290b662e122cfc2950ae6167a243cb8d090e28fc5ad4487971a0a5424385b3113a2dbc4a98af6890f2cb424385b70b45) (q (ReplayFast.packedGroup 6 0x22741ff95fb06da0da45fc415786de021c0ab446388c649c419f447184da261a1f4c3cf0c9e4b0c493859707d111bea62940b291248f219dc33b06620d647c9433b9f360e048d840a7814e16ba088d54f26a1023619d8111011911ae06886b288470b8c3e1434d8b86525a189c423062501667d1834d238d011e2858059008d111638e8586886f08341f982790f0510b615483ef041a0f146ff92368247048c785441f871e4eaa202c4d509ae40da1f3c50f004d02d61e280b5142e08344d589fe861f1c7418742bd8cde135438b82bc877f0fcc10695ce87434d040c6438d818e060a1abc0cf041a20ca109c8a50de217da064c213041a0322195c74f0f5903b60768c190f3a3182168c04d00e90af615e83aa859f018c26b82ad07410af697d832a855f019418b8954855b4bec1a8424182d258d2117c00d087d085e2d9889c83c7145416741bf90a24804290889d0c7505ae917959882cf0c3492340e582ce2cf2068c027055e0ab406881bf02d603945778b3116162cfc966872f03c6090459741e3804e06fc156816b01ca2cfc966872f063a1dbc1f88aef01a20abc04984090816078a0b5c0d1004e0abc15682170fd24b343b78b07063a1cbc04980e90c6e3be40b54217837e081e0138ee517b103960df80d1004e0abc14480e5042e1cb49668b25040e2e8404980270e5a4b340df82ad09ee03a41578731085a2c2459287d701a206041f08aeb10a2171404388451e423cac1138590842f03940df80d1004e0abc1568289045e2c9458482071742143407484f7042e024c03a8eed0816402a10bc09318fe2c24013841b00065a8c23285ad042e3be4bba840b06660af45b6425f8302009a103c207004e0e1c253825f071905ae03a8eed201605ac20d4241870e1b541ab422f804e4b3436d80e5055e0a24117879b15d908be0688093055a03a4072808701be3cba0f1c6f10fa217246ba846b1df20eb403a8eed0fde0cd4a7040e5837e034401382af055a2bec5d78181259a1dbc18e86f117560c7c0f192db08ba039421b857e81cb2b7458b8b93048203920f1cafb01a20ab401381bf175e4b3418e8bab063e1b6c5af840b29f906fe01382af055a0a240df82d10fae078c58b8b31040e060411741e38bde06fc06882af0512078c06f86eb077e123c58a43bf8dd6037c1f58387119d078e16881bf055e0ab45978b0b0b821b541df81e30a250d5e04980871f3d078e06881bf055a2cbc1c382d1055e2c2c36a80e903c6137c82441e385a20ab41578b0b037e2cbc36a8aef01a20d5c39891cf18fe45048f581e303de44349028fb286af0b4415682af161606fc59786d523bd0b46156802705a23b9459e42d18bde0fac0df80d1055e0ab41448517175a2e7c59186370dd60e1c281425f8daa17042228873083d06fe0138289055a0abc4ae8181037e01842b982d104be0d5c0488b3b2b4a2b421abcbab2b4a2b7212fcb3d175a14c459141bf8a9a009c2868289055a0abc068895d2bd22c8459d809300c204d412f8afb175a021c1f3814716be0d5c0df95bb1e6e05ac79a43e7826a097c01383e7026a097c2e288b5083a2d2442883c306e20afc29243e783022b721c6c18115d5097e103887910ee097a068c58b01a1096e5908b190cba2c92068c2ad004e03a4205818101a215e415782890aee096a0b3cb3315a22cec5978167161508be56e8b93175a090411742d196322e8c2988b3284b70184168825b16322e5456f87691665096e12d817485a3033c5ea8b9f16462ba4583863701663eea12dc51b04b62b7456d81350621096e74b89d11085034601385790a1e0abc156828912ba15dc0c0840908161014030817512f22144422825b16462ee40688ae884b725e4429925b10ae214409a83e70bd21f24211838d15ce2b345678adf0a6e48841038ad50f0a0b4412d438d8f9221141f396551d2e2d2c58c82070a720e320bacb3315a22cc459e85bd0bd205d2236c1492e061742216ceed085910de28685730af210dc049881100e911ae10b809f099911a6ad28ace88cf051c0a4932712fd1196776942c889b0604567444b97aa2e745738bb729562c82223c087129911161de9528885705cc215442da622132a215c2e30e51108e1e083bf159d107e05986d509790ff6303802685f71d4c3b0875d16860bec5be411d808604741718b0482cb2bd40b28b2a8113119404443db88ca1a6a1e3c4650d3d0d462328350865b1194196432b88ca0caa1ddc46508590ede232842a8757119422643a188ca112a08ec69702390e5e23b811c810b021408e438b89e604721c3c4eb02390e0623a811c86cb11cc08e435d88e204721acc46f02390d3e236811c869b11ac08e434b88d20472198c46702390c8e23c811c863f1a6408e42e38d2604720cac2ab05c5043e0878194800311b4000431d8e5a0eaa02bc46f00ad0c66237841e852317b414843118bda1542187c033076d02e61ef80b8823f19fc08f4303872e13fa17dc381004d0b96934802685c70fcc28c42e1837617aa169d149229a1c648a542bd857a0b4c801830f20710b4e188851c857b3fe481042bb821604cc20085852ea90a9632c950e8447088c3268251054621f443d89290e0a0a920e1c1c300850a9e45f85ae853f2bec36e8b08852b15cc013428d8e6e0a2e02184c7044b27941a689e50e26) (ReplayFast.packedGroup 6 0x97c127837b07a25cb405d85cd0952056c0ef822d12fa26b2116c02707a20304b96815b04be173425480bb06f6093c0ef899300c2579c01383371d15077e013820d07e60b1c8338ead225a0eb4162822d03be4874361947f1f0e462c50e903b005e08ec30790f103c219dc513919683bf0fcc1a1874b0f5a24640ef422d804e25f43a5822b8aee024a08ac1150159085e92c83ba837f283449e8d70818308341e881bf01820856027824883bf1a0414341c78af2009a0dfc02704be0dec0ad83f307a24e7451081bf067a0e9421b8573049e0decaf38060837f009c9918a1b04be093c1bd81bf0d66183c2a28476837f009c2bc9322837b0f0c18341998332438c0de891a833319140fe8198837b077c0fb8f568363521439e41ab9e9e079c868418189aa135c8a781d9204905ee9cc83da82e74904006941e81f73ecc8ef8359239d03e6a2c82df2b2d027e03b80a480930124094892b264603ec07c833d2f660ce42d7928d26e21b0404f415d855a0eaa0abc0d10305050e02f822d015904560b980428213017c0d8804280b30cec02c40358212010c05688c312c6480401a810d16c20f8c099817b0bda2e8a01ac109008600d40564109816a042408a83c102862db42078bba8287009c4a180e9004e250c1e08157028604cc5b08b5f04a62ca20abc161134224b43bf81271fee055c15d84fe82af2d042078b4a8287009c3b787851286034426983492eba2d845d18b3315fa244c9504115804e02b42e184f90ae601840a38135080204540308135004e2db49d888530af220fc098c1571611045601385730b8e034405687d10be60fc43b789430af24dac074874f0e9a42dc1c38b3116920f0c053964f1b71042605a8027015a2f5c5b492cd12861b6c59d8bab094e04242bc8387052104265d5847b176d02d605a85ef004e04245b484131d26050c5db4109804e28fcad295e902862d8205ac00b0086034401381610eaa0fac05a81bd0a0102d601380d10eaa02b42e1816116a65954b94884300c248042b9844b080602d40d5400b815a0fac00540f38c1e01d2056c115168e02b45b8825f15b6009c0798ba10fd22e7c5ce95a5172a04245ae92db0eaa0184068813508d6010a084c115168e009c0568b7101e62e8412f8adb0fd22e7c5ce95a5172a0d5409980430ae611aa079cb9d02122e7c0798a3f16b903ce08a8b47015a2dc412f80f315b50426056851716e102b61fc81c7021202b456d8b9d0766009c9be889d113e16cc4228484821302b456d83f9022a2d1c0138ba105ca2e7c084804312862cbc5c9825725420a240df96b482132e7408a8b4705ca2e7c0568adb0ffa2be41b5829d02620424030413187ba0fec01340ad973a009c1b68131174205745cf80ad113a4df41d883d6815b04545a3836d02622e840ae8b9f0f9e28fc5ae95e900c20f340ad92012c5204b40c088f7042a02b4214418182622e8490084db1acd05761ee80272452267c10b8b94826304545a3802706da0f342e6815b07ba1f442f9822b16ba0afc1fa94e3173e1c349148061172a148c0534115822a2dc45ce802703022b6c0988b95132e0ae45cf4131973a04540c08adb16e20d841d7815d00c20c2c5d085ef2b0226fc098430b84564b6c5ae4181935e04560138b9d03022b6c085830b173e1fa45d083eb04ba0184a7b8b150ae62be408a8b948617204c5ce422baa122e7c1da830b04560182185d509173e0f641fc830b004e2e7417f83fba45215cc5ca43d7a9ee2c521aac02712862cbc3b7878517264a844298133111e11f457c420b87ba082a14fc36f16120a7c39142fd960a1e3c584405f84b62c4400280611642009c17e96ad06aa2c641b6805f164a0f7c10b83fa80bf4b6c5879651113a480402f43559642096c58882fd16465ab40028061297a25bc40f836d29421e141aa85bb16490d5601392db28f62c3c1eb835485fb163c12dc25b0a2e2c8a12dc25b16322c84013818108d1096e002813b852a018202fd2d70bda2c5a002cb2100be2c440028b1904b6009c0c087e9159e04ec59140059642017c5888027000a2c3428582fd0086153409a846b8ede183c2bc82e308d61acc85d446b8786051c0a493a50ade0cdc3aa846b25c25c3403a450b964257a459242fd9642017c5888005161a03443aa850b05fa2c92285c02701a21d542a692cd128615e4a058b0b162e03a40838135028e247a02fcb2100be1c34591405f80be0b94586444da9fe25ec42b970880bf0ebcaae8b20800b0d9c0028027089a2c8c3f4805f164911361b38005004e113459281810ede16c4567444d86ce54542264005804e1d4c3af80051645140e4728a1689ff2d7c06f8b2889f3183c01344f382662da2059caed01662b32275c943004d139e3868bac89bb0db45d544db9726037c597429182660a42267c20d11d609f225dc073097501460288440854f171c2bc85450a82150cb6340a7814e0a9a07acb051756271c59d80f517a913369fc8020898f27245bf416582ca0a7402144bd8b924fca02cc059237112de98d80a5099d0abe33a82ae88a301a422844a587023eca1cac39506f5123e23a8f87232e0d64191918b2726467a243d427122111e68dc8fa3072e476a23bc47908ee0e041b28f7e88f345ec7be8397231911de7bc832322f911d67c391810702465a239d7092402))))) (q (q (q (ReplayFast.packedGroup 6 0x26ebba809b03520cc41b291cc81375dd48dc80fb23b501e603c8295038e5b3c0e384f9013602ce049805880f3071c27c8093013601d477c81c709f2024c04d819f052a01d403080790166522409a846a833f071c27c8093013601d414a819e826f5bf41b7836916f5047657380b517a902ce030808705f9026e05984f9038e026c359939101a24d8204dc09b09f202cc0e3809301e204747d640f181a21cf204dc0b309f20a542a1973100c2151412f81c7010e2b345838b050b8a17a409a840115e21b5c0a38af325ae1e5451f88531612496c1d7809b01e20d641ae90b2816713e405985450a86060ca648eed026e0dec1e68394826f02cc2a2818329923bb42a181c704b104ae09584d104720d647d6412ba3b6471c1ae8fa2816704ac14a85450a86071c94c81c906f60de41ca87e707460f340308137019e024c05680b300363eb47d18ed104730d3c26840b381663c7a09bc087160e02b40028137159907260e38093039108be7be8f7b069e3dfa0e4c2a7039104ae0e386570d6219e496c867f052a15142a1812b045e0dec1bc8239072a509cb5d83a30e820ac4bca828684735d143ab422f838e150c0958545012608bc12c848f0472415ca7882fe84b3024c18281c8845f071c04982610393093c247412b838e195c3588679025506a68dc91b1069e46f20c8cc4b183a31143868c4880cf0e7c03384ce81f70d2c8e340f1a8fa4b62042cf770e3a3e8a01bc03709f203ea02dc4f9006e016c7cc8f9f069e3e9202dc05b06460d648e4405ba3aa0d748e24037806e13e425291de806f0fd401b843f04b249f48df8439227a064402d81a903ce021418081ed22ce515c5149745052a41c47f6845b29121684a0594c50cc642e4822844b23e60c5c0788097039106a693e913d1e165dd477c90b923e601944339295045e0d542b08295029a1314a2b90711fda441c7e6802d0c7e18840d49283059a2182117d775217208bc2a2814d20e110e60c591be87eb46fc4ec83f5001a4a0c3108295087110fe77b8ebd0cae18a212cc0371f1e3e940c5c6572d9e4a440068295087d00de26d8f8f04b20a544e68259052a515c7a786470ad23cfc2b391f30ac20d542a68d730d1e3c2c2628f1d24fa00dc7b0830100ca219c94a81a9059a0abc7d8937703150abe3dc82ae84b33b447b084f9045e3e7c2a18fb10b423cacbba8ef928163cfc8f98faf062e1ee412c84d919da11bc65944db864613e48ef422fa512116c310822e895312a437f44d1a39a0c8c7cd44cf86f624441bc448786f6121c1bc42af8e7e0aba25ec4b3044512d693e84ce89530f640979472890b42b419890b688fb0204b3b8323096911ee5958b3d16660f744cd446b9e763ce41b28f3c88d30e1c0564465852a4ad2225d13d208a09648f441c98c22219c0e44445a23207847b84441865a10f63529622835706ac0f981dd1ec110ee49a8bd887170e2c021415f85ae057c91a4437815a010c2778b72885344bc0f38f92884b5ac49a84027897a009a160c2c1004d0a9e1538026882b119401342138426009a208c5b3004d103ea16802687f7229401343f58876009a118c231004d067e0cf802687cb0f9401342118422009a1edc8d3004d090e1218026825f04bc01343d98c2e009a1ebc9d5004d0f46a3d802687771fd401343af8ede009a1d5c66b004d0e96b96802687073a2c0134375a6d6009a1b9d339004d0dae3f4802686c34b3401343558be2009a19cc577004d0cde2f9802686431424013430b8c16009a183c5cd004d0b5e2e4802685430a84222884f23b5095e17f83790b01085601386850b92104416e41859f6a1c5c7d1411980ba03de26a866f02b902f601385c90cf2181438140b1804e172433c80b080fb42bc85a90950706400a03cc07900fa3e841b28faa80fb0e5c1c091d880f346ec7c88323236d004601385cd02b608341e8825f006201e4afe80112e5a532425481a500fa0fcc16283ad0b4e0c841278eac80fb009c45986210c1e061421e85790881004612f837b002201e49938061049e579a03cc02700f2218412f803100fa006416b857904ad01e6018806f00f2097c0e583730e950046013803104be0f442e680112e5a532425480f70aee183c21d80bc81ef4ed403e89de8023009c008857310c1004600883d1034a009c1068573042a04a2008c02700620f440ad8011003214a408c80f7061615dc183430b804e17c4344868b0ae10c1e4598009086d0aee04f85ae849b2d5c31c8b7e8063009c3078030818324b48d44031804e030412f837510d6542401885770af20184027c77f028e0aea018c0c104be0dd44358031060e0f4410693c7041a280423a40318062013c3df8027009e0aac01886b30af20f44a1a8414809f009c06082ab00621acc2bb814704be0dcc183874a8063009c12f80c110d60dcc18380310af2123a018c02704be0304435837305560c1ca8483d1041a08641268031000608ecb9688610d22013c0218029084a09c443140318efe1fbc05790ef1f0a467489580310e0e1342183c027012615e4a84825f0aee0184060959106ea21ac3bf82bb925a04d485242b9a15646ec2a991ae80e301c4a1f422b8456009a156c0610523051c3d8822c81e703cc01342578c1e02f2129c0ad008613bc57d422d804604d485341dfa9ee009a060c0270182) (ReplayFast.packedGroup 6 0x12c190807908fe0ce493887ef06f20dec1f982bf079e0a2c330842f0e650a2e938877b2d62145493a806d068d08e60af823f004e03c411e8101009607d411c837b079e01e419c927100c23d1c02f8241852e03665bf8b7516f62df43ae878f01b108fe0af83210096040411e80f1091a0adc19c9271058103c64d3815f047a03c40258321067249c43f7840b058103c619080f0847b122c0af42358532017a0dfc2d7059105a6b81816902de0e52080c15f0916269c080804b02be0c8416b8079067249c430281bf004e077cab5868305ba1c2433093410efd06fe0dc87ef1b7e0b042058235047a1f7c15a41b9891206fa0dbc2d72e960b72025c04b020311fc0af404b82be0bbc120823f0c42114c22b8e7106420dcc20785950096113c25681b9036e00a4173898f02020ca40a3423f82be0c8418682ef0482000c16e8373081e08fc2d6848d067249d49ec828b24e20c443fb85fd0fbd0c461b9832100da0ce4b51970304be0de40a98515004e0adc4ca428b82be0bbc1b9833924ea123463f828b2e06097c158899485170c8418681ad07b61c0c145430d85ae1812177c32105ae19f424086590593181416e424182be123419c92710f3d06b611d837282bf06b4186815f24fa48143cf415f82be102c120415f861a06b4164927d240a057c77c977506860bfc27c847682bf07541aa830d00060de41bd82ef0ada057c0c1954b12f90bbe18681ad05920dec17a82f706f2481414a927d1df20bbc27c80e90622391c10e831f010e3e347af8fa91e623dbc128853516650c46ad782b0861b06b493e809300350aee1aa807b0ada0aec29942ef87e6133a120c093035a49f44ca41ad8cfa1ac432c84f905924a4400680192d9e50c493e82ef081e132c0d686b30caa034414a8ef90482121c12c42ef88be49f40cb42c9a7260b24241927d00350b2603c94568583010c1e98f470d561c7c24f41f583ea08e6b8a90e303ee07e47b741f583ea3d24871820121d107d611c8f7f03ea3da211cc1f32cb5084e2b48146840b48dc43241558cf61ab418e83610a29044e0aa8385022506be0d78baf00f2081406884f9004e0d841d7857f00263be4059c30d016508160c18b73040a0a540308bab2a12139a102c1831756081401384eb0afe542496d89bd033508165d781af835e10e45d583df16e610fc4ae8bad2b4a57a421b41d580f215fa0d7c43915b906961b385b483372e8c4cd8bac83230e6c1c94171802e4af20abc2c113e248ca07fc4d71ff502ee890914703ce3dea053c77f015e46a2050c4d92061013e26a84df2065009e19b80270d52084c0e384eb067201840a3804f06920bfc068836b075e134c3db80e9104a04d410e892d2001013e19b80270d52084c19c814709d60f9c38580bb009e0de4850909d092e128c84c8f37061e192c01984b321220edc39682b1115e428c10c93a6809f02ec19b80270d52084c19c814700c213aca5281c70fa20f9c068836107e20dac1d7825f06ea1bc43db874f01d21d3418584a3091601fc00385af009e028405381550206268407f89150379029e41d920112f205d2027c027066e0f9c24584970d52084c3e8870b0996013c17780a681770ce408b404fa1323f0c84e909b11363fea013c15707ce1ccc39e84eb01d202ec0c8833900c2034437a86f1038e05c416b802707d20dcc1f2818308fe12641fd8147009e04f40ea807e82e3055c1f380bb0322066c056415781760f9c39e833900c2034419b81c709d60bfc109838307ca1e14056824f05ca055c28d81350bd2488447988592e122df4595831116e5055e5db836d16e902ee1f3873d01a213ac05d82b081ff189429582c907f65b1205dc19107ce1cf419c806101a21ccc19b81c70fa2077c11d823d02ae056c18380c728c205c405d80192a3214b41c183d10e920bfcb7c804e81770c1c06380bb272e57f40d280ff0e9506460c883e70e7a13ac06887d106f20ac41c18da9064906461f3873d0672018406882890e661b6c19b81c709d61f441bd837905620b941098383065e0f940d795430f0a08141d385830322590ca8c8238832303a4242841b03222bd41ee86b50f2e3012242c21d0c6e1c342e7415787ce055c39e446f8dee1cca10bc653042e285220bd22917750cc620b8330822304441e78424807700ec577446b8f621a043d6874f0679112e8e991e706b23ee221fcadd0a2e02d45d6443984be54241f58b73175a2eac1da836d24524df45d1841188222272129c35d04a610e45d7836b0b1d10e61ae811507ea57a45d543df87be1e6435d843780c20a545d1435d86ba02b2129c0ad06ba04541298bad15ba2eacad281c71745094e08a83f5015a0d7421c825f086e34d4b849201113a267c1b48252887302b41ae8bad0872097c21b4439936a25bc40f84dd133d0fd619c806086bb13bc021434b8cce1a7497f8064866326147a5430587020d947d643019f260c8c8de42fda16e0d9485d422982b608a2153c52d09890a1e12f812684c312148584239861616ba0d6c4ab095a0b7422c8028823b04745eb406b878a01ac1549665041a0aa41f781ac8387051c09a80e7038642fa117c6b3038e59f40e4c25f0a0106a611781a923060c8c8c241a986ba0d648c640b9960a2bd458480b915f9067e15b87a5056903ee06883da8137026cbba93e90255)) (q (ReplayFast.packedGroup 6 0xc6190817d0062059419084cb0096000403a801502fa001c1bd8379032e1964a428e71131e0ca4ad840478e3a06aa018c321002a0004003837b06f20fcc02382bf2436012c03a84cb290a065a014c16d21c50056003837906f60afc1908001056a0adc1f9802917da4fdcaf082b507e60afc9fb83530371001e0008015000e0ad415b8029006210cc0318dbd00a9018e15a83f3056e1ab433d92a50022060a02ac7ef037209e482b4031802a001c15a82b70052000402581c7064201d40be87b504f200c4127815709c900a61f9832104da09ac0e681cb280a02a416e83e5086603140be840f005216ac407400780d200541908001009612c402a806300de07340e5800701764bc408f843303ae032487181f701060272031c3210002012c25880630d0a072c00380bb00c6076408f849703ae031c064c1f303fa441418790e4818f438c79281f72292451c8a2843d079102ee03a846103e901be1f991170332158c13f86590cf60ea202ac001064201544c4808500d2012c258806f017603240f5823c817702ec02e809c80df07f405d80c700dd015604280150096071c19084b102024bc413a8019001a0154087824f02ca02768a3809d2291043e15f96192dba0f340924101810a01a4000804b064212c40b2817900ba010c0878203039e03dc8b440858002012c0e3832100c6188c1d583392562052c4b28215003201d441782a680d30054000804b038e0c8416b8069049e10d40648101067204e4042862312ca0a82042c069049e0c8416b80010096071c00a80c902020ce409c8435010a0e0c07782a0810b01a4127832105ae000402581c7002a032408083390272018c34284352f621bec313811f010a075a09cc2bf056a0adc136827104ce0f2c19f833d0d0249942a482292acd040621a824f02020ad415b81390baa35a426a8d76827335b46b582788203040409c8989039e3db408f83268273135438b8f6a82033dcc0f881ff03ca3d447d3811f1ec503261b4836f19fd01a60008f8680c7445ca378198802b0c84000804b09620bfc00a82b5056e01a4139826d019204047be80631e4e3d6426b867702b90406000833904e209b408087ef01de5074a3e83d08203012c000826d01920c8419c8273096208ec0d683e5036e0d4c24983450cc6010c1b181ed01ce015c38c904681933dec89081e103de439c8c28659283901a617f8321009601a48c1918900861c3c8c3406985fe00040648f8680c701a40318f5904d63c9a064c2ff064212c402e80c923220404202903702ba0b3c33186730a9a1ecc8d2410185fe3a9400a82b7056a083413787728193017417f8321096203dc8cb40c793120af404180691eb101be7c1820103e6079c8cd90ed023e44a200ac2ff00de0054021829d16b22dcc0e38b7516f6010c19c80610bca04e40e240158642000402584b11ed2451c8a4805d002a027607b914e802b0c848a4804b228e00047b484b10672005424b8101228a18fc32c947d00660edc0cc91511156060433992e71b1900567b4805d2292445c8a5818105a60052037c2ff0642000402581651ed2451c8a4806f229e188ca708965222d01be02e8041896203da015c36906de12e2000c02b0002024c020849901f6060c1ed82b1018e0dca020c15f09360082015d345045600040af80792c8614b41fe802b0082010c6ba82d7046a089431180eb2ab60fec1218256808300ac000822b01264d1424c807902be59f4030804300de0894020825f02c901be16b862301d6084403782430c0a0fea037d3c703050106112829302e900ae0008093268a12640af82b50816132c15981ad00821332010c6a70d5206fa002d00d03ba186c80c84d9226500060498339245e0004b2185fb0192024c0af84b1094612640f480d10552008403793f904da20e497e93b300560d8405b818f2f6200142f3809d03f2418c7ef909d22f6025c0c388ab2c4500161b0804b09620184145814f008600140d0829703f21a54116910916a50a5e15c9623115e235c1a884d709b2472a0a7c29703f23fd40a78ffe852f40e48178ffb105240c2145c19f03f23f0c7ee85531fc5067e7f78fc50aa63fa2010c1e900020aa40af8093094603240cf8609004107a600080930946590c2fd80c902be012c11c804127f203fe0f48061035e13ac399827108d60d0c17f823f051603fc84e428b8aa60a6c26b9038847f04d484d4239812612640af84ca83d30e3415b40c98002102c064419f84be58020bec5ad081d03261bc80011b5205f40e680c882fb0dec1bc82bf07e6024c19c849902be05f415b84eb0f5a280c265417dabc2486a064c001012612643108159019206b4a43415984720dea064c3790c5618841fd837b057e0fcc049833900c201e41a480811232487442087850d02060c0cf9509079a06bc3bd83950206014e0ac883b11d2179403c813502fa48845dd400180a600041f7815f0996010497e95cf04be0322000c0930096057c9a283390962132cb0492fd00aa01b442581e9077e04248b2916b0542456c00a800109ae409a000ca09000107a61bc82ff03d2452c8a29147204a452416984d7000107a6030813503d108f688984d5223508e6aa5818282bf0c840494101885e124c05840f19e820c64857404b82be11fc0af8373134e040407882390562057c11f8027047a) (q (ReplayFast.packedGroup 6 0x441201ec02f007a010402c86b30e1619f41c08045070e49f494896cf061244bc14a903d09b24704396803722aa10a40a6822320d243ecb1a8861286e0f341758280808b06bc359404186b200bc9bf814d272641aa01ec381060200f4a27847c807b0e04180802f007a4f7423e403d9e0204ac0048355052a159c2b084c528ae47bc7f8910b24fa016c89f864d044e19c2017c02f09f242da017c03d215a00bc020804521620d6424d8f42808b0104017803d031642b2020c02f007a42b485d8323069e3d0c83d90b0805f00f401790ac807b010401e842109d20e04130845f1e8501060238f43007a122c85880412182011421084e90092135c802804b212e0c3c85e404b8e5a09cc05e40498082430402284b1007a108427481af016202f409780492112588c45788d706a1012602090c10ff256a401e404180ba01040224047894600f60228049007a011a024c4e90842132a01ec03d2175011e02390bb2c12401416c89a72161011e27482fd21763d0c022803309624b7c352832c808b02b425990bc807f4ad414a8172805f00fc23f8499092e12442588f43008a413c01783fd2162017485d8669216e38b471780f700ae43048028047098a3f1c85e8a2f0e32425c196827311b6010c415802701124d940004047892e42ec23f90b10cd200fc2588491216e12647a1805d00ae401407b90c1008a413c01780470a560004044882711ae0cb438f909704e659e2023c5a5092e42ec23f90b10cd200fc2588491216e12647a1805d01ee43041fe830b038e0ce471695190a5a431c31686330e9212a4862870b0c861ee40bd832c807f12647a1847f2162125c85d8491007e42da022c491216e11fc8588497217600fc258847f2162125c85d8669092242dc85e86410e321254196908911b224841e38203145242a201fc2312112125401ec719217900d656a803516d500a64e28510804b018408381ae80474e0c9b48450802b038402f40078b521d42001c2ff05210006000804b000603cc27c80030002001c00a8023004a18d40dc8eed20ae08cc1b8831a804b001c01183ed002a007421983390006000401297b12f660cd4197836108ba085420486bf1f9236b41d640258046005400e80010006012c0128263039a09b4a078626804b001c1d78023002a034400e80010006012c17682b301d6501431381d103b603a406882b307da000c0008341058a138c20582d48047001c00a80d1003a0ce41ba83af00460aa407581c300c1008e0128007003a0ce41ba83af002a0344000804b09620acc135826d028e018409a8023217e400c07890b4804b001c00e833906ea0ebc00a80d10002000c025802505523bb49e087ee804b0acc07594050d1a189a00ac007000603ec0018007002a009403c802904be4dccb01828c80531d5414340258002000c0228007000201e4001801d0672357c2198eed20ae59f4030877b0dae0dd41d7802505ce00a41f7921b0246010a014c0eb0385009619c8375075e01843d480850385005600080031329001e0038183002a532477640158002000c012801d002a0112003c01d004a001c00a84331ce200040018044804b007421980030002012c0d7802500521fbc0dc8dbf03060cc41e9837906f60f3426b841b01d210bc47b82650e7500a601480030e6500a600e8433000610bc10a873d071a0ac2012c01d08663bb40128029071a0852014c0032ad50096001800103065324738879e803b000c000804b0255001617f83790351000e03c80010096000c00e84f9035e008402380d1007e5b6c9c895ad0cfe19e4012803d09b200140144047803a008403c811109f2000c01f96db26fe056412c403f803a00840258001006313e402c401d8d660c8400e8015000e0de4001803f006203bc0218047065e141a023c01506420004023803c80631acc1a9801d000e0de40248030808f011c87184450e1e00a2024c32f070500fe359801d000e0de43c283830d660ce400e8061002a001c19080030002012c024803f220a00f40f9882d2126154c8ab403f808603bc359801d06420d4c00a817d000e0dec000805502121c5c0b283cb041a00fc3ef405581de1acc00e801522e61c3c8b7404981de1acc00e832106a60054001800109623e4c7d18f771eaa0614220401d8d660ce419080490a8e0dd41d780ef003a039c2838042809308bc03c88092e62007412f812700f2010c49689a1046a417a00ec6b30672000400e83750cf605542a387ad05520d842058470803b102c359833900f20074190835302fa000416b805507da01a41c8865f0b2601243a54069803a1acc19c825f0cbe08bc236405580f2007440486b306725cc41d78079028e0184073892d026a430a00ec3af01de1acc19c83210002012c258854700c2039c0a38135215e42fc7a081192169000e03480032622197a001c65900d21ab433d86b312ca047c02a80010006197c8f980430346001cb30948505260ebc00e8547093a2cfa034c0790002012c27c802128ae0162031c7552695015603c80552622197c27c80212dc9015632c805506a61acc356811f12ca010c1b98321067219ecb30828500620ebc2a380e680ab196427c9389004313e424b80208007196400180011e1600dc1908339092e0084265811f12ca4ebcb30948523e608dc02a80e7066600c202ac36106bd) (ReplayFast.packedGroup 6 0x5064168401b801e007c12540198672000c00b800d0012056c00284eb09f256b4405922f04ca09acbca931b02ee011c28a801906f60ba49cf82f30a4e0be4028806700e90066ada80790251005e00283f300050036002800d05560a2419c806100f2542409b8020801b001419c80030396002400b802b0de612bc27c82df09d601e4006801b02ed0036004800d005a001419c80030396006400b806102b613ac27c97950bf601b420f86a9031a5424840819701a900b627c81048007018400284eb000500ae27c873880370ff4183815b0a2a0b82004c02b045600ac19c8005003600ac183815b09f200240168023057601649c886f70e7100b627c804a80430014275805f00420362015c01b07b6018400283b92a1213ac03c802b00be035409b8240805713e400d81d5092e122c9a281af1eee2824bca84cb273a4182010c3dd08e5006e01680c300f20014015815b09f205bc00d826d04d2098c02793812d9216ac3ef83ad01fa008c24580210072520c127401b805a13e40b7802b000a056c00d8093093250249a2943d067200cc13396c90b561f7c07f4033a68a013a00dc005077200b4061803d0672014c01581af09f2010400d872d0916016c01981e10c3644d202dd00d22090106a84803d06720102029c061000a13ac27c81b3082a3f248408eed097e189428a8075011e50fc138800102a6133c07682ff235500f627c802d018600ac00283b900a64204776803c80a707549ce80c300f20014b0e9509077213e40298555027e0de412c84c30efd014e03c84f900a609649bb84250079014e0ea800506f20dec4be828f02a500b6002802b2c3a54241dc816100b60f3400983bb020600b41a4837905ea0ba40e5805d02a61e1402983390ace243a029c1af000a13ac03080630102014a031c1d500c201e400284eb00fe122c00d80d480bb00141bc81cb26da04b40a09441274601840ea8079000a13ac05c800100361d4424b957e805b01e400284eb005a0bfc1f981cb10464a9415f814103c500b625884f90e1608e481d8fe5232e3e1c2478097005a20d4196405b80f20dec127877f0181015e00283492a020bfa02ac00509d61fbc06a402b800a360cad683b9060e13e403c802b009e4204b6d8111096e132c0b481a704b1013e27c87328057360c27c873306725e5403084f9060e00ac03c8d83000a0994135826f245e56b4a8483b902b606bc24b90810d4e00843548373037605bc3ef9483049e08fc053819d09aa036a025c09b003901060308079000a13ac06a403b81ae3bd2015c09f00ee11fc98d84c8804f017c013802b02362d843c88bba80571064575402795ce046c5db4013860e04f2002c0050076004c01381af01222cecaf483f48027001400981af09ee131c015804100aa2dfa020c01301d2077c158902c807700ec0d7402783aa004c0c19509012603a40d784f9052a013c02e400580262fb495480e90fa2009c0ea92db000a3be42b283d927fa05c400984f9004e03a40ea92db000a3be41e8839b07b21bd417f83790306542403c809300ae11dc3968041278e2fbc0254057804e03a400984f92552075496d80051df20f649fe800d07a20e6c1c787d117da159403c9457012a500471e400585fe0de4013809309f2001401c817f0dea4e42009c4f901a2015c0138361075e3be40ea80b30025015e02b851704be0a540d7805b0672034c034806500c610ea032c0e9043a0192031c5c50672024c27c829501a2008c09685690136100402c96db2b4a018c5a5406997b22c245dd8bd707820dbc223406581262c1459d8001010e1bac9b28f2c80bb008c79790430ad20d6481f405b80b6034c02e8bd907c2058c5dd405d9ace02d442b8b3d12f6530a02dc4f70c6e02d435b405784be034403c851700c214043aa8147005f04d401740558bda21b41ff84f7043a1044027c21d01be11ea001c3790005012e5828b0715ea0b6c57e404989f206c41d282a50e79011e1d283bb06f61122014c5e9026a04342df820906fa00a4bae87bb11a1011609a820a807f59844c79484807b11e41828300807306bc01c9183009e464201cc4050142462201bc19f057200e41108acf129a085a019c4071f35009608b802e8047024c27c801d805e008c347812b003a00cc7d183651f261a3c09580250afe515c2a685671f7249f4941801b1ece4ddc1578fb6806700bc1cb832323723be48f380331c3a4792019c323072e46e40129457220a07ec2bf854d24fa0abc89d4025852a116a00ec0230d1e04ac0178621003a0e5c19191b91f9a11f200ec68f02561a1c34586830c5a3e8c7da8f671f720d943898f93004a3edc32187b90696007494c801a804b188431685432a9e0b943bd4023805e00cc7d18fad004a19f4011833b00f24ad2012c0331f5a00f47d186b3004a3e6c01f8f93006e12cc056402588860094232833a807b00cc7d68fa3007a4e4419d403d80663eb402086b30e163e8c017818b1f2649f49488ef9035e0c247b3800d1f723cbc03284d910d23ed443f872d094a3ddc12884bd05463d5410c908080473e8c316867f0cf219f433d80011ece3ed47cd844b062e13542a98022806700f48ed803326fe59da020c0010c4a1ac2019c0591df2479cb67829524fa44ec94891b9006600bc04381512cee019423a886110ce50dc16692950a0a)))) (q (q (ReplayFast.packedGroup 6 0x5c24900889d001b1b64582400980062eac2f68005000e010c004805f008a082c03092db09e500265d585ed000a001cb3e8bd5076a0c545b4807925b615fa003c0030086001c0048bd700362eaa004c00507f200244e7800c8013000c2f7800700860014004805f0416003e0968022801300141fc800900c20a54003801500060014021967d0036066a004c0050012001c2a6857f07f2113400687e70499002600180090085001e001804306720184003800997ae06245d5400786720184af4800506720184003805f038e004c44281c0800f000c1fc801500860ec473c889d2402557420e8bd6800b0014003800916fe003c1228060802f008c0968018801f0ce40018005000e00245bf804300362dca004c005000e2bd400086250c660fea003c007075e097c96d87a300c200040048acd005201e457e4009800e0ebc3d18020800f001c5d580030086001c5eb86dd2a4a25ec42b83eb1cc216e4030812d0039001e00480612bd2001a004c00706720a5412f84f90006010c011812d05c600241c58add17460fac2f79343021a1c5c387829f0e01002600b91da800f081c12f8aeb000e569414a8bba800f018412f8aeb026a00a45dd800717b2204c0e38b5707860afc1b88e9b107a04c2003c02917765cc43f3875316ae042c0044005800e007c012802b16da0d6c00283e30266097c575829517765d7400783c1004e59f45ec402b80560ce4002402b800a0ebc2b58022804b2f5c12f8ae706d62f545b484f3175600942f68413038e2eda012c3fd075e1e141f192c90db62eac2f6843110aa214c40d925b003201843d0802180022c1200fcb7b0006007c0308b590f2a0d6c02196a9125e214c5ba8819038e108a00fc33905fe2d645b9800316f6010c171829516ea0bec3e284f512ad006e011812d0b71001e0018043003613cc003401b803e04b451f801a803f001400ec3390045006e00180430b722d7a00cc0030716041c270855e801b00345ec401780061aca00ac3eb07ba2dfa009cbd715d60a0c5dd400d97ae2dfc1b683dd0e1a04ec006400f821a2232006cbd7082e2f62004c36704ba04d41be8112800f16e45d54005828e0092001c4f9000a13ac00180d107de003400483c507b618541068a170af601ac05f827d09da091c4258339032a0bdc173803f0f62001a004c00301a201e4009800f0672024c27c80232696084c004400f80060344009800507de00344ae807904be13ac27c8061028e1ec40078081012648bcb00816b01f2482403887e30c12064405b834906ee0b3402f80e7026a074c1de909500fa4d149778036801f000c009800500f2097c00781270786566ca3b8016801f004c00783770006034400284eb0f6200340ea884b002a440400bc00509d61ec400180d1028e00344ae806100f2097ca5480e7026a42547a081f3210d0056161800d000613e40de87510b4a1052007c0050006566c1e1800e8027000c0688755001f01e4001800d12ba0722006c00304be01e4068800d0eaa049c4d0800f0efe13f2007c5170005003600680050006097c03c81af001e13041728376801f00d42f692d710a221149058142801b0034002861500050036002800307de097c06880cf01960834281842d2c064c6c13e40038006060a004c09500b1000e00284f902b60c1c00480030126003c00682ab041a00449a08a0103aa005425a856900260e641cf805708b21f7c3588476802b001400480030126003c00682ab041a2804018401386aa12d42b08533073e005a007c3cd07aa06bc004800308d2024c27c807906f6093c3bf8f7d2326021c057400d8012000c04984f9001a58b41d2944f00b2075404984f90ad20072006c003001201e41eb809309f20164001800509f24a0c948846e800700340078002801b004c1bc837b057e0f34002800d0556000c0048307067249d493b8841003e1b0a009c00300260ce400a4017814a16ba00ac00507e649c400a9795011e1df42314015a4e200141f984eb02ee4ca4343832a80270bfc00284eb06720ab2006c003001a003e03d845500490036001800509f20ce4071400380120c1c0ad80050672005c0068003002600541bd83cd2bfa003c98d802100360e82007c3cd09f20b7c183813d0a4e003c13d802d003206ea010c01506f60f340098049000a0ce400b815b00060afc9828307001a57f427c82df00124c6c00d84a1095e03341ca804d00ea0ff43548749041d006e27c82df09d6555413d81bb02ce00663548074802b001427c801305be0ce40018017001a002400a801b003200441278021072205240a281b30055008600280170006006c00c801100c200241838021005d00660ad83cd280e4c9c233830328d5005600284f900260b7c19c800309d614549df832b037600541e686132a39005600284eb067213e400982df06561eb428a8003002e0034004815b0022093c0da873900324ca413b82c702de0052015d6f70029006618380052f2a05149939281083e586a009c3390006005c0068061000a13ac27c82ab0032004c1bd824f00721cb4a84826d0036145423581b50292022c03c8054803713ec0bb4013800a0aac001801700120c1c27584f9079a57f4009801b0043051400fd3272c35006e15f83cd02b606bc00284f902ee09b401d928c80270f340ad8515003612840098981019a) (ReplayFast.packedGroup 5 0x2b4253835d25921b6c1d7868100860f041a682f10ca2096c05582890409004e0098011002a000c00883af0f0a097c3e8800116a6003400485ed04360f141548211142e100c9958b68802b0ff496486db075e1e1412f836b000600040568043052a01842f2801504aa4e3c4b188cb11d2071c00b4015800202b45748b550b860692009c01104be0dac280801507fa000c00892c907860fc4009840d04be0dac3e88001015a010c3d4821101ea51cc311877b003a0924a31801f06660e74a78401f84be0dac00080ad006a0d6c27c808c803b087c27840138022097c1f8800108160dc400980150c2a00664028356802b000c008825f06d60004056804304b600244458ae915be0c4c566401387fa000c00892c9075e1a0412f836b000202b402187030d7e004c16580e480270fc420189f6802300145bf8b7b0b1e004c030801500060004056800516fa010c4b1896d1186004456b4015800a2dcc00980610b1e2df400080ad0b82001425387c9127601e45ba401380060004056800516f6163c5be85c100861b2c14a8b7505f61f644b4896b11c6231c19c8003000202b42e080430d96045425d4011800a00040568b7d0b82004c5a1801111522cac4e889628027000c002815b00262dd400080ad16fa170402186cb0fa2149c090801510a2214c905888f271e1f641be837f0ea6256c5ac88b7046e0e8a00ac0052d5225e413c8b2a8027000c00080ad000a2df42e080430d961f4417d8931125e1f645a18b5912c609e49008979165500169e69509000900360018001015a010c1658b3a8013000c00080ad00862b9c445805e800b000c0048043000202b44da896f103e0014006400997aa0016001807900020db402180ad000a00241da87671369001600180790002010c05687d7000a077c2cd805f07aa23fc56f4009977200162978004800f109c39040058006010c00080ad06da4f341ee950900120ffc4518941000e0454039842b0a7a216c5aa865b0009001e003800980064f34a848043053a2c1a003c36d07fe2274900970907e9001627c91b8800300141fc80090002017c1d8858f000e55741ee8061052a066a003c003000a010c004800100be0ec42f6820b025a557400e80608003001400480072cfa004c3e883dd002a000457483b30d76557409d8bb8800308341fb967d02b600441e6948300022c1a00ac00307ba0db402187c9076a266c386899f00c222744508339052a48040c9881905c6066cab187c501ba2d844968adf02b609e2009c00300860fe41b683dd0026018414a847b1102066a009c00306da1c342f480a30c6e21b2004c003000a010c004833900c2)) (q (ReplayFast.packedGroup 3 0x2428b8ae88013000c0008007015a010c365800b0b82002412a85130dba2b72004c0030086001c00087ed0fae04740058a3f15aa0e24422920b0286239c06940078022001c1038007002201e45dd825f000e2f5cad28aea800f0ff40018009000e004496486db04be0dac00080ad0086094c5d68add0d96026434a8afa80132eac003c01104be0fc400080130786001c00680150011001e001801100260f0c12f836b07e2000405680430596001c5748b3d1116096c00ac2a9246e239c00c400787fa000c00080ad00860d7400892c90db60ebc3c2825f0d960054566869506de001a00ac3fd0006004400983c30002) (q (ReplayFast.packedGroup 1 0x1fb428b811d2bd2018419c825f0a2e002c004800f0006010c00380010fda047451f8b6b015a170cb14895f0802214459e8b55108a482c47381428017) (ReplayFast.packedGroup 0 0x28001000e09140308b730006001c021833900350006000825f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3261 u128 128),Z7065,(R u1 Z3 1)⟩,⟨Z1008,(R Z4270 u84 84),Z1008,Z1008⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5329 u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z3550,Z7314,Z141⟩,⟨Z1197,(R Z4592 u103 103),Z1197,Z1197⟩,⟨Z1847,Z5474,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6464,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3758,Z7535,Z455⟩,⟨Z1355,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1355,Z1355⟩,⟨(R Z2052 u8 8),(R Z5747 u124 124),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2835,(R (R Z6670 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z3978 u8 8) u72 72),(R (R Z7696 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 Z1470 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R Z6028 u64 64) u128 128),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R Z2996 u124 124),(R Z6834 u118 118),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z7105,(R u65 Z29 65)⟩,⟨Z1107,Z4314,Z1107,Z1107⟩,⟨Z1712,(R Z5373 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6272,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R Z7348 u118 118),(R u65 Z227 65)⟩,⟨Z1223,Z4652,Z1223,Z1223⟩,⟨Z1863,Z5544,Z1863,Z1863⟩,⟨Z2652,Z6512,Z2652,Z2652⟩⟩,⟨⟨Z504,Z3799,Z7579,Z504⟩,⟨Z1388,(R (R (R Z4810 u8 8) u72 72) u124 124),Z1388,Z1388⟩,⟨Z2107,(R Z5795 u103 103),Z2107,Z2107⟩,⟨(R Z2861 u64 64),Z6734,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z894,(R (R Z4007 u8 8) u72 72),(R Z7723 u118 118),Z894⟩,⟨(R u93 Z1493 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z6861,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z7146,(R u65 Z62 65)⟩,⟨Z1142,(R Z4410 u124 124),Z1142,Z1142⟩,⟨Z1763,(R Z5389 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3656,(R (R Z7394 u64 64) u128 128),Z290⟩,⟨(R u93 Z1286 93),(R Z4712 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5587,Z1957,Z1957⟩,⟨(R u113 Z2726 113),Z6556,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z558,Z3829,(R (R (R Z7626 u64 64) u118 118) u128 128),Z558⟩,⟨Z1409,(R (R Z4826 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u108 Z2164 108),(R Z5869 u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2901 49),Z6777,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z942,(R (R Z4033 u8 8) u72 72),(R (R Z7765 u64 64) u128 128),Z942⟩,⟨(R u29 Z1510 29),(R (R (R Z4891 u8 8) u72 72) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6918,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R (R Z7237 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1173,Z4539,Z1173,Z1173⟩,⟨Z1815,(R (R Z5416 u84 84) u124 124),Z1815,Z1815⟩,⟨(R Z2574 u118 118),Z6426,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z323 u8 8),Z3708,Z7509,(R Z323 u8 8)⟩,⟨Z1329,(R (R Z4762 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1998,(R Z5669 u124 124),Z1998,Z1998⟩,⟨Z2797,(R (R Z6599 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z671,Z3868,Z7663,Z671⟩,⟨Z1426,(R (R Z4842 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u108 Z2217 108),Z5988,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2962,(R Z6813 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z992,Z4152,Z7813,Z992⟩,⟨(R u29 Z1564 29),Z5089,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,(R Z6987 u118 118),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z7083,(R u1 Z11 1)⟩,⟨(R u29 Z1056 29),(R Z4276 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u80 Z1646 80),(R Z5341 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2470 80),(R (R Z6230 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z164 u8 8),Z3566,(R (R Z7319 u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨Z1851,Z5480,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6476 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3762,Z7555,Z465⟩,⟨Z1359,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1359,Z1359⟩,⟨Z2067,(R Z5762 u103 103),Z2067,Z2067⟩,⟨(R Z2839 u103 103),(R Z6680 u118 118),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R (R Z3988 u8 8) u72 72) u84 84),Z7701,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1476 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z6038,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3002,Z6839,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z7112,(R u65 Z34 65)⟩,⟨Z1116,Z4333,Z1116,Z1116⟩,⟨Z1734,(R Z5377 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6286,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3620,(R (R Z7352 u64 64) u128 128),Z244⟩,⟨Z1229,Z4667,Z1229,Z1229⟩,⟨Z1894,Z5550,Z1894,Z1894⟩,⟨Z2666,Z6528,Z2666,Z2666⟩⟩,⟨⟨(R Z509 u76 76),Z3811,Z7584,(R Z509 u76 76)⟩,⟨Z1392,(R (R Z4814 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u109 Z2122 109),(R Z5811 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2866 u64 64),Z6742,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z907,(R (R Z4014 u8 8) u72 72),(R (R Z7731 u64 64) u128 128),Z907⟩,⟨(R u93 Z1497 93),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6082 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z6871,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R (R Z7166 u64 64) u118 118) u128 128),(R u65 Z66 65)⟩,⟨(R Z1146 u118 118),Z4444,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1783,(R (R (R Z5394 u84 84) u103 103) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2527 49),Z6388,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,Z7489,(R Z294 u72 72)⟩,⟨(R u93 Z1299 93),Z4731,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨Z2743,(R (R Z6567 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R Z562 u76 76),Z3847,Z7635,(R Z562 u76 76)⟩,⟨Z1413,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1413,Z1413⟩,⟨Z2182,Z5958,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6795,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z962,(R (R (R Z4038 u8 8) u72 72) u124 124),(R Z7782 u118 118),Z962⟩,⟨(R u93 Z1530 93),(R (R (R Z4895 u8 8) u72 72) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6947,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R (R Z7256 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1179,Z4546,Z1179,Z1179⟩,⟨Z1821,Z5424,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3716,Z7516,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1336,(R (R Z4766 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2030,(R Z5677 u124 124),Z2030,Z2030⟩,⟨Z2806,(R Z6612 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z708 80),Z3876,Z7674,(R u80 Z708 80)⟩,⟨(R u12 Z1430 12),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u108 Z2224 108),Z5996,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2968,Z6818,Z2968,Z2968⟩⟩,⟨⟨Z996,Z4164,(R Z7833 u118 118),Z996⟩,⟨(R u29 Z1568 29),Z5159,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6168 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7003,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7091,(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z4298 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5350 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6244,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3578,Z7332,(R (R Z191 u76 76) u84 84)⟩,⟨Z1206,(R Z4624 u103 103),Z1206,Z1206⟩,⟨(R u108 Z1855 108),Z5525,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2643,Z6488,Z2643,Z2643⟩⟩,⟨⟨(R u12 Z475 12),Z3767,Z7567,(R u12 Z475 12)⟩,⟨Z1369,(R (R Z4802 u8 8) u72 72),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5776 u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2844,Z6696,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3993 u8 8) u72 72),Z7708,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6052,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3006,Z6846,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7119,(R u1 Z38 1)⟩,⟨Z1121,(R Z4340 u103 103),Z1121,Z1121⟩,⟨Z1749,(R Z5381 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z264,Z3637,(R (R Z7369 u64 64) u128 128),Z264⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4683 u124 124),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1924,(R Z5562 u103 103),Z1924,Z1924⟩,⟨(R (R Z2678 u84 84) u124 124),Z6536,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3817,Z7599,(R u15 (R u12 Z517 12) 15)⟩,⟨Z1396,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨Z2146,(R Z5821 u103 103),Z2146,Z2146⟩,⟨Z2885,Z6758,Z2885,Z2885⟩⟩,⟨⟨Z928,(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R Z7740 u64 64) u128 128),Z928⟩,⟨(R u29 Z1502 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R Z3048 u124 124),(R Z6875 u118 118),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z7203,(R u65 Z70 65)⟩,⟨Z1154,Z4463,Z1154,Z1154⟩,⟨Z1791,(R Z5401 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z6404,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3688,(R Z7496 u118 118),Z298⟩,⟨Z1315,(R (R Z4754 u8 8) u72 72),Z1315,Z1315⟩,⟨(R Z1976 u118 118),Z5619,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2751,Z6578,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z573 12),Z3855,Z7641,(R u12 Z573 12)⟩,⟨Z1418,(R (R Z4834 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2206,Z5968,Z2206,Z2206⟩,⟨Z2942,Z6802,Z2942,Z2942⟩⟩,⟨⟨Z982,(R (R Z4043 u8 8) u72 72),(R (R Z7795 u64 64) u128 128),Z982⟩,⟨(R u93 Z1534 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6953,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R Z7278 u118 118),(R u65 Z118 65)⟩,⟨Z1183,Z4556,Z1183,Z1183⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3722,(R (R Z7521 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1344,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1344,Z1344⟩,⟨Z2035,Z5693,Z2035,Z2035⟩,⟨Z2815,Z6624,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z712 80),Z3880,Z7683,(R u80 Z712 80)⟩,⟨Z1440,(R (R Z4850 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z2982,(R Z6824 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z1000,Z4183,(R (R (R Z7847 u64 64) u118 118) u128 128),Z1000⟩,⟨(R u93 Z1583 93),(R Z5317 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6184,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7098,(R u65 Z25 65)⟩,⟨Z1095,(R Z4306 u84 84),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5360 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6252,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,Z7343,(R u1 Z201 1)⟩,⟨Z1214,(R (R Z4640 u103 103) u124 124),Z1214,Z1214⟩,⟨(R u108 Z1859 108),Z5530,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2648,Z6496,Z2648,Z2648⟩⟩,⟨⟨Z492,Z3774,(R Z7573 u118 118),Z492⟩,⟨Z1381,(R (R Z4806 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2082 u72 72),Z5788,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,(R (R Z6708 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4000 u8 8) u72 72),(R Z7718 u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6062,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,(R Z6851 u118 118),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z7126,(R u1 Z42 1)⟩,⟨Z1132,Z4364,Z1132,Z1132⟩,⟨Z1759,(R Z5385 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3644,(R Z7383 u118 118),(R Z270 u8 8)⟩,⟨Z1254,Z4691,Z1254,Z1254⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z6548,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3823,Z7608,(R u12 Z522 12)⟩,⟨Z1404,(R (R Z4822 u8 8) u72 72),Z1404,Z1404⟩,⟨(R Z2158 u44 44),Z5848,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2890 u118 118) u128 128),Z6769,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4027 u8 8) u72 72),(R (R Z7747 u64 64) u128 128),(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6106,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3054,(R (R Z6883 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z7209,(R u1 Z90 1)⟩,⟨Z1167,Z4516,Z1167,Z1167⟩,⟨Z1811,(R (R Z5412 u84 84) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z6412,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3694,Z7502,(R u15 Z315 15)⟩,⟨Z1322,(R (R Z4758 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1987,Z5637,Z1987,Z1987⟩,⟨Z2757,Z6588,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3860,Z7654,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1422,(R (R Z4838 u8 8) u72 72),Z1422,Z1422⟩,⟨(R Z2212 u44 44),Z5980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,Z6807,Z2953,Z2953⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4048 u8 8) u72 72),Z7806,(R Z986 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6148,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3179 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,Z7307,(R u65 Z128 65)⟩,⟨Z1192,(R Z4580 u124 124),Z1192,Z1192⟩,⟨Z1837,(R Z5451 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,Z7528,(R u65 Z440 65)⟩,⟨Z1349,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1349,Z1349⟩,⟨Z2042,Z5719,Z2042,Z2042⟩,⟨Z2822,Z6658,Z2822,Z2822⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3884,Z7688,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4855 u8 8) u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2279 108),Z6018,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨Z1004,(R Z4254 u84 84),Z1004,Z1004⟩,⟨Z1606,(R (R Z5324 u84 84) u124 124),Z1606,Z1606⟩,⟨Z2435,Z6196,Z2435,Z2435⟩,⟨Z3255,Z7055,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z7066,(R u1 Z4 1)⟩,⟨Z1009,(R Z4273 u84 84),Z1009,Z1009⟩,⟨(R u80 Z1638 80),(R Z5330 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6212,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z149 12),Z3559,(R Z7315 u118 118),(R u12 Z149 12)⟩,⟨Z1198,Z4596,Z1198,Z1198⟩,⟨Z1848,Z5476,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3759,(R (R Z7538 u64 64) u128 128),Z459⟩,⟨Z1356,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1356,Z1356⟩,⟨(R Z2053 u8 8),(R Z5751 u124 124),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2836 u103 103),(R (R Z6672 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z3979 u8 8) u72 72),Z7697,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1472 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6030,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R Z2998 u124 124),Z6835,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R (R Z7106 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1108,Z4316,Z1108,Z1108⟩,⟨Z1723,(R (R Z5374 u84 84) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z6276 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7349,(R u65 Z232 65)⟩,⟨(R Z1224 u8 8),Z4656,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z1864 108),Z5545,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2653,(R Z6516 u118 118),Z2653,Z2653⟩⟩,⟨⟨(R Z506 u76 76),Z3800,Z7580,(R Z506 u76 76)⟩,⟨Z1389,(R (R Z4811 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u109 Z2110 109),Z5800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2862 u64 64),Z6735,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z900,(R (R Z4008 u8 8) u72 72),(R (R (R Z7726 u64 64) u118 118) u128 128),Z900⟩,⟨(R u93 Z1494 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6072,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,(R (R Z6862 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R (R Z7151 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1143 u118 118),Z4416,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1765,(R (R Z5390 u84 84) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3661,Z7395,Z291⟩,⟨(R u93 Z1287 93),Z4716,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z5589,Z1963,Z1963⟩,⟨(R Z2731 u118 118),Z6560,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3830,(R (R Z7629 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z1410,(R (R Z4827 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u108 Z2176 108),Z5875,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2902 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z943,(R (R Z4034 u8 8) u72 72),Z7770,Z943⟩,⟨(R u93 Z1527 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6122,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6921,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,Z7240,(R u1 Z101 1)⟩,⟨Z1175,(R Z4542 u124 124),Z1175,Z1175⟩,⟨(R Z1817 u103 103),(R Z5417 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6428,Z2575,Z2575⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3710,(R (R Z7511 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1330,(R (R Z4763 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1999,Z5670,Z1999,Z1999⟩,⟨Z2801,(R (R Z6600 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3873,Z7665,(R (R Z694 u13 13) u16 16)⟩,⟨(R u12 Z1427 12),(R (R Z4843 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u108 Z2218 108),Z5990,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2964,Z6814,Z2964,Z2964⟩⟩,⟨⟨Z993,Z4156,(R (R Z7814 u64 64) u128 128),Z993⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5093,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6160,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6990,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7084,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),(R Z4277 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u80 Z1649 80),(R Z5342 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z6232 u64 64) u128 128),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3569,Z7320,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1202,(R Z4612 u124 124),Z1202,Z1202⟩,⟨(R u108 Z1852 108),Z5492,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z6478,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3763,(R (R Z7556 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1360,(R (R Z4799 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2068,(R Z5764 u103 103),Z2068,Z2068⟩,⟨Z2840,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z3990 u8 8) u72 72),(R (R Z7704 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1477 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z6040,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3003,Z6840,Z3003,Z3003⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7114,Z35⟩,⟨Z1117,Z4334,Z1117,Z1117⟩,⟨Z1735,(R Z5378 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6288,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3632,Z7356,Z247⟩,⟨Z1231,Z4668,Z1231,Z1231⟩,⟨(R u109 Z1905 109),(R Z5551 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),(R (R Z6530 u64 64) u128 128),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3813,Z7585,(R Z511 u76 76)⟩,⟨Z1393,(R (R Z4815 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u109 Z2128 109),Z5812,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R Z6743 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z908,(R (R Z4015 u8 8) u72 72),(R (R Z7732 u64 64) u128 128),Z908⟩,⟨(R u93 Z1498 93),(R (R (R (R Z4880 u8 8) u72 72) u103 103) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z6084 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R (R Z7169 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1147 u118 118),Z4448,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1787,(R (R Z5395 u84 84) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2528 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3680,Z7490,(R Z295 u72 72)⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨(R Z1973 u118 118),(R Z5605 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2748,(R (R Z6568 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3848,Z7637,(R (R Z563 u76 76) u79 79)⟩,⟨Z1414,(R (R Z4831 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6797,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z979,(R (R (R Z4039 u8 8) u72 72) u124 124),Z7783,Z979⟩,⟨(R u93 Z1531 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6948,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z7264 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1180,Z4547,Z1180,Z1180⟩,⟨Z1822,(R Z5428 u124 124),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3718,(R Z7517 u118 118),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1341,(R (R Z4767 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2031,Z5678,Z2031,Z2031⟩,⟨Z2807,Z6616,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z709 80),Z3877,(R (R Z7677 u64 64) u128 128),(R u80 Z709 80)⟩,⟨Z1431,(R (R Z4847 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u108 Z2225 108),Z5998,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2970,Z6820,Z2970,Z2970⟩⟩,⟨⟨Z997,Z4167,(R (R (R Z7836 u64 64) u118 118) u128 128),Z997⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5162 u124 124),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2396 45),Z6172,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3209 u118 118),(R (R Z7015 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7094 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z4300 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6246,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3589,Z7335,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1208,(R Z4627 u103 103),Z1208,Z1208⟩,⟨Z1856,Z5526,Z1856,Z1856⟩,⟨Z2645,(R (R Z6490 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z476,Z3769,Z7569,Z476⟩,⟨Z1370,(R (R Z4803 u8 8) u72 72),Z1370,Z1370⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5783 u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R (R Z6700 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3994 u8 8) u72 72),Z7709,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3007,(R (R Z6847 u64 64) u128 128),Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7120,(R u1 Z39 1)⟩,⟨Z1122,Z4356,Z1122,Z1122⟩,⟨Z1750,(R (R Z5382 u84 84) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3639,Z7371,Z267⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4684 u124 124),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1936,(R (R Z5563 u103 103) u124 124),Z1936,Z1936⟩,⟨(R (R Z2679 u84 84) u124 124),Z6538,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3818,Z7601,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1400,(R (R Z4819 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2153,(R Z5823 u103 103),Z2153,Z2153⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4023 u8 8) u72 72),Z7742,(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3049 u124 124),(R (R (R Z6877 u64 64) u118 118) u128 128),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z7204,(R u65 Z71 65)⟩,⟨Z1155,Z4468,Z1155,Z1155⟩,⟨Z1799,(R (R Z5405 u84 84) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3689,Z7498,(R Z299 u72 72)⟩,⟨Z1316,(R (R Z4755 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1978,Z5621,Z1978,Z1978⟩,⟨Z2752,Z6580,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z579 12),Z3856,(R (R Z7642 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z2946,Z6803,Z2946,Z2946⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4044 u8 8) u72 72),(R (R Z7796 u64 64) u128 128),(R Z983 u84 84)⟩,⟨(R u93 Z1535 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6955,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R (R Z7282 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1184,(R Z4560 u103 103),Z1184,Z1184⟩,⟨Z1830,Z5439,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3724,Z7522,(R u1 Z420 1)⟩,⟨Z1345,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1345,Z1345⟩,⟨Z2036,(R Z5702 u124 124),Z2036,Z2036⟩,⟨Z2817,(R (R Z6626 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z722,Z3881,(R (R Z7684 u64 64) u128 128),Z722⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2269 108),(R Z6012 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2989,Z6825,Z2989,Z2989⟩⟩,⟨⟨Z1001,Z4184,(R (R (R Z7848 u64 64) u118 118) u128 128),Z1001⟩,⟨(R u93 Z1590 93),(R Z5318 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z6186,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7030 u64 64) u118 118) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7099,(R u65 Z26 65)⟩,⟨Z1099,(R Z4308 u84 84),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5362 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z6256,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3613,Z7344,(R Z218 u13 13)⟩,⟨Z1216,(R Z4644 u103 103),Z1216,Z1216⟩,⟨Z1860,Z5531,Z1860,Z1860⟩,⟨Z2649,Z6498,Z2649,Z2649⟩⟩,⟨⟨Z495,Z3793,Z7574,Z495⟩,⟨Z1383,(R (R Z4807 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 Z2084 45),(R Z5790 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R (R Z6712 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4002 u8 8) u72 72),Z7719,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6064,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3015,(R (R Z6855 u64 64) u128 128),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R (R Z7127 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1133,Z4368,Z1133,Z1133⟩,⟨Z1760,(R Z5386 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6362,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3645,(R (R Z7387 u64 64) u128 128),Z281⟩,⟨(R u29 Z1255 29),(R Z4700 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5571,Z1945,Z1945⟩,⟨Z2705,(R Z6550 u118 118),Z2705,Z2705⟩⟩,⟨⟨(R u15 Z530 15),Z3824,(R (R Z7611 u64 64) u128 128),(R u15 Z530 15)⟩,⟨Z1406,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1406,Z1406⟩,⟨(R Z2159 u44 44),Z5849,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2891 u128 128),Z6771,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z934,(R (R Z4029 u8 8) u72 72),Z7757,Z934⟩,⟨(R u29 Z1507 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3056,Z6890,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R (R Z7214 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1169,(R Z4523 u103 103),Z1169,Z1169⟩,⟨(R Z1812 u103 103),(R Z5413 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z316,Z3696,Z7506,Z316⟩,⟨Z1323,(R (R Z4759 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1990,Z5648,Z1990,Z1990⟩,⟨Z2787,Z6592,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3861,(R (R Z7659 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1423 12),(R (R Z4839 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2213 u44 44),Z5982,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2957,Z6809,Z2957,Z2957⟩⟩,⟨⟨Z988,Z4130,(R (R Z7807 u64 64) u128 128),Z988⟩,⟨(R u29 Z1555 29),(R Z5075 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z6150 u118 118),Z2382,Z2382⟩,⟨(R Z3180 u64 64),Z6982,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,Z7308,(R u65 Z129 65)⟩,⟨Z1193,Z4584,Z1193,Z1193⟩,⟨(R Z1839 u44 44),Z5453,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R (R Z7530 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1352,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1352,Z1352⟩,⟨Z2044,(R Z5722 u124 124),Z2044,Z2044⟩,⟨Z2828,Z6660,Z2828,Z2828⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3885,Z7689,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z4856 u8 8) u72 72) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6020,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1005,(R Z4256 u84 84),Z1005,Z1005⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5325 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6198,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3258 u128 128),Z7057,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R (R Z7067 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1042,(R Z4274 u84 84),Z1042,Z1042⟩,⟨(R u80 Z1640 80),(R Z5333 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6216 u118 118),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z157,Z3561,Z7317,Z157⟩,⟨Z1199,Z4600,Z1199,Z1199⟩,⟨(R u108 Z1849 108),(R Z5478 u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z6472,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3760,(R (R Z7545 u64 64) u128 128),(R u12 Z460 12)⟩,⟨Z1357,(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),Z1357,Z1357⟩,⟨(R Z2055 u8 8),(R Z5753 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2837 u103 103),(R Z6674 u118 118),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z3980 u8 8) u72 72),Z7699,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1473 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6032,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z6836,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7107,(R u65 Z31 65)⟩,⟨Z1111,Z4318,Z1111,Z1111⟩,⟨Z1730,(R Z5375 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2508 113),Z6280,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7350,(R u65 Z233 65)⟩,⟨(R Z1226 u8 8),Z4660,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1867,Z5547,Z1867,Z1867⟩,⟨Z2654,Z6520,Z2654,Z2654⟩⟩,⟨⟨(R Z507 u76 76),Z3806,Z7582,(R Z507 u76 76)⟩,⟨Z1390,(R (R Z4812 u8 8) u72 72),Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z5803,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2864 u64 64),Z6736,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z901,(R (R Z4009 u8 8) u72 72),Z7728,Z901⟩,⟨(R u93 Z1495 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,(R Z6869 u118 118),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R Z7158 u118 118),(R u65 Z64 65)⟩,⟨(R Z1144 u118 118),Z4426,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1770,(R (R Z5391 u84 84) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z6382 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3672,(R (R Z7396 u64 64) u128 128),Z292⟩,⟨(R u93 Z1292 93),(R Z4724 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z5591,Z1968,Z1968⟩,⟨Z2736,Z6564,Z2736,Z2736⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3842,Z7633,(R (R Z560 u76 76) u79 79)⟩,⟨Z1411,(R (R Z4828 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u108 Z2177 108),Z5954,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2907 49),Z6793,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z959,(R (R Z4036 u8 8) u72 72),(R Z7771 u118 118),Z959⟩,⟨(R u93 Z1528 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6124,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6926,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z7245,(R u1 Z102 1)⟩,⟨Z1177,(R Z4543 u124 124),Z1177,Z1177⟩,⟨Z1818,Z5419,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6430 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3713,Z7512,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1333,(R (R Z4764 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2001,Z5671,Z2001,Z2001⟩,⟨Z2803,Z6606,Z2803,Z2803⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3874,(R (R Z7666 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨Z1428,(R (R Z4844 u8 8) u72 72),Z1428,Z1428⟩,⟨(R u108 Z2220 108),Z5992,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2965,Z6815,Z2965,Z2965⟩⟩,⟨⟨Z994,(R Z4160 u103 103),(R (R Z7816 u64 64) u128 128),Z994⟩,⟨(R u29 Z1566 29),Z5118,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2393 45),Z6164,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7086,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z4280 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1654 u128 128),(R Z5345 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2476 80),Z6238,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3572,Z7330,(R (R Z189 u72 72) u76 76)⟩,⟨Z1203,Z4616,Z1203,Z1203⟩,⟨(R u108 Z1853 108),Z5512,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,Z6480,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z472 12),Z3764,(R (R (R Z7560 u64 64) u118 118) u128 128),(R u12 Z472 12)⟩,⟨Z1362,(R (R Z4800 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2070,(R Z5767 u103 103),Z2070,Z2070⟩,⟨Z2841,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z3991 u8 8) u72 72),Z7706,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2302 45),Z6046,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3004,Z6842,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3363,(R (R Z7117 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1118,Z4336,Z1118,Z1118⟩,⟨Z1736,(R (R Z5379 u84 84) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3633,(R (R Z7361 u64 64) u128 128),Z255⟩,⟨Z1236,Z4671,Z1236,Z1236⟩,⟨(R u109 Z1906 109),Z5555,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6532 u64 64) u128 128),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z512,Z3814,(R (R Z7587 u64 64) u128 128),Z512⟩,⟨Z1394,(R (R Z4816 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2133,(R Z5814 u124 124),Z2133,Z2133⟩,⟨Z2873,Z6744,Z2873,Z2873⟩⟩,⟨⟨Z926,(R (R Z4016 u8 8) u72 72),Z7733,Z926⟩,⟨(R u93 Z1499 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3046 u124 124),(R (R Z6873 u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R (R Z7171 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1148,(R Z4458 u124 124),Z1148,Z1148⟩,⟨Z1788,(R Z5399 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2529 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3682,Z7492,(R Z296 u72 72)⟩,⟨Z1307,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1307,Z1307⟩,⟨(R Z1974 u118 118),Z5611,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2749,Z6570,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z567 12),Z3850,(R Z7638 u118 118),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R (R Z4832 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6800,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z980,(R (R (R Z4040 u8 8) u72 72) u124 124),(R (R Z7786 u64 64) u128 128),Z980⟩,⟨(R u93 Z1532 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6132,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6949,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z7266,(R u65 Z116 65)⟩,⟨Z1181,Z4548,Z1181,Z1181⟩,⟨Z1824,Z5430,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z6438,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3719,Z7518,(R (R Z352 u79 79) u103 103)⟩,⟨Z1342,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1342,Z1342⟩,⟨Z2032,(R (R Z5684 u103 103) u124 124),Z2032,Z2032⟩,⟨Z2809,Z6618,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z710 80),Z3878,(R Z7678 u118 118),(R u80 Z710 80)⟩,⟨(R u12 Z1432 12),(R (R Z4848 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨Z2978,Z6821,Z2978,Z2978⟩⟩,⟨⟨Z998,Z4168,(R (R Z7841 u64 64) u128 128),Z998⟩,⟨(R u93 Z1580 93),(R Z5313 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6178,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3211,(R Z7022 u118 118),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7095,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R (R Z4302 u84 84) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5355 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),Z6248,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3591,Z7341,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1210,(R Z4628 u103 103),Z1210,Z1210⟩,⟨Z1857,Z5528,Z1857,Z1857⟩,⟨Z2646,(R (R Z6492 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z478,Z3771,Z7570,Z478⟩,⟨Z1376,(R (R Z4804 u8 8) u72 72),Z1376,Z1376⟩,⟨(R (R Z2080 u72 72) u103 103),Z5785,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2847,Z6704,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z3996 u8 8) u72 72),Z7710,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6058,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,Z6848,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7122,(R u1 Z40 1)⟩,⟨Z1124,(R Z4358 u124 124),Z1124,Z1124⟩,⟨Z1751,(R Z5383 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6354,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3641,Z7375,(R Z268 u8 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4687,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1937,Z5568,Z1937,Z1937⟩,⟨(R (R Z2680 u84 84) u124 124),Z6540,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3820,(R (R Z7604 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1401,(R (R Z4820 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2156,(R Z5833 u103 103),Z2156,Z2156⟩,⟨(R (R Z2888 u118 118) u128 128),Z6766,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4024 u8 8) u72 72),(R Z7743 u118 118),(R Z931 u84 84)⟩,⟨(R u29 Z1504 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3050 u124 124),(R (R Z6880 u64 64) u128 128),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7205,Z88⟩,⟨Z1158,Z4507,Z1158,Z1158⟩,⟨Z1800,(R Z5407 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6408,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3690,(R (R Z7500 u64 64) u128 128),Z300⟩,⟨Z1317,(R (R Z4756 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1983,Z5623,Z1983,Z1983⟩,⟨Z2754,(R Z6582 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3857,(R (R Z7651 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1420,(R (R Z4836 u8 8) u72 72),Z1420,Z1420⟩,⟨(R Z2210 u44 44),Z5976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2947,(R (R Z6805 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4046 u8 8) u72 72),(R Z7803 u118 118),(R Z984 u84 84)⟩,⟨(R u93 Z1536 93),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z6140,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R (R Z7286 u64 64) u118 118) u128 128),(R u65 Z126 65)⟩,⟨Z1186,Z4564,Z1186,Z1186⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6450,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3733,Z7525,(R u1 Z421 1)⟩,⟨Z1347,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1347,Z1347⟩,⟨Z2038,(R Z5705 u124 124),Z2038,Z2038⟩,⟨Z2818,(R (R Z6628 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z741 15),Z3882,(R (R Z7686 u64 64) u128 128),(R u15 Z741 15)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4852 u8 8) u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2270 108),Z6014,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2990,Z6826,Z2990,Z2990⟩⟩,⟨⟨Z1002,Z4187,(R (R Z7850 u64 64) u128 128),Z1002⟩,⟨(R u93 Z1592 93),(R Z5320 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6188,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,Z7047,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,Z7101,(R u65 Z27 65)⟩,⟨Z1101,(R Z4310 u84 84),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5365 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6258,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7345,(R u65 Z221 65)⟩,⟨Z1219,(R Z4648 u103 103),Z1219,Z1219⟩,⟨(R u108 Z1861 108),(R Z5539 u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2650,Z6500,Z2650,Z2650⟩⟩,⟨⟨Z502,Z3794,Z7575,Z502⟩,⟨Z1384,(R (R Z4808 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u45 Z2090 45),(R Z5792 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2856,(R Z6726 u118 118),Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4004 u8 8) u72 72),Z7720,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R (R Z7136 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1135,Z4379,Z1135,Z1135⟩,⟨Z1761,(R (R Z5387 u84 84) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6364,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3649,(R (R (R Z7391 u64 64) u118 118) u128 128),Z282⟩,⟨Z1278,Z4704,Z1278,Z1278⟩,⟨Z1948,(R Z5584 u124 124),Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z6552 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3827,(R Z7618 u118 118),(R u15 Z531 15)⟩,⟨Z1407,(R (R Z4824 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2160 u44 44),(R Z5851 u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2892 u118 118) u128 128),Z6773,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4031 u8 8) u72 72),(R (R Z7758 u64 64) u128 128),Z936⟩,⟨(R u29 Z1508 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6114,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,Z6903,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R Z7233 u118 118),(R u1 Z92 1)⟩,⟨Z1171,Z4527,Z1171,Z1171⟩,⟨(R Z1813 u103 103),(R Z5414 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3704,(R Z7507 u118 118),(R u15 Z318 15)⟩,⟨Z1327,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1327,Z1327⟩,⟨Z1993,(R Z5660 u124 124),Z1993,Z1993⟩,⟨Z2795,Z6596,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3863,Z7661,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1424,(R (R Z4840 u8 8) u72 72),Z1424,Z1424⟩,⟨(R Z2214 u44 44),Z5984,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2958,Z6810,Z2958,Z2958⟩⟩,⟨⟨Z990,Z4132,(R Z7808 u118 118),Z990⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5078 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2383 45),(R Z6152 u118 118),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z6983,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,Z7310,(R u65 Z130 65)⟩,⟨Z1195,Z4588,Z1195,Z1195⟩,⟨Z1845,Z5466,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6460,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,Z7533,(R u65 Z446 65)⟩,⟨Z1353,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1353,Z1353⟩,⟨Z2047,Z5723,Z2047,Z2047⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3886,Z7691,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6024,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z2994 u124 124),Z6831,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1006,(R Z4258 u84 84),Z1006,Z1006⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5326 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6200,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3259 u128 128),Z7059,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7082,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R Z4275 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u80 Z1644 80),(R Z5340 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6220,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R u12 Z161 12),Z3564,Z7318,(R u12 Z161 12)⟩,⟨Z1200,Z4604,Z1200,Z1200⟩,⟨Z1850,Z5479,Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R Z6474 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3761,(R Z7552 u118 118),(R u12 Z462 12)⟩,⟨Z1358,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1358,Z1358⟩,⟨(R Z2056 u8 8),Z5757,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),(R Z6676 u118 118),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z7700 u118 118),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1474 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3000,(R (R Z6838 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7108,(R u65 Z32 65)⟩,⟨Z1114,Z4332,Z1114,Z1114⟩,⟨Z1733,(R Z5376 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6284,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7351,(R u65 Z239 65)⟩,⟨(R Z1227 u8 8),(R Z4664 u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z1873 45),Z5549,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨(R Z508 u76 76),Z3810,(R Z7583 u118 118),(R Z508 u76 76)⟩,⟨Z1391,(R (R Z4813 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u109 Z2116 109),Z5805,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2865 u64 64),Z6737,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z906,(R (R Z4012 u8 8) u72 72),(R (R Z7729 u64 64) u128 128),Z906⟩,⟨(R u93 Z1496 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z6870,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z7161,(R u65 Z65 65)⟩,⟨(R Z1145 u118 118),Z4432,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1782,(R (R Z5393 u84 84) u103 103),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3675,(R (R Z7397 u64 64) u128 128),Z293⟩,⟨(R u93 Z1293 93),(R Z4728 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u118 118),(R Z5595 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2742,(R (R Z6566 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3843,Z7634,(R (R Z561 u76 76) u79 79)⟩,⟨Z1412,(R (R Z4829 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u108 Z2178 108),Z5956,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2921 113),Z6794,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z960,(R (R (R Z4037 u8 8) u72 72) u124 124),(R (R Z7775 u64 64) u128 128),Z960⟩,⟨(R u93 Z1529 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,(R (R Z6931 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R (R Z7247 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1178,(R Z4544 u124 124),Z1178,Z1178⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6432 u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3715,Z7513,(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R (R (R Z4765 u8 8) u72 72) u124 124),Z1335,Z1335⟩,⟨Z2003,(R Z5672 u103 103),Z2003,Z2003⟩,⟨Z2804,Z6608,Z2804,Z2804⟩⟩,⟨⟨(R Z696 u13 13),Z3875,(R Z7673 u118 118),(R Z696 u13 13)⟩,⟨(R u12 Z1429 12),(R (R Z4845 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 Z2223 108),Z5994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2967,(R (R Z6817 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨Z995,Z4163,(R (R Z7817 u64 64) u128 128),Z995⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5129,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2394 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3207 u128 128),(R (R Z7000 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z7089,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4297 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1659,(R (R Z5349 u84 84) u124 124),Z1659,Z1659⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6242,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3575,(R (R Z7331 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1205,Z4620,Z1205,Z1205⟩,⟨Z1854,(R Z5524 u103 103),Z1854,Z1854⟩,⟨Z2628,Z6484,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z473 12),Z3765,(R (R Z7565 u64 64) u128 128),(R u12 Z473 12)⟩,⟨Z1368,(R (R Z4801 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2073,Z5775,Z2073,Z2073⟩,⟨Z2843,Z6692,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3992 u8 8) u72 72),(R Z7707 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6050,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3005,(R Z6843 u118 118),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z7118,(R u1 Z37 1)⟩,⟨Z1119,(R Z4338 u103 103),Z1119,Z1119⟩,⟨Z1737,(R Z5380 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3635,Z7368,Z256⟩,⟨Z1242,Z4672,Z1242,Z1242⟩,⟨(R Z1920 u103 103),(R Z5556 u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),Z6534,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3816,(R (R Z7596 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1395,(R (R Z4817 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2136,(R Z5819 u103 103),Z2136,Z2136⟩,⟨Z2876,(R (R Z6747 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z927,(R (R (R Z4018 u8 8) u72 72) u103 103),Z7735,Z927⟩,⟨(R u29 Z1501 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u124 124),(R Z6874 u118 118),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R (R Z7187 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1149,(R Z4460 u124 124),Z1149,Z1149⟩,⟨Z1789,(R (R Z5400 u84 84) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6402,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3684,Z7495,(R Z297 u72 72)⟩,⟨Z1309,(R (R Z4753 u8 8) u72 72),Z1309,Z1309⟩,⟨(R Z1975 u118 118),(R Z5614 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z568 12),Z3854,Z7639,(R u12 Z568 12)⟩,⟨Z1417,(R (R Z4833 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2203,Z5964,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z6801 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z981,(R (R Z4042 u8 8) u72 72),(R (R (R Z7790 u64 64) u118 118) u128 128),Z981⟩,⟨(R u93 Z1533 93),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6950,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R (R Z7271 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1182,Z4551,Z1182,Z1182⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3721,Z7519,Z406⟩,⟨Z1343,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1343,Z1343⟩,⟨Z2033,Z5692,Z2033,Z2033⟩,⟨Z2810,Z6620,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z711 80),Z3879,(R (R (R Z7681 u64 64) u118 118) u128 128),(R u80 Z711 80)⟩,⟨(R u12 Z1433 12),(R (R Z4849 u8 8) u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨Z2979,Z6823,Z2979,Z2979⟩⟩,⟨⟨Z999,(R Z4180 u124 124),(R (R Z7842 u64 64) u128 128),Z999⟩,⟨(R u93 Z1581 93),(R Z5316 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6182,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3233 u64 64),Z7025,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7096,(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4304 u84 84) u124 124),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),Z6250,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R (R Z7342 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1212,(R Z4633 u103 103),Z1212,Z1212⟩,⟨(R u108 Z1858 108),(R Z5529 u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨Z491,Z3773,Z7572,Z491⟩,⟨Z1380,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1380,Z1380⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5787 u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2850,(R (R Z6706 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3998 u8 8) u72 72),(R (R Z7711 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6060,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6850,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7124,(R u1 Z41 1)⟩,⟨Z1127,Z4362,Z1127,Z1127⟩,⟨Z1755,(R Z5384 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3642,(R (R Z7376 u64 64) u128 128),(R Z269 u8 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4688,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1940,(R Z5569 u124 124),Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z521 12),Z3821,Z7606,(R u12 Z521 12)⟩,⟨Z1402,(R (R Z4821 u8 8) u72 72),Z1402,Z1402⟩,⟨(R Z2157 u44 44),(R Z5847 u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2889 u118 118),Z6768,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4025 u8 8) u72 72),Z7746,(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,(R (R Z6882 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7206,(R u1 Z89 1)⟩,⟨Z1160,Z4515,Z1160,Z1160⟩,⟨Z1801,(R (R Z5409 u84 84) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2551 113),Z6410,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3691,Z7501,(R u15 Z314 15)⟩,⟨Z1321,(R (R Z4757 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1984,(R Z5635 u124 124),Z1984,Z1984⟩,⟨Z2755,(R Z6584 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3858,Z7652,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1421 12),(R (R Z4837 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2211 u44 44),Z5978,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,Z6806,Z2952,Z2952⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4047 u8 8) u72 72),Z7804,(R Z985 u84 84)⟩,⟨Z1553,(R (R (R Z4902 u8 8) u72 72) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z6971,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R (R Z7291 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1187,Z4576,Z1187,Z1187⟩,⟨Z1834,Z5445,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7527,(R u65 Z434 65)⟩,⟨Z1348,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1348,Z1348⟩,⟨Z2041,(R Z5706 u124 124),Z2041,Z2041⟩,⟨Z2820,(R Z6656 u118 118),Z2820,Z2820⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3883,(R (R Z7687 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4853 u8 8) u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2273 108),Z6016,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2991,(R (R Z6828 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z1003,(R Z4253 u84 84),(R (R Z7852 u64 64) u128 128),Z1003⟩,⟨(R u93 Z1594 93),(R Z5323 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6192,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3254,Z7050,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,Z7103,(R u65 Z28 65)⟩,⟨Z1105,(R Z4311 u84 84),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5370 u84 84) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6264,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,Z7347,(R u65 Z226 65)⟩,⟨(R Z1222 u8 8),Z4651,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z1862 108),(R Z5543 u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2651,Z6510,Z2651,Z2651⟩⟩,⟨⟨Z503,Z3795,(R (R Z7577 u64 64) u128 128),Z503⟩,⟨Z1385,(R (R Z4809 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u45 Z2095 45),(R (R Z5793 u103 103) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2859,(R (R Z6730 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z883,(R (R Z4006 u8 8) u72 72),(R (R Z7722 u64 64) u128 128),Z883⟩,⟨(R u93 Z1492 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,(R Z6858 u118 118),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R (R Z7144 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1138,Z4388,Z1138,Z1138⟩,⟨Z1762,(R Z5388 u84 84),Z1762,Z1762⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩,⟨⟨Z283,Z3651,Z7393,Z283⟩,⟨(R u93 Z1281 93),(R Z4709 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R Z5585 u124 124),Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z3828,(R (R Z7622 u64 64) u128 128),Z554⟩,⟨Z1408,(R (R Z4825 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2162 u44 44),Z5852,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6774 u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z941,(R (R Z4032 u8 8) u72 72),(R (R (R Z7762 u64 64) u118 118) u128 128),Z941⟩,⟨(R u29 Z1509 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3067,Z6905,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7235,(R u1 Z99 1)⟩,⟨Z1172,Z4531,Z1172,Z1172⟩,⟨(R Z1814 u103 103),(R (R Z5415 u84 84) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3707,Z7508,(R u15 Z320 15)⟩,⟨Z1328,(R (R Z4761 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1996,(R Z5664 u103 103),Z1996,Z1996⟩,⟨Z2796,(R (R Z6598 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R Z7662 u118 118),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1425 12),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨Z2959,Z6812,Z2959,Z2959⟩⟩,⟨⟨Z991,Z4147,(R (R (R Z7811 u64 64) u118 118) u128 128),Z991⟩,⟨(R u29 Z1557 29),(R Z5081 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2384 45),Z6154,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3182 u64 64),Z6984,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3547,Z7311,Z139⟩,⟨Z1196,(R Z4589 u103 103),Z1196,Z1196⟩,⟨(R u108 Z1846 108),(R Z5473 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R Z7534 u118 118),(R u65 Z447 65)⟩,⟨Z1354,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1354,Z1354⟩,⟨Z2051,(R (R Z5729 u103 103) u124 124),Z2051,Z2051⟩,⟨(R Z2834 u103 103),Z6668,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3938,(R Z7692 u118 118),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1469 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z6026 u64 64) u128 128),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z1007,(R Z4266 u84 84),Z1007,Z1007⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5328 u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6202,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3260 u128 128),Z7062,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
