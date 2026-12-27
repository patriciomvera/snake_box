import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s29427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 10551816850382935736334) (lf 8264925050528321617936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 6051207674188580175886) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 1144021517400522768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 385067) (lf 8265006119719660945432) (lf 385067) (lf 385067)) (node (lf 44535388921869) (lf 882790748645785614) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317119488048) (lf 135249997512726) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1187857) (lf 1008893184392585246) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 9371909845535072895004) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 130854232637496) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230220957885309074) (lf 13423370312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 7822338317239982850094) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 8781388847497343172622) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 900803493190197272) (lf 13490069641) (lf 13490069641)) (node (lf 61026184060943) (lf 9371954879332323426328) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 1130537656821645332) (lf 121509793800333) (lf 121509793800333)) (node (lf 134705544077493) (lf 8560181045397803286550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697059469) (lf 819754092724666420) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 140749300785200) (lf 15101255893) (lf 15101255893)) (node (lf 17248821441) (lf 17181491270) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171548823) (lf 14362001443) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 9371765743541136310324) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 7231952413996934955016) (lf 6376054815) (lf 6376054815)) (node (lf 3178809) (lf 1062963874422718532) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 11745419399) (lf 5829873772398985314328) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 123159530176596) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908937) (lf 108861583835156) (lf 1908937) (lf 1908937))) (node (node (lf 5167620109) (lf 783715955829489692) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651726) (lf 7084360458003596869660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 16845766704) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 101166076067876) (lf 16577650871) (lf 16577650871))) (node (node (lf 82814444134824463330082835) (lf 1144013269854871604) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 7822338308443889827870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1646745) (lf 1130531063107223622) (lf 1646745) (lf 1646745)) (node (lf 3178761) (lf 17181818990) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 1144031964036055126) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 1153030365385375752) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 8781695123058330501190) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 878288798419763216) (lf 4765048839) (lf 4765048839)) (node (lf 12416589989) (lf 7527055291976643887128) (lf 12416589989) (lf 12416589989)) (node (lf 14027399365) (lf 1071941932593037320) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 8560226080294565445652) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603766799) (lf 810737553727979550) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 109961632350236) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 15972810779) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 17181229094) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840614172431630340) (lf 1144014369366499382) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639157) (lf 7896017207143898185774) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 6789068426640514777096) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 1062950678940811312) (lf 3375389) (lf 3375389))) (node (node (lf 221203) (lf 85771570872336) (lf 221203) (lf 221203)) (node (lf 175926223028280) (lf 112162400469046) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 140753462198382) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 7379508356586416799760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 101164599672846) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 711652308504789016) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 7896107267041817853976) (lf 11745452171) (lf 11745452171)) (node (lf 12248998395249496195084) (lf 1071941932995690510) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880275) (lf 1153011674626949142) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 810743601377476654) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 891803996086911014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884494345342271550) (lf 114362363281476) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 30238650343447) (lf 954875282128011340) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371210584090) (lf 116559910174766) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 1062963873617412152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3162487) (lf 2483101701) (lf 2483101701)) (node (lf 6778429477) (lf 8265042144118633463824) (lf 6778429477) (lf 6778429477)) (node (lf 12027736542807803314182) (lf 139651399532616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 1153022669206519822) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 7379409283991684235292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 738675561106538518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975162455) (lf 8560226081394077073430) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 97316510998665) (lf 900818886352986164) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424767508503) (lf 8264961087021922041886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843415) (lf 1130512371275055172) (lf 1843415) (lf 1843415)) (node (lf 3195139) (lf 134154378182736) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 7896071253637961613364) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1153022668803866632) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 8781695121958818873412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 85772107743256) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 130851816718356) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 864780749122306076) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 8264952078723155656732) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 13154607172) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372058511608756486326) (lf 127554355527716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 900819985864613942) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 117658348077086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 140750777180230) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 6789194542823244169252) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 5756068777307456864272) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 9371900851529957670964) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 9076734907762302648328) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 1153052359779008582) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 6715425574329711493144) (lf 15637717129) (lf 15637717129)) (node (lf 13490495625) (lf 792718755963994124) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712696983726) (lf 8781695095570539806740) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387275) (lf 878307491057238046) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 7822338307344378200092) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 16509747227) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886969) (lf 114361021104176) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670547) (lf 12886237248) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 7527091332868290822190) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 8559955857719852957704) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 1153029268558086192) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 6715326490739862650896) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 9371864823832450269238) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 107761535320076) (lf 1990819) (lf 1990819)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 7527091316375616405520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 15838855182) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 810737553325326360) (lf 13490004103) (lf 13490004103)) (node (lf 2885984269) (lf 116558433779736) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323595) (lf 16845537300) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852564533) (lf 7305739397988488773654) (lf 7852564533) (lf 7852564533))) (node (node (lf 44531361882121) (lf 11677491246) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 9371729702649489375262) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 882802294390292528) (lf 14430134423) (lf 14430134423)) (node (lf 9445881521099734106334) (lf 135253084520516) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47830836371475) (lf 963882483530252364) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 7896161322331974303790) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 1153052358839484472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 9371864802941729341456) (lf 15369281669) (lf 15369281669)) (node (lf 1035937878814244998) (lf 117661435084876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 82473304375316) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 963877532842246168) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 9371657643955939688476) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 936833944711200790) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 1062977065475440662) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 792713258540826760) (lf 12080144436) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239497) (lf 1130531062973005892) (lf 15101239497) (lf 15101239497)) (node (lf 3318163) (lf 130857453863016) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446814) (lf 1062957273326321672) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3375425) (lf 1153052359644790852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 11208532105) (lf 6420178589958019465240) (lf 11208532105) (lf 11208532105)) (node (lf 13490512069) (lf 10402988040) (lf 13490512069) (lf 13490512069)) (node (lf 130307833233612) (lf 7674674278363839266836) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 702640716170477700) (lf 10940022812) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477615) (lf 7822239228152575868956) (lf 4362477615) (lf 4362477615)) (node (lf 114912656949392) (lf 16845946950) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001705) (lf 17181212708) (lf 17249001705) (lf 17249001705))) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 8265096195010743402526) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 138004548878440) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 7305793448880598712356) (lf 3408145) (lf 3408145))) (node (node (lf 10268893321) (lf 7379382255796850196496) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 7527136373262611120182) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 9076842994153359736840) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 8781695128555888640080) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 8264952076524132401176) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 1044920335097200652) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 91269531746326) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 116558702215196) (lf 16308936883) (lf 16308936883)) (node (lf 14295916741) (lf 2097307) (lf 14295916741) (lf 14295916741)) (node (lf 2089211) (lf 134152230699056) (lf 2089211) (lf 2089211))) (node (node (lf 117108525703317) (lf 963875884313002048) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 7379562416274619760686) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 7231799291609604079624) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 1062963873080541232) (lf 3440927) (lf 3440927))) (node (node (lf 1279072873654468620) (lf 8264852992934283558928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197695665) (lf 139650191573046) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 135249326424076) (lf 7047258181) (lf 7047258181)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 9371765723749927010320) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 9371909865326282195008) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 6789140487533087719438) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 878301993096364056) (lf 10268778629) (lf 10268778629)) (node (lf 164929965686796) (lf 8265096191712208519192) (lf 164929965686796) (lf 164929965686796)) (node (lf 130306155323589) (lf 891797948303196180) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662517) (lf 7674728322658879438870) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605750796) (lf 1008913530592428078) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424759956) (lf 98966650126366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 129754183630875) (lf 135804116164759) (lf 135804116164759)) (node (lf 9408965512754617893054) (lf 15839313990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421443301523) (lf 1144026466477916236) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 9371954891426951331886) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 7305703361494888349704) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 8781541999571487998020) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 139647641436176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 8265096220299510841420) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 91269397528596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957195) (lf 1144021517937393688) (lf 1140957195) (lf 1140957195)) (node (lf 131403384938639) (lf 7895990175650529263644) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 16845668388) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 1153052356557783062) (lf 17114783975) (lf 17114783975))) (node (node (lf 936845489248256136) (lf 1008905283517022260) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107859607) (lf 7822320294045380313118) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745049) (lf 140750642962500) (lf 1745049) (lf 1745049)) (node (lf 3449251) (lf 16376496244) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900690) (lf 1144030864524427348) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523358271) (lf 7896125296833490157620) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 7674737322161552801800) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 8781587036667273412678) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 2617368583) (lf 2617368583)) (node (lf 15637815463) (lf 86871619387416) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035271) (lf 891797947497889800) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 1008895937198424092) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 401425) (lf 105563585773596) (lf 401425) (lf 401425)) (node (lf 14430150867) (lf 16846225512) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 108862791794726) (lf 16577798329) (lf 16577798329))) (node (node (lf 46731190542357) (lf 963870386754863158) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271937314840) (lf 9371954882630858309662) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810635) (lf 76974940848136) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 1153030367264423972) (lf 3277077) (lf 3277077))) (node (node (lf 12416393353) (lf 5829873768000938803216) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 109963377180726) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1153052355618258952) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 1099008065410072656) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 963859940119330832) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 8264961083723387158552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758980235) (lf 10403037198) (lf 13758980235) (lf 13758980235)) (node (lf 7047094321) (lf 114359276273686) (lf 7047094321) (lf 7047094321))) (node (node (lf 783705509597364358) (lf 954849988058832926) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 7896161312436369653788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 1130504672546062372) (lf 14295802005) (lf 14295802005)) (node (lf 25502318684) (lf 108863999754296) (lf 25502318684) (lf 25502318684))) (node (node (lf 117110136348821) (lf 918844288233209928) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 109962840309806) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 1062931984558505992) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 140753327489072) (lf 3195173) (lf 3195173))) (node (node (lf 990895282651873428) (lf 7379481334988652527632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 8265105215404137693238) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1062977064804352012) (lf 6778560549) (lf 6778560549)) (lf 3490139))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 9371729694952907980816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 7822338327135587500096) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 734172511369134104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 352267) (lf 9371810764144247308312) (lf 352267) (lf 352267)) (node (lf 44535388872717) (lf 891797947900542990) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 17181098006) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 9371954881531346681884) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1130537657895387172) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640382) (lf 135252279214136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230218758660702340) (lf 954873083104755784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 7896125293534955274286) (lf 516139) (lf 516139)) (node (lf 761933) (lf 107761266884616) (lf 761933) (lf 761933)) (node (lf 3211559) (lf 7674737348549831868472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7527172381168909221904) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 9002749776382260445198) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490135177) (lf 900827138058944536) (lf 13490135177) (lf 13490135177)) (node (lf 61026049777679) (lf 6420178592157042720796) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 10066550806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1103514964915290292) (lf 1062958373777489942) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 97316511015049) (lf 864790095440904244) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772796967) (lf 7527091324072197799966) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150857) (lf 891813891691561016) (lf 14430150857) (lf 14430150857)) (node (lf 141304291655872) (lf 127557308317776) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 7527136372163099492404) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 7305739390291907379208) (lf 8523603999) (lf 8523603999)) (node (lf 3277113) (lf 8781587035567761784900) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 6715317487938654404632) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 114359142055956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959783715618958) (lf 7379508363183486566428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223377) (lf 12349300792) (lf 6510223377) (lf 6510223377)) (node (lf 140204310421687) (lf 107763145932836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10134659219) (lf 1144021519816441908) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7896125284738862252062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008923978503880856) (lf 1071965573368102982) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3211529) (lf 135256305746036) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1144031966183538774) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 8560226073697495678984) (lf 15101305041) (lf 15101305041)) (node (lf 3293509) (lf 9076843028238220197958) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 9597689991) (lf 9597689991)) (node (lf 11879620745) (lf 95667712540696) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 698136016963354636) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485231) (lf 1062963871201493012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 810734798842003486) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460881) (lf 7896107269240841109532) (lf 12953460881) (lf 12953460881)) (node (lf 16309182611) (lf 16846274670) (lf 16309182611) (lf 16309182611)) (node (lf 2007273) (lf 101166881374256) (lf 2007273) (lf 2007273))) (node (node (lf 86321931657363) (lf 1144021519950659638) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 8264952088618760306734) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 7305793455477668479024) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 7822122127965194256400) (lf 1286299) (lf 1286299)) (node (lf 175926223028272) (lf 7822338321638029361206) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 98965710602256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 878288798956634136) (lf 9731907719) (lf 9731907719)) (node (lf 15772016811) (lf 9371846792941266337816) (lf 15772016811) (lf 15772016811)) (node (lf 12249052438445024641036) (lf 1130534357884059662) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 6789194535126662774806) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 819750800632234030) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716797751741530132) (lf 95668115193886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419007622332438) (lf 936839992360697894) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358953199) (lf 127556503011396) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47830836387863) (lf 954875276826345539) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 15838806024) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 1153035866164822072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3211639) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 112159850332176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1153030365788028942) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 7526983236581629083676) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 792718756635082774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975031351) (lf 1062963871335710742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697043081) (lf 918833290969448500) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 9371765731446508404766) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255833) (lf 936856485035114564) (lf 15101255833) (lf 15101255833)) (node (lf 3219847) (lf 135253889826896) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 7305793433487435923464) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 9076843027138708570180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9371909876321398472788) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 878307490923020316) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 9371756723147742019612) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 16845930564) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001717) (lf 15839035428) (lf 17249001717) (lf 17249001717))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1044949473161969744) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 1153018272636338212) (lf 3326217) (lf 3326217))) (node (node (lf 1261038683667218440) (lf 6641512492847125954576) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575583) (lf 8265105214304626065460) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1153035862943596552) (lf 843877) (lf 843877)) (node (lf 3227975) (lf 1153055658313941062) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134610055) (lf 900809545336029200) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 7084360455804573614104) (lf 12416589961) (lf 12416589961)) (node (lf 128106595131529) (lf 882790748511567884) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877742) (lf 140753327259668) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365063) (lf 900806791725080606) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717969971) (lf 7896125283639350624284) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879364) (lf 16510050422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105529) (lf 127555160834096) (lf 2105529) (lf 2105529))) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515703) (lf 100067235512366) (lf 1515703) (lf 1515703)) (node (lf 1728667) (lf 9002677715489687502856) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 8560181059691454447664) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7526983229984559317008) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 116560447045686) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 108861046964236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 100065222246416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 810731500307120152) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288637453) (lf 117657945423896) (lf 3288637453) (lf 3288637453)) (node (lf 114912724082829) (lf 1130493676355878932) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 44533509398541) (lf 1008901980485435427) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322458773) (lf 6715425577628246376478) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 891809493645049904) (lf 14967038151) (lf 14967038151)) (node (lf 9445881521099734106302) (lf 17181474884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47830836371463) (lf 1008918477656555596) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 17180983304) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 7674737355146901635140) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 116557896908816) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 7674521155976508391444) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 6641611578635998052380) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 1044920335768289302) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 8781695096670051434518) (lf 17114783987) (lf 17114783987))) (node (node (lf 936828446616682632) (lf 954862087988478004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 9371810767442782191646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843413) (lf 138004548583492) (lf 1843413) (lf 1843413)) (node (lf 3326211) (lf 135255500439656) (lf 3326211) (lf 3326211))) (node (node (lf 118209782145159) (lf 963886874261880899) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 7896107282434980642868) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 8781532959386884407304) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1153056757691367492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 123158389325859) (lf 2617319431) (lf 2617319431)) (node (lf 15637733541) (lf 6641539518842936737816) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 16845438984) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906717900) (lf 1153022669609173012) (lf 15906717900) (lf 15906717900))) (node (node (lf 7526974222789667537028) (lf 10469531676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 8264961085922410414108) (lf 3288719377) (lf 3288719377)) (node (lf 123159329734800) (lf 13959913552) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105591) (lf 96768163708966) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 9371900839435329765406) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 1071984265065775208) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3457297) (lf 8560172045895129923620) (lf 3457297) (lf 3457297))) (node (node (lf 12416393367) (lf 83572547584016) (lf 12416393367) (lf 12416393367)) (node (lf 17114325175) (lf 105565330604086) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1153049057083326472) (lf 1925349) (lf 1925349)) (node (lf 3375433) (lf 9076843033735778336848) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (node (lf 828759099600830600) (lf 7084369463003828371480) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15638012041) (lf 1071941932861472780) (lf 15638012041) (lf 15638012041)) (node (lf 7449944145) (lf 96767089967126) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 117658213859356) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 2097403) (lf 14295916693) (lf 14295916693)) (node (lf 2056435) (lf 135251742343216) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190661) (lf 1008911880586788928) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 105564793733166) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 7305586267904576503816) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 1062977067220271152) (lf 3473695) (lf 3473695))) (node (node (lf 103914386137229) (lf 9371657637358869921808) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 7896161326730020814902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149)) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 9371954901322555981888) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7231862345302922264590) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 864780748853870616) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 9371900836136794882072) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 936833944576983060) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547861) (lf 8560172038198548529174) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035389090457605750792) (lf 1144009973803499566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002839869819446395028) (lf 7896017198347805163550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1071953478740197424) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067233) (lf 130855172161606) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615582834835) (lf 1144026463994478659) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 7084369478396991160372) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 8560081958509419560968) (lf 8523620447) (lf 8523620447)) (node (lf 3424565) (lf 9076689904751377694788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8265096187314162008080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 9371900864724097204300) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 96766955749396) (lf 1908967) (lf 1908967))) (node (node (lf 1946296333) (lf 734173611149213724) (lf 1946296333) (lf 1946296333)) (node (lf 7010555477762724118670) (lf 8264925057125391384604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 11141341222) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 1153055655092715542) (lf 17114783959) (lf 17114783959))) (node (node (lf 936845489248239752) (lf 1008905279020490804) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843401) (lf 936857584546742342) (lf 1843401) (lf 1843401)) (node (lf 3482023) (lf 16510713974) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 1144030862041055299) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 8560181037701221892104) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 9076734941847163109446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 734172510832263184) (lf 4764852231) (lf 4764852231)) (node (lf 12416508041) (lf 8264852997332330070040) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 1130512367248523272) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735147) (lf 7674737328758622568468) (lf 8523735147) (lf 8523735147))) (node (node (lf 918820095555379332) (lf 1144000075715338268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4362477585) (lf 7822284264148849655836) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 1933339) (lf 16309199059) (lf 16309199059)) (node (lf 2023609) (lf 15839051814) (lf 2023609) (lf 2023609))) (node (node (lf 46732801155093) (lf 963877534855512118) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 6715425586424339398702) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 78074452492296) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 1062977066414964772) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 6420169578360718196752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1153056753664835592) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 140753327751248) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 963849490866397200) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432230536) (lf 105563317338136) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1053954476615417994) (lf 16845488142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317522337840) (lf 127553416003606) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 783713206245908618) (lf 963857187447791646) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 8265096193911231774748) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 882795697320525860) (lf 16443416725) (lf 16443416725)) (node (lf 3113052) (lf 114361557975096) (lf 3113052) (lf 3113052))) (node (node (lf 117110136283269) (lf 13422362659) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581241) (lf 7896107279136445759534) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 1153003977105915912) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 1153052358302613552) (lf 3260709) (lf 3260709))) (node (node (lf 990895282651873420) (lf 7527055287578597376016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 9371909859828724056118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 81373390077966) (lf 15906709733) (lf 15906709733)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 6715425569931664982032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 702645109250031640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 876587) (lf 109961363914776) (lf 876587) (lf 876587)) (node (lf 12249052440094493458500) (lf 936833944174329870) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7852679219) (lf 6493992586751244533782) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854093) (lf 1144001175226966046) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 6641611579735509680158) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 792724804284579878) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563509310) (lf 17181376568) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822230220957885309060) (lf 13690830915) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516123) (lf 8265060175009817395246) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 8560181064089500958776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 109960827043856) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 117661166649416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 8781442890692871716878) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 918817891968114712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91276186993368266130636814) (lf 6715326497336932417564) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 10403102742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 8781541974282720559126) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 864790088998453300) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 1130537659237564472) (lf 1761493) (lf 1761493)) (node (lf 3162371) (lf 15839395920) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 105565196386356) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 7674674271766769500168) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 9076734940747651481668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 12282290311) (lf 7084252369413516525592) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 819744752848519196) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 16845832248) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140204310323383) (lf 108862657576996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013707411) (lf 864791188510081078) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9371864810638310735902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 1098987171132375110) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 17181868148) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301653) (lf 1144037461594194016) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 1062963870396186632) (lf 17248821469) (lf 17248821469)) (node (lf 3342661) (lf 1153049061244076102) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 15637815461) (lf 8264925054926368129048) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 10403020812) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452463) (lf 8781587009179482718228) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961448974183116652550) (lf 819741998096760862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105564995960976) (lf 9371846795140289593372) (lf 105564995960976) (lf 105564995960976)) (node (lf 8929188018558074372242) (lf 16375513115) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007225) (lf 107763951239216) (lf 2007225) (lf 2007225))) (node (node (lf 99516071190675) (lf 900827140743299136) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 9371756733043346669614) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 7305577260705321746440) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 8560172052492199690288) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 9371648630159615164432) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 7896125297933001785398) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 96766418878476) (lf 1925315) (lf 1925315)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 7822230214356251344912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 783715955561054232) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053937981793255562) (lf 112160387203096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052440094493409292) (lf 9932333076) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9224480056519836713138) (lf 1062946279149404182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 918829986596020270) (lf 44533509398543) (lf 44533509398543)) (node (lf 99517816152213) (lf 7895990176750040891422) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 1044926383417786406) (lf 14430134471) (lf 14430134471)) (node (lf 141304358887647) (lf 15839297604) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47832447000599) (lf 954875284275494988) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 130851011411976) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 1153049060304551992) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 7822338300747308433424) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 9371954905720602493000) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 1062977064938569742) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221931) (lf 86871887822876) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 882790749182656534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13798732086116386390102) (lf 8781587010278994346006) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 114910844559501) (lf 918833285130903604) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 7527136360068471586846) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761481) (lf 1130517868833275972) (lf 1761481) (lf 1761481)) (node (lf 3227907) (lf 17181573200) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 9371810779537410097204) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 7674728314962298044424) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 1153049061109858372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 8264843990133075312664) (lf 11879637157) (lf 11879637157)) (node (lf 12101424440460528091144) (lf 9371954912317672259668) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 130307833233612) (lf 135249863294996) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112710479126669) (lf 900827138327379996) (lf 112710479126669) (lf 112710479126669)) (node (lf 401455) (lf 7527091322972686172188) (lf 401455) (lf 401455)) (node (lf 123709085524113) (lf 13288128539) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896681) (lf 134151425392676) (lf 16577896681) (lf 16577896681))) (node (node (lf 7748434236364146507923) (lf 918834390481076278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 1130531063778312272) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 6715299469142098378768) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 9371909858729212428340) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 1062977064535916552) (lf 843843) (lf 843843)) (node (lf 3260743) (lf 1153056757825585222) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 900827137522073616) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 98966247473176) (lf 15637881009) (lf 15637881009)) (node (lf 15638077641) (lf 891797947766325260) (lf 15638077641) (lf 15638077641)) (node (lf 139654017663150) (lf 1153055654958497812) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 96216999387271) (lf 918821190502998046) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 16846340214) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1908921) (lf 15839133744) (lf 1908921) (lf 1908921))) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 7822239238048180518958) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 1153002877594271752) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 1062958375522320432) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 86871082516496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197728441) (lf 117659958689846) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 7822239221555506102288) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 135249460641806) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 819744752580083736) (lf 9731907717) (lf 9731907717)) (node (lf 164929965735972) (lf 123155503644696) (lf 164929965735972) (lf 164929965735972)) (node (lf 112713566560397) (lf 1130504671472320532) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724904574675183108148) (lf 1153022669743390742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44533509398537) (lf 1008901984982138926) (lf 44533509398537) (lf 44533509398537)) (node (lf 6936804533563976614036) (lf 7379508364282998194206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650887) (lf 936845489918836784) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099733975230) (lf 114362497499206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832447049751) (lf 1008918473160097859) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 9371900848231422787630) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 1153011673687425032) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359023) (lf 8560181070686570725444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 117657408552976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1153003977911222292) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 1144003925751349272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 7527055294175667142684) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 1071941933532561430) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 1153049058022850582) (lf 16577880279) (lf 16577880279))) (node (node (lf 7674638247921714299016) (lf 963869287243235380) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855638) (lf 7527172388865490616350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101239449) (lf 1071964473856475204) (lf 15101239449) (lf 15101239449)) (node (lf 3350935) (lf 17181769832) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 1008922871206674499) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 9371846808334429126708) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 9076680864566774104072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 8560226107782356140102) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 734170311808974864) (lf 4764803079) (lf 4764803079)) (node (lf 12416589991) (lf 6715326495137909162008) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 7305793440084505690132) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 918813498284261508) (lf 13087506460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477585) (lf 9371765730346996776988) (lf 4362477585) (lf 4362477585)) (node (lf 123159329702032) (lf 16846028880) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001657) (lf 101166210285606) (lf 17249001657) (lf 17249001657))) (node (node (lf 46732801122323) (lf 954863187500105782) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405158271937331252) (lf 8265105202209998159902) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 1108013062084804712) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 1153029267752779812) (lf 3490065) (lf 3490065))) (node (node (lf 10268876937) (lf 7822104113566684741648) (lf 10268876937) (lf 10268876937)) (node (lf 12819226783) (lf 7822284278442500816950) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1071986462813962248) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 1153049061915164752) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 7379517368183718068248) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560226109437932765320) (lf 698139315632504846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944113) (lf 101165136543766) (lf 7449944113) (lf 7449944113))) (node (node (lf 6420178585566483398790) (lf 13087522846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 123155772080156) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 792723704772952100) (lf 14832803989) (lf 14832803989)) (node (lf 2056427) (lf 17181311024) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 8265006131814288850990) (lf 1515701) (lf 1515701)) (node (lf 6510321749) (lf 7674521149379438624776) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 1071986465498316848) (lf 3490079) (lf 3490079))) (node (node (lf 846763051944411276) (lf 6641611572038928285712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 8265096208204882935862) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 1062950676524892172) (lf 7852564549) (lf 7852564549)) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 105562780467216) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 878307490654584856) (lf 10268844169) (lf 10268844169)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1044920335634071572) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547829) (lf 1062957274265845782) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724190736521) (lf 1144021519413788718) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 8264952079822667284510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1098975073886666779) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067201) (lf 134153707094086) (lf 17249067201) (lf 17249067201))) (node (node (lf 87421443301511) (lf 14227767363) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1062946278209880072) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 1153030369411907652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 9371900831738748370960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 9371909871923351961676) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 101165002326036) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167521805) (lf 711654507528044572) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715651750) (lf 9371729701549977747484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 16845684774) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 91270471270436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 1008913530995081268) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8265042151815214858270) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101141145) (lf 1130517868967493702) (lf 15101141145) (lf 15101141145)) (node (lf 3514795) (lf 2097388) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 1144030866671910996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 9371864822732938641460) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802128) (lf 1062958372837965832) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 734173610343907344) (lf 2617434119) (lf 2617434119)) (node (lf 15637880999) (lf 9371657641756916432920) (lf 15637880999) (lf 15637880999)) (node (lf 13490512009) (lf 936833943771676680) (lf 13490512009) (lf 13490512009)) (node (lf 7449960495) (lf 8560181044298291658772) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 8265006121918684200988) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 1933467) (lf 14295916691) (lf 14295916691)) (node (lf 17248985321) (lf 130853024677926) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004465157) (lf 1008906383028650038) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639157) (lf 7527082325669036064814) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 81372987424776) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 1062963872409452582) (lf 3277079) (lf 3277079))) (node (node (lf 237595) (lf 6641530507245635469328) (lf 237595) (lf 237595)) (node (lf 1441187619047669808) (lf 7896107283534492270646) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 1071986469256413288) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9739988966106397196292) (lf 1008913528579162128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 7822284261949826400280) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1679437) (lf 747682759824424974) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 15838920726) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 783713206245908614) (lf 963877533244899358) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579237) (lf 9371900838335818137628) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 25502318684) (lf 127555697705016) (lf 25502318684) (lf 25502318684))) (node (node (lf 6641530511650192507012) (lf 13423108168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 8265042160611307880494) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 90169080578056) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 7305793459875714990136) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 95667175669776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 9371954895824997842998) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645)) (lf 3375457))))) (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 7084360451406527102992) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 9371864829330008408128) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277828) (lf 878287699444989976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7181033515) (lf 7822320290746845429784) (lf 7181033515) (lf 7181033515)) (node (lf 100344237589254090412032012) (lf 1044920335231418382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 8560027923010472411158) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 1144021518340046878) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 7084333437505344225310) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 882796796832153638) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1720444884026638398) (lf 108864805060676) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 9371864819434403758126) (lf 417835) (lf 417835)) (node (lf 761885) (lf 114358336749576) (lf 761885) (lf 761885)) (node (lf 3260711) (lf 8560226100085774745656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 3557072901) (lf 7822320286348798918672) (lf 3557072901) (lf 3557072901)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1153018271159943182) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 918841536568459288) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 7084261378811794538524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 16845553686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975260759) (lf 1153030366324899862) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114910844559503) (lf 900818892459933748) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 7896026205547059920926) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150809) (lf 891820488761327684) (lf 14430150809) (lf 14430150809)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 15033720928) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 7822284277342989189172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 8560117987306438590472) (lf 17114603743) (lf 17114603743)) (node (lf 3391803) (lf 1153035866970128452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 139652339056726) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 15838904340) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 878301993364799516) (lf 112710479093899) (lf 112710479093899)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 13153894427) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310192311) (lf 114360215797796) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 878307492667850806) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 116558836432926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1107994370387132486) (lf 761939) (lf 761939)) (node (lf 3260681) (lf 17181884534) (lf 3260681) (lf 3260681))) (node (node (lf 31337759301641) (lf 1144037459110920259) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 8265096207105371308084) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 8781587002582412951560) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 140753327669318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 819734301515366416) (lf 11208302727) (lf 11208302727)) (node (lf 12416491657) (lf 9371729699350954491928) (lf 12416491657) (lf 12416491657)) (node (lf 15638012101) (lf 738675560435449868) (lf 15638012101) (lf 15638012101)) (node (lf 139654017663206) (lf 1062977065341222932) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 87420906365067) (lf 878301993499017246) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 16846323828) (lf 1744981) (lf 1744981)) (node (lf 2105577) (lf 108863462883376) (lf 2105577) (lf 2105577))) (node (node (lf 99516339626131) (lf 918841539252813888) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 7674512142180183867400) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 1062957276010676272) (lf 3473693) (lf 3473693))) (node (node (lf 1269907) (lf 6420178585559972954128) (lf 1269907) (lf 1269907)) (node (lf 175926222979120) (lf 8265060179407863906358) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 9371756716550672252944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 139650862661696) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 114358739402766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778631) (lf 878297595049787416) (lf 10268778631) (lf 10268778631)) (node (lf 3288686605) (lf 9371864807339775852568) (lf 3288686605) (lf 3288686605)) (node (lf 114912724082885) (lf 10403086356) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 1153018271696814102) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 11678277678) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 1071947981182058534) (lf 16577650899) (lf 16577650899)) (node (lf 141304358887615) (lf 130855037943876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30238650327059) (lf 963882476215304259) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 139649654702126) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 140753327554616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3277175) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8265060158517142978576) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 116561923440716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 140753327210510) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 954852741401444376) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 8264852999531353325596) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 891797948437413910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13798732086116386390070) (lf 1153035863883120662) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 114910844559497) (lf 12080930868) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258007) (lf 105563719991326) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761433) (lf 1044942876092203076) (lf 1761433) (lf 1761433)) (node (lf 3293443) (lf 15839592552) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532423) (lf 17046683715) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565801316508) (lf 109963242962996) (lf 105565801316508) (lf 105565801316508)) (node (lf 17114587295) (lf 8560172030501967134728) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 1071986466840494148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 12416508069) (lf 9371648634557661675544) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 698134917183275016) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906717924) (lf 17181081620) (lf 15906717924) (lf 15906717924))) (node (node (lf 112710479093893) (lf 918820090991370268) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622097) (lf 100066027552796) (lf 35737416622097) (lf 35737416622097)) (node (lf 123159329734856) (lf 13288824902) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023669) (lf 135250937036836) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 7896161313535881281566) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1071971070926241872) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 1062950678135504932) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 7084234350616960499728) (lf 10268893333) (lf 10268893333)) (node (lf 12819292335) (lf 9371954894725486215220) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293511) (lf 1062977069367754832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 7896017195049270280216) (lf 15637815433) (lf 15637815433)) (node (lf 14027399305) (lf 936833944040112140) (lf 14027399305) (lf 14027399305)) (node (lf 139654017630382) (lf 90170020102166) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96217938927759) (lf 918841536971112478) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 9371864809538799108124) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 2097179) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153056760913526968) (lf 130853695766576) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516339658901) (lf 954868685058244672) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 8264961095818015064110) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 82472499068936) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 1153030368069730352) (lf 3408159) (lf 3408159))) (node (node (lf 1279072873654468628) (lf 7822131135164449013776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197728433) (lf 123157516910646) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 15838838796) (lf 7852597349) (lf 7852597349)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 8264961079325340647440) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 8265105220901695832128) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 819738699561877528) (lf 110510650499205) (lf 110510650499205)) (node (lf 164929965735948) (lf 139648178307096) (lf 164929965735948) (lf 164929965735948)) (node (lf 121510062301381) (lf 882790749048438804) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662549) (lf 7305793441184017317910) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035244958226898321416) (lf 1008901980485607470) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759972) (lf 7527082316872943042590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 1044931880975925296) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099197104318) (lf 127556637229126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84023517546404981246148614) (lf 1008918479804039244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 8265105211006091182126) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 1062958376864497732) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 7896161338824648720460) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 1143997876692082712) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 95667980976156) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 11007123492) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 140753327276054) (lf 16577880247) (lf 16577880247))) (node (node (lf 936845489248256140) (lf 963869282075697204) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730988573316399126) (lf 109961766567966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1745097) (lf 1098986071620747332) (lf 1745097) (lf 1745097)) (node (lf 3416479) (lf 15973843054) (lf 3416479) (lf 3416479))) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 112162266251316) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 1153029265873731592) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473729) (lf 1062963874556936262) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 684626312694005776) (lf 1543626759) (lf 1543626759)) (node (lf 11879637129) (lf 7084261376612771282968) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 882790748243132424) (lf 14027399367) (lf 14027399367)) (node (lf 15906668748) (lf 7674728321559367811092) (lf 15906668748) (lf 15906668748))) (node (node (lf 918820095555379338) (lf 954852741669879836) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 532529) (lf 7527136358968959959068) (lf 532529) (lf 532529)) (node (lf 5839167571) (lf 15570526312) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 107763280150566) (lf 2023657) (lf 2023657))) (node (node (lf 29139004497941) (lf 954863182198366262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405154423445291032) (lf 9371909846634584522782) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 138004683128942) (lf 1810643) (lf 1810643)) (node (lf 3358995) (lf 8560181053094384680996) (lf 3358995) (lf 3358995))) (node (node (lf 12416393365) (lf 9371630615761105649680) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 140753327161352) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 1071986467645800528) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7305658333200028598407) (lf 954852740864573456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 100065759117336) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772262603) (lf 698140415144149006) (lf 15772262603) (lf 15772262603)) (node (lf 7449747505) (lf 108861718052886) (lf 7449747505) (lf 7449747505))) (node (node (lf 711647915559436422) (lf 954852741804097566) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 139648446742556) (lf 16308920467) (lf 16308920467)) (node (lf 16443416773) (lf 828752501791981604) (lf 16443416773) (lf 16443416773)) (node (lf 3113076) (lf 107764488110136) (lf 3113076) (lf 3113076))) (node (node (lf 117108525670533) (lf 1144021520621748288) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 9371810776238875213870) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 8559964864919107715080) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 1099008063262588976) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 6715398548333900709904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 9371900852629469298742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1153022669072302092) (lf 7852564517) (lf 7852564517)) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 7896125307828606435400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 8560027918612425900046) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 900809545872900120) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060967) (lf 9371909843336049639448) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1071941933398343700) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443416757) (lf 7674737329858134196246) (lf 16443416757) (lf 16443416757))) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 9371756724247253647390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1107982275759226928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358772929) (lf 135253218738246) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 8264961099116549947444) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1153018270757289992) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 8560226106682844512324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 9371954874934276915216) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 117661971955796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 107762072190996) (lf 1908965) (lf 1908965))) (node (node (lf 1946263557) (lf 878288799225069596) (lf 1946263557) (lf 1946263557)) (node (lf 8781442908838841073806) (lf 6715425576528734748700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 11812429872) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 96768029491236) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1144013272338382900) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843353) (lf 1044943975603830854) (lf 1843353) (lf 1843353)) (node (lf 3547567) (lf 135255903092846) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 1008923977362178134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 8781541966586139164680) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 1062977068696666182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 711647910458277904) (lf 4764917767) (lf 4764917767)) (node (lf 15637733513) (lf 6715398552731947221016) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147913) (lf 1130517864806744072) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735143) (lf 8781541973183208931348) (lf 8523735143) (lf 8523735143))) (node (node (lf 17043571204103) (lf 783715955963707422) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702673) (lf 9371810766343270563868) (lf 11879702673) (lf 11879702673)) (node (lf 16309215443) (lf 2056428) (lf 16309215443) (lf 16309215443)) (node (lf 2105589) (lf 135251071254566) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 1144014371850010678) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 98967723868206) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 6051198663690790535176) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 1062977066549182502) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 7084252365015470014480) (lf 253979) (lf 253979)) (node (lf 1441187619047669808) (lf 9371846809433940754486) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547)) (node (lf 3244369) (lf 140753327947880) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 1144003925214478352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 7896071238244798824472) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 792718756098211854) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385142991847472) (lf 130851950936086) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 783713206178758790) (lf 1008895937332641822) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 15839199288) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 13422362691) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515673) (lf 112161863598126) (lf 1515673) (lf 1515673)) (node (lf 761941) (lf 96766150443016) (lf 761941) (lf 761941)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 7822203192758487072784) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 82472901722126) (lf 15638241477) (lf 15638241477)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p29427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a8a0c6450cd544fe11f866a88cf1024233513d8ec61dba864c28b074d1f0686487c0a277085c31083310479119e0248466a273085c311823c88cf119c2115137853a08ea89ac3d9226716bc1075117902e18e21abc325060e0d5c88b513189f205fa897d04f0f9144b63fd8788a25715842525129894603523a5c74b0f5e1f442145127a16e204a892c29f047542f620584552179448e03a905ea243182427b90be90171024405511f8662445a30fc61f0a0610aa3a4d10900aa205c04183478ff61d221a2c345072a0d1a88ec039023a43d23d0c2150f41445e10b91168f0b1e143a7c82d0e9d446e00480050369446600281b6a22f186402e823c885b102c216475d90361d72842c06f08610c7e116817b06370c7c1c6831a9057145421646ad8b9e1ab44068835105506f62ad855507a61c520dcc1bd002206e2414c6bd21091abe409883310521aba88acf451da20c247274d7d9aba363c1848d7ca2270edc2ce909ea223050c0be4657802e031c80a46538cae174c329510f8b0602f437d910d852e442e41f879190461e42884c6170c71441e14082a8a20b183411a421187220e2c2d4821084970f441ea824aa2070f3c19f5101828606da879c4c3097630ca805d00b05511e3e879878ea1ff181481e47c78c72204c41987c7085143f60a18182a1f705e418c50f9815203e287bc0a901e943d605480d4a1730e2485c8836a1e720ec424502183ca40842b850e982d243a2878c21f21df18cc12550ed86f60fea875c8510f5b0e243de87ac866b0cd4418c84b0f3f20c43cf50e98b223f9a0fdc1e303f5439e38790e5879219a2871c1e903c6034a870c4db0d19437e3858666a18b015486250dd864e08f286dc3c907e5436600985eaa1af188c214c4030851435620180610855434e3bd882590362092868c2ed074d433e024817ea19b087c31785eaa19719b43a045118296144427247798ef2432641a8742a18f19b440950c5880610a40408d258f8e20cc3a04c5b889610fc62d4ca19a4a0c0c65050c389d6430641e87e590621f9285fc40908d242f601f8422a1770e243d890b9908e1e9241cc3b507bd1cde41c87370ffe16da209c401082542de41987c6a16b019405250b18de642c2859c4010be2111420950b18d0e15c23d0c3030be600cc115435786ae1e063c088330f4142be0a1817ea15b083c1ec83d501f9036e2d783d90e2d035e06b800701b540361e8900ca13f427c2db44178b1e105c25350ab8de216ac3638714a153077c1de81890409429e1e686f10d661c7438a50a5876a0f8a851c5790b3242862dc909f87c6426e40288070f71083e0f2820e891b169c84d448989121524246509d8b06400a84dc6f10e3e42661e68716a12f14241fec7390ee106162ae8555042106060c0800903090fee1fe838b07f51cae024841e8e53000c3958728a12b192423d5093815a124c06a443580e610d2848c6f10d661c542af868ca11f16e4846c70721173fd43fe475f90621d7a21ac40b0a3a18c421a508987ae1c62843c5ff083941ce2059072a10b0f4c389508385da0d02840c04903051c6637887188f47206c3d1507f881208740258020a0fb13642b8449f8c0a127c20e4827a0fa18e2398c731104d322e6458c890ae141f683c8814a0f718340258420a0f320d43bc507788b241d6313906ea0e7145c22b84328eff05141d347358e6a1dfa838c021016b07a405a442f881610ba837c40b086141b631690658c6a0af282fc40b20c91db682f876ca0d7196416050698c8a199a833c6f1049618bc3198718a0cb18d42185063843e092a830c1430369417e42387fca0bb05dc0b4802083f316440fc505b881610d282cd0470b71415e2058635086941160f19044a0ab087c31a824aa0a70eac1fc504383c6410a3acc81b0eb141462c584a6a09f20d43e0504d8ffa1fae42387eaa0971d8c3ff504990761e3a823cfff0ffd1fc63f58847106d1fbe40387f08e731ce43f750458b26410e1d581fa8e271bc4389504183ca07a407b503fa06a40f6322864ea0770b748174845908a19f23cdc79b106220f281cc62b0ccd40de2ee85e30ccd40d62e885d30ccd40ce7f48840908b2114423881c9043407c41f867d0e771cec41050319fea20da817c37907e540b61b88fee86930d241ce82c4a057033c0fd50298442088c1d3501187664042813d01b07c140963d9876390761d8a3aad01b07bd1cf639e8754a04703cc10850218296083a436c40d081e15c2435c86d10d60082800c4d70a111a068008680a03f161c37d501d83ba161c0f7501b9ffe1eca80cc3ad202f05bc7f3501583f607dc1d68182a0270aa41c38334a0230ba419a500f8b0e1be2806c1e5033e083a405c609084519be3bb866d90661e0207ec66d0bb619ba07dc0fb001e03f23ddc85107be1cfe39f87ba8e4f1c9c40585cea0171c1c426879790461e5a3cac8470f2940260a18020a00f07941085005845a09e2801c67d0df6400640f8fff907620e27fec1df05b60edc1f182071ff71ec47fcc8470ed93fde4278775900e1dd27fac84710893fce1c683409fe30dbc7f7c3a907e53fb61f18feb908a211c3d84fe98e7a1da23a8c76310761d420fcc1e302e207e27f3c1e303f13f960ee857b03dd3f8e0ef859d076e08122dec477094916ee2de85450b750f961a883b307c9) (ReplayFast.packedGroup 6 0x46aa7abc1d91e9b3b147378ec11bc63af2743c3ab1fcd3a161e5820a9c3b3a1c33c8e849c370f441054de3864a44b26efc2ef029910a6763842923912ec637383fa92f72e2c0ca8b6a885310a401c91a71e911cce179814c88531e2c76391a303aa07648e491bf0852377c70d8e011bfa386470e87331c3e1b8c711831b060e13a429c8bb08fa3164c0fb473380be4712214cde31d8e1e2c8d181d523923d348df8ec31cde029c01884830802015c612897b12fa28944c0809301123d5c59b81911d8a1c9439987bf0fa210a28e4d1bf0e9f3b1421c8ec280071d3c00151c78ace129a8e2c0312366185c89751c386da0d127abc20d0abe3d5a8d7c5a904191ca609f802d014e1ca28d1cec71e9a46bc8d151c189fa202a8dfc069085d46f6034882ea35f3d2401f91a78bfe41c629c84229eaf082c1068395072e15840a690709ea716bc1094f499d8e46bc03491a699ff11e405a45cb99fa33fc2b84349879e0d22214c4130b9610a23c5c0651e921e2c01d803f001207440db81bb07a2401c2af85550b52150c37184fe9ea3387421c8e1a9e933d44032878b001206ec0db83d11d8e00fc01c8f491d8e401c2aa8561094e307476184831bc53d46763878b007e00e47a48093144a3d3670181071bc53d26032842f1ea63d5c2228f508f171e2c7a482711d813d26763878b237a01948df91c104b63d3433c8f48a38310bc8d651bf84d63b028dec065235f46bc76351bb9ff208128b9c05922e546e630c823aa36f18b421951b59c3e10fc70e478b80ca3b1c217878b03a246c4052512da1ae44b489c51b184de3b1c7628137236210e476187ab1d9546c6137825f23591e2e032842f236207443c580a4a367120c859478b9c063b14764805b0c2e2a148d5842904ae0b8c3e88ebd17fe1e2c1a89138a36301948d7c42f234d3d4e21f84391ea546b67018ec51d7a3afc808c05b2021211e42390d6a3573b2433c8ebea35318fc36b86e30d1a17aa8d3cec9087e3b128d2c0c30041468e04e8a24a34321248cdcfff203d460e1838a6ca2f70f448a2c5a9200d419e39083faa05716341d681faa04716340fb50158b4e1c6c2c585c88f0b03943c2823aa023435c311829d108f1f443c5823a90771b741fd48338c6a10ca417c627086520b62bd85b6904721b48bd474988861d2240dc1e32029206630c91829023087c833480f8812466a403c04f22e5201602991368ff701848a2461f8806187a0f7c1dd03dd08060ef8200840f077c10347f98b2640aa115c215045507c60ee81f083db07740f647f7869a4042104c1df041108160ef82048407077c1014239842e08e2215c403085508ee10b823a8f7b0f54811476b8f7a1daa3d3c8070f4d1f7640388048f5f201c3ee47338f5e1cca397c7fb0e5d1f3e3fd87ce8c87208c32147db90461f6a3eac8230fa91d4e41187528eaf20ec3ab472d90761cb23d4c8470f51050642381408f3b211c3ce47f5903620ba3efc82d0fbd1c9641987248c87206432145cf9022173a3f9c80f0b9d154e3fb85528f531fcc2a947a78ff2154a3abc7f50aa50e263d483888e5b1e9c1c441418eae0502001c72d00051c9639280028e5f1cbc00147338e66000a8cfc5e30c9d453e0f1914ea33b18b4216483580b620d289cc0612271421620590848497087c1255105843a4412870c6f321c114462078510a1af018486b5095881a4252395c4090e5542663789098893f102424f50878812421a839c07320e505360f3814c8d1b1bcc346428d84420a32388c6f10e211c5637887148e2f1bc438b447b881a11ea0fac1e303e907de0f181f683fb078c0fe4235843a08d220fc409083d109620484248867102c21942f984460be2272c40f09c908360f2820c84270794109420b83ca082a210c40908411076204841c8a3b18c428e50ab87a642aa06dc6f101b5415603a9054a0f7102483d519b893610828ccc39d072e0d028cbc1b1047e03ea8cac1990041464e0738020847b186410b90c70479464622a906ea31f029c072518d802e03428c5c069228718b4837512fa25e10a23d5c60522851da63b48389100e1eaa8c4c2fb03051e2e3d7878aa30f11e425550898b5642228c2c62b0c8a17aa847c59b211d460e04390c7a18e18e28c0c00701f11f1e2f886170f8d195e2c98656905718c441547e390761f8a8bfc21f04f145f681283dca2f742c42b8814b09c9415e03a9056882b100420a5179842e08f28bbc617085145d60818080a1df01c410f833d21dd449610b9124a2e7186489b5171815a15c28b7c06f20b545b60878080a1bf191486f516ba19601f28b4c4f30ae1147620580730a3a10ca8b3c6270863102c0348430a2cb0f1c1a151638bea13a434a474d90661d32233c5ff08cd45862d385c888cf13e423347a5908e1e941c45137842e44da8afc3ad074d45762fd8084a2b7178c335515983aa455e01d80a4a2ab102c313845f0861454e3608344a2a30c1c4e544238812108a3e5c0e50e9e1f2a8a7c59103ed45362e9866a8eb720cc3ad5143881201148a14087842e021a8a5c13f032d45262ef85e10041451e14d80f8a28b100c198861f227244b689687cea287128c21044a1894212542b848358c3610a2406c6b30bd51f0e41a880d0b9d1cc639887c2a1bb02a408f80f8810f188486e40858c8a1942000c0850002)) (q (ReplayFast.packedGroup 6 0x4ba60b7831aa5b70b2496d5261871e0e2c1209260a5cf180c32785e30d451546305823488ff154423f84eca5cb0f5c161c6bb0b561c5215fc2c3072e0afa971c171229d4ab61d692aca5c3027413e52df8aee4b7682c86faa5b70a0414b52d9816e04ca96bc23f06894b563d386faa5671b1c95952d3847e466415e52d18b4e1c6c38bc3d70e2d4b3e2c69018a59b212c38252cb9fd61c12964c0cd03ed4b1e1e6871f256d4b161e482bca5871e5415252c185020b2c88752bf85ce0e9a81dc3c920754af61be9292a5770b741f9528d87924a3295cc0e114494ade1d4837107ed4ad628e883306814a0e941883ca56706941a152b1878a168c38352af87920b841f952ad82de07d2422c4b7108949760a7925ca5170f2494552aba4661a4c3b58843250d4aa614091fea54f051c952c68909c949661669258a2c31c7c8b0506b81ba41aa951c7a50f1a0a52950c37307ed4a7e1bd922aa53b1af438a47998eea1e6294dc3ab24914a661d49212a52f08fc15e5295871e0e2c1c6823f057a1c2c1a0529387560fda948c7931fd207b2947c0cd20894a3616e83f8a5170b84816528985020b3414b52878b061bf2942c5830df54a0e3f284eea503091c881527f87721c1293ec4cf02753d461e38f50a4f7132c91152798d261be2284c7ef0a1149de330909ca4eb198438352738ac212aa938c4790956129c937c60508451e9e3d38840a4db1d5437c526b87be49a680d86faa4cf4894242483190621c12185c30b0df149962c68fe6a4c713740a6526181da0aea3f4c76b0fd1497e0b78318a4bb1a3c18c525b829e0c6a92cc6611089495e1be83faa4ab12ec84e52538fba16d2928c3cd0e3a0fe2422c8450e0d38863158e20a49f0f1c1b383f2a49b407c925d10b052949261e3836707ed48be1ea922e8c6318c421652479fea1c123cdc15703dd0c2e3cd830aa48b05e47f3524386e648aa920c7e509d548fe170923d87920b0291dc58d1d0d48e63558704a46f0c043d2523585d21e92919c57d018248c60af81eca45f03bc8a2522d86f248ae17183faa4530b8c39090eca44f03bc16047ef8fde213a912c7af1081488e23d85709fdf0f1c1ad8feea4430d9c1fd521f86ce419a90ec1870d4a0d0a90dc23f057548662c69042a42f16340fd521580e610ba909c3c706ca0fda908c7530ee5483e0e69100a37b117c8de520d809e042403e51b3839246cc3bc8000a01301ac804515180da45421c4c5f300521d0c3a090790cda08ac8dc82810c32014c8dc917905d20eec15487970711482e2d38714a41301bc8a15207808604ea2fac4e90be948163068461101d480e40b92018c3218e28ffc7a50f1a0a5a8adc5dd22b547f62288422a3bf18348ef44af8bf212ba8fdc5ad200d47e609c80d6a3ef1fb428251f5808a107a6fec4511bf947ce08490c4a3e3009c0e487488a37146c82d51ef8c1a012c21251ed878e40b28f5c025218947a614683a6a3cf192c14651e58056020a8f1c571028e13928bac025009e45d28f0c51708a220ca8efc04b08454776289850d0ae105860b0822aa1bb0abc86e5117868e445a8edc2a323714766227880ea38311848e051d789f21caa8eac5f9082611f487a44638bfe118c40751d380924702407c045101d449630e9124a3a3187440251cd860a47328e7c5f9082511663138458a39318740128103239147362fb822a8c37186c012811121891d66176834282c31d640b051cb8c3a014c08591c98546471604090cb0475116622c90849a4b049c07c4835809e20d403fcd2500fd42d60e890b48f0b01643c251b580c604740549146a36700d4181822aa36301741929178a35b145c8df4785814e04143c247c5806e10ec3e2822aa347468c40a51ab85da0f3c1a147c5a0f2205488447358f8a1cd411551a78f4217cc41351a3a0f208aa3acc7590ef5464e0b79189875a164c7f35183856603e2257c037082a08ac2739188895312a42ac84aea2d3188c030829f108d451e31180610cda451c11d515185723d5e31790629c07050c8c9910089eb13d48b444298852380a7a8c36507e53d263238f489d9316dc3ab87fe8f97016c41a82a10f953b060a190808e9f0a2c2f5447383aa3b02214c74f00b610a421b847308d23b243e38ec289fb13f4212464d8bb619327a6c64b1e9302ac146474f8e9e3b12766c5931d0d3b06273817e9cdf0f4c1d34e2383122fb2710d0370d91387e3b18fe49c3b0e3c0fd4bdd87b22cee2d790068f9b17c431c478b902644223a7c45d08531f3412f8ec70f1610a43a787cd16762f7270dc16b029938662f78638806300c48d94bdd84ae38722fac5f508292cee70c8a8496432c8459d818917b92c860c6818b16413866612818d03162f6470d8b369c0306342154dfd89f2108a3e6d1bf0e9e46b48df874f0f1609ac7a6474f8e9e3b1c70f86ed0e9e3b1c214878b1c02387c8de8f5108ce37f48908e231c320c6c3e64e1fa36a387c03491b70ce63882001c00301c938de2ff84208f9b07148c1474f9d8e1e2c8df8f4904de10a43e691b10e9d1f360868ebe8e9f39bc138874f2242119c18d8ec11c6e1f347664ebd8ac217223e6c1c522a11e1614e87848853380c8df84290f163d5c0ec81d50382097c762805b1cde38dc7608ebd027e0c9486b87cd0eba065c28186d71d9d3d5e7ab8ec704ae) (ReplayFast.packedGroup 6 0x201c64b8789068e4ce2655cc5d18ce31c46598d0d26a641fa62ecc8708923202071c079014601d413d806f00e601340028105195634840718c8708963212071c43700f23374898844b18ba32c46378d0b24de0094053829d09f2038c64d8741267144c66388cb31a1a4d4c012907f814e038c3a081d726723272690c06f00e601d40268d2118e232cc6438d0d26a644c2690c04d00ea01cc0378679190a32c46378d0b1a3e0094053829d20fd347e8ba8c6499570e64051806f074601d415d807319ba341463f8d1718d232ac68a80250896472c8ba8d1b0e821914316866d223e347c334870b1a414da624c907aa6cf0d841bb81b884cf012413347318e62458a9aec62f05624502871c49d21c525ee151897b16150c760bf831ca65318ac3355149853645220b0c5f7061205828a4c66d047544c60129175014e41fe071874084730a740e38325241a432c11c47798ef21e82392c1e703d2087c03a80208b9b0acc07d418f80a60202071c2170e9a19b411d823901c617340c787248a7b14f4295842c96e3452483749798b46081a4b2c10101f521be00280fe90d701b407f48699ff60f8242ccd170886344a30dc7b307b918463c887b688e305645c4426783ce078c898423d8882186a082c0a3197e3194082810f18f2018c62840a3814618444378cbf18ca041499440a38c2221ac04d8cbf03ce07a40518021043a25e2051c86f0c2221ac22d8cdd267e028c0508471086e32fc42c8c651992335c66785f126ba0e441cc825104ce32ec1f98cc300c221a41a8823c90d73374308886f267e32fc0f3839903d241fc10e8607007a094413482350042102c4358ff1266e0b544b2486b88164cfc0f381e916e24cdc4354b7187460e640928c7905763fc499b8cbb053a2dc2994d32918f14cfe302803f08ca4cfa99bd33719914d962eb8650a6bf10fc2228d26a6b3056c97745cb8ade15942ae856b0b9631b29a9cc87053a3432437c86f20ff32fc4bcd35d18c921be66981e903ce41fc2b7855d094e0874308803d00424d4c65f8c6503d2079c10e803d004241fc6648113090610e443780a112f14d4e2058ccea2d717ec81e50df8102432c892506580a645ac89246118c2231ae6308cd683af079c0f18047061e075c0be4c67804a00ac6354c618dce33c25b8c2d716e131661b0831898af00a40128c6698ab17ec3274c4f886e10f48a18d3e8aa3011c2a8461199ba18446308c4f26c210dc8a18c550892110c9934c5598b210ec62b4c4f8c2232fc0f381e918ba41fc8328c4f05263152832c1e903ce184462e907f197e112c63782931d8d317662e8449089634aa62ecc5d088a315a630c611086e32fc8328c61088634e431b905e98c3318465f50658c2232fc8328c618cea3182832c1e903ce41fc65f844918e719d469a4a1b87460e640f481e501fe41948424611997e31449ac935f18e600940878611143632d69aa8d3894371844628935907460e640f481e508ae286c8378635057a03fc0984c9f9912327c65a8807027e070c68781970642418a6a4c04f00a241cc63b4d398cea350a308d35903d2079c9af907f1a724c9c6288cbf18e6043c0128cdd1a924cec86f86110c5e342402991c50102320c3a0866d100d437e2f886450cd6437c6a38615222e00948ba80811906014c15c8d089a934cec6a45327a676349a69ccc51197e4d649af8c73021e00940f481e720fe01540408347102e4c9c88485ef1a6e1b7c69c532798a232fc9ac935f18e6043c012932698e707a40f3907f197e31ac9b1935318e54d8e33a8cbea6a700ac9a9535fa6b232fc628867526be319c639802926a74cec636935326a94d863029350a6bf32fc9aec293196d417e82f8276a6b7118424c84f708394d4e080904126a54d6665f867919a54d5e01293548b970a4c2e553558c2e431250dd04108ae32fc1d18399073e0b049a989f918fa18d4831883320e614541a183630592286a9a9c109021e318a3e5c0a7020a1f2a9a8c49901094d3e0f381e3008e05fa9a6c64521994d2e10e821f04e94d26302933e80ff01fc30f534783ce079428b81b6a68b17c42f98d11009633d29a1c6150c714d063028461267f1264210514983ce07a48a4533d8ef201f299dc45722854ce602881c300f94cde667843b19ad1f0620987c101014cd60f481e5057203fa67bc339223532a60f381e5038207240e18cf719520ce40da52fb8b3a4bea999c05322494cc602881c322954cbe0a8872e98fb31f4150829d1a1d31f62b785650aba15ac63e829f191547160f481e501fe410414d810123894cb68658080a6570edc1f05329824a4102993c0550c2e17c488b8080a64b31cc33a8c68a6470904121905aa64303040f8531f847e0da413d531d8af2409c37d531b8dea19242b853198b2202c40548571072607ea98bc57b0f354c560d481af004115461898550a6270a24160531187a216b40d8820ea61f16642cd8c18a61b0f440cf820aa61716b40d0820ca61316b40d0820ea60f0f440d6820aa60b15ec7cf9303a09616da980cf9f25ff412c2dc52fd819e07f297dc20725f31db42db4f9f817607c26e1cf9f1b8610f47da52f7888e11146e952f59f4e36dc2258faca5e709141a252ef8afe1a4c37e90c125dd4bc616f81388a1f143c2b852ef89ae13ba976c2cd0cc23dd2975c6d30689))) (q (q (ReplayFast.packedGroup 6 0x31fc21f8b79166e022c95c44158aca075c6308cdd07460e6499f855d082a028c033806305761d343928cbe8e9b018c63c472580ce4cdc65d829d011627e20ebc42b03ae159600280390145075e2b280a103ad039603080e48b9717d418487348acb0244051455d8256438a215c00118a1105608090e30209000663080008827005486c41d783c607a406840e58c46211a071c0e3139605644ee40e382be056c4e440778dda09ca011c7770eb6065a000c07919ba01dc00084370f56008c221844b08921f2c693842b000a010c82f4023800201dc66e84370f56075c0f181e91a5e111c6a5849d01b2111c6a5843d1a7e00ac21b83a3073200140208023189e32746a98a1b190e0b0402780e300fa41943a08d0d0eb618d4419905520e61404190914b1965038e0e081c3268e32ca011c10102124104643400199ae01dc66e81e303d20394000802300561f2c06c400181ca000403b8cdd01c6104c20a85cb0826102c2138725008a4c9c695441580ee0004071840b082a1c940228c731a21105603b800101ca038c2098cdd082a15946a786751a2910566888d070aba014c6888c810212105404045658c0a476220acd1118fa1592209ccdd0f96078c0f4800501b1038e072800100ee33740f181e901c61054002804d00de104c68a87fb1a15105607180e5000201dc66e84150b97172c68580530e99172e1d1839918ba172c15d474d8c321d323fdcc8502124cb4403474d99ba0e8c1cc8c5d238a0aea20ac0e301ca01dc03c84151a2a1d3402182768e9b337424e842a882b157463e8415009e15942b7c109010115963a0866d237232aa2aec0dd082b19d42ae40e381ca000403b80e3197e105403a81090add105603a9335267634540848c8481c701dc000840b0e4a01040728cdd01c6326c19cc49d0ca5038e00080770be201d4072807919ba078c3fd87430e82413c83c866d0eb61d3420a80e3266a4cec8fc40e380ea102c39280430be2038c02080790746078c1cc88050582415413e83690672159467a8d150456115c0af8a468acb18d42b280750cea353c64f84570a0220ca402c0dd0aba19d42e58d148ff718d403a8081009e159499a856fa6c615722b2c04f1a9232122aec56f0aca15742b58c8b0b96353a072c679197d038e654815b0455000603b8cdd01c603940008023005610ac2518cc88857078c0f480d88003078c0f4800108560404068442b8cf200049aa842a8e9b11f433887ca885733740f181e91a76104e24e80d88003337432280050082000423e80cb0826413c33886790f95104e20981e703ca1d0c3e48081010604240e08ccf0c2e10ac2809041036e31d40e18c76882707a40f2805500a6013c6848c83057203d2000c043008201140f181e501ae040420987430102000402a805300a207046938c9919fa342465785f1236633dc691441399ba41e42098c9719f617cc11586510612180c69b4413a09e17c49aa8c9919fa46cc2fa8d230dca3512072ccdd03c607a46898055082603940408743068e413c40b874d01b24d14884474d88fa12742518d1521663442072c1e303d20392209c05519ba078c0f481010826008c01580d309463442209c10103c607a4068810103c6035c0228d11268a185c23e912f0825038e03b80e302021d3468d8cdd03c619cc68a849d01ad1d360808cdd0ade15942ae856b0212045433a8c8b1a9e438c002904081c701dc3a680e319691f2e24e84a31a55038e66e8023005619d40f181e901c634d23a6c07719ba078c0f48c6901cb008c07245cb82424102072c02b1a22038e25180d880ef028c03b806d01ca038c6558d0481c7028c03b806d01ca337407188590b961d3401293248e9b1864051804d020a02043a0866d23721d3414f90c51a251d3630c8105218a350a2e5c0a3009a041468b8c711a1a354c01290de81cb038c66e885900ee337432280a300d601b4071804d020a03942e58c6d1a1232bc01280810e8219b48dc911f05364ca46a345cb820a028c02680e300ee01b40358cdd0c8a03949ab8c6481cb34fc6388d0d1966009431187fb010235543a09149265101de07180a3009a041466e85cb00ee34fc6898c8318da029c3e591750e8219b43a691731a12039414d82a11a8618bc8a047cb889634ec21b844926d2349a03bc0a3009a041403b84430c2e47ac30b844318c61d2c68f46718be2104a03bc0a3009a00140828cdd1a2e31c46438025191202043a0866d00ee32cc0388d0d0c3f188c402407799ba345c6438c710146001464487cb1aa61914082804d004a02043a090b70b96181c071801500f2061c30f80771aaa18bc8668c5705361acc3384c5799ba0014644804d004a02043a0874d231d172e0718c570b96344a62bc10518ae3374071885926aa345c680829318e12166051800510b232b42218c89991211046a54cad9a7e112c2248d3b1a4e4d8469c4c89888610f49a08d2e98d321646898d171a36184c86240e3814601e403a80e304ed319e227934883af345c2248d1081c70e64051806f074601d415d8073009a041403c8cdd04f6038c62e8c6703ae346c6888d0518fe345c63484492391075e0eb8cad191219d46434cad9a3e1d043368cab100e47446a94cab9a1a19d46874c67889e4da262ec6450c5a19aa0ebccdd086e4da46338c5d195611246838cad03ae) (ReplayFast.packedGroup 6 0x437e1e08206a1bb1dbc86cc57f219b3ffc37d4ef18b0e3bc40f7509781e6425a7a9c17525f9346e07083c11a353bc6819900e9dd703743ad4dfda1ee001487a4d11a00e02a46a24cb58b5e40325fcc16702ea008259dd02507c523667fd83e28b7b0eb487d40e5876a0edc587409181ca312404882f10da616f2387c4791a891c36408806d167516f669a82e505b6351a048c0e5012210662e8914c816708dc841409198922f0c6fe80e505e21c34387870b0de20b6c172903d083219046aa83e30f663ffc378852d0a6e15045fc891903ca2364357886d196a09ec04d809108d211bc2de84a5095202cc23c802105de457c0684cb5a2a2204403882128d5f15cc37d441985ca0b6c21b832105da0d0410f862f0c82106435749198e9e210c39f90a51a222e12357cef11de63bac34186150d5e32d23a7cd2f1ea5106634c873110861cfc85289191a0217ac66e8abb0c96457a178c2db1a7103960728c49178637f420c82f087470e741c783a30e9d42ce120809104f110663698418a12f03c4010506582ca00827a5c20f204206ea178c2db07ae34d43078f4d05e12fe60dc8ee31de639cc194873594f22fe40c58b288e631a3c37b460f85da18f2214c18d1ce9106641480db1e9a0b6c178c3e30f663ffc37d857f0a6e3102156c2f10d1903966248bc31bfa425c33182db01ca1c2c156864f0c06106430385fb063614b429b85410c1e10a415982b104f215943ad8f4d07c61ecc7ff86fb0afe3102214c27504fa0ae4991846f08523bac77287c51dcd183e18d83d705da0d0c1a0824722020ae459d42ad9786425c30782ac806b1cc401a42ad98922f0c6fe80e50cc6199416d83d70de21cd42a08d0119ba236477682ad20ca0e9c1d68a4d15a60d4477f47358e160f5c176834105620b6c776463d847e0d02072d09708fa198c16d829b086e18f432785ed0832181c2fd8735056209e422e80e48e6b3d2c7b48c9d006e1cd231ec3d72122425c33186652166183e31e869d045e183a46cd0291a020eb446c50b39356269c2f550978cb20b6c879909d200615fc29b8c38a1230bc434c909095db160c2c38aeca1171b4c69a50898d76422283fc2ef004141ce34e86ee81cb3b840728f20a0cb0bc44d585ea86570a941958200a0bf090407982be9917164c1d68c8b0ff23f9c3de86572083059c010473d8e7a1ee27a9d28518711b161d681e305da0f5c37886c50d861d3e814874f074d3d361db83b3165102ce7a6828d016612aa6aac3b51aa937f61ba8bc29bcb0b546884d5587662dba6a9c1111bc9353e17883a69a9703841034d49832a08026a3c0fb1c0e2e340708b4a9a8b083c803806b01f1350e7fd83dc9a7f005c0dd4d3b8b2607ec24e8ee89a730b9477a4d37908e4ca406d4d358b5e0f6438c4d2f8afe1bea695c17903f9349e33285ea9a470b3c8524c6f8b2231ba690c3b3204d347e39f83e09a3716841034d17876e081a68ac0e103120802689cd0116053446942910f10860e0c39f83e29a1f0f441d34d0d87aa0b12685c3ad191534260ca85a10409341e117827c9a0b161c7cf460f8832183a680d01f0b0e40cc7cf4cfd86a23c12124c5eb0d7e09241a046bf8d6e1afc2f547af817a0a5a3c9c7af0f2533ee1d68fe699ef0f0c92c423980a608e267ac1e3263111fe2a4847e8f8b17e43e247c788761f1a32bc0070cad316634f8c58997f0f0c93a4cbb8b32400265ac5ef268510ae2fb842a99670f4c9594cb1804e4ce2657c3ad24bd32b609391829957014c8ed4ca9808a44a20f0c059226d05060f0814086af07141ab4c6d8b4631b2631c3bf18c5327e03690dc993b00dc8e74c9b80e64d1a64cc2df24c117d62bf9278806b00d42fa451b8c5a146a64bc065241d322e2c89244991301248e04c87809237f2642c07323c120ae205882a99070f2c8a24c818eaa1bda3fcc1e30ff11ef60f287bc90670eac0fc474d8c0e1d3227ec60909f901d603a883298ff012c8824c7d879a42648c2871498ef0f2c9844c758aee12dc2dc45858b0a4c82639c58522fa4c82638c58507c240949904c6f9fce07ec054905c98b30bb40bc8c5898db0f143824c6b8b0e1d8c7ff81ef24ba403a634c57f02b207ba632c23f2205318e2cf923898c3169c1e9871498af16047cf4c4f8b463fe47fa820506521c125b8c59b0b6d291e06692e2943706247f149cb8d7a0d0a416c5991059153e84b8204865b3fd438387030a9e0cb43d249c98b42062c102497d8b6e422c3824859879e486a423c5af07b21c52406c19f07a20cfa403c58703e1201603690f08ff7164c0fd47cb8d7220323adc3d91ea50c8e19182a48e9b010c11a4749a32e4542394c0290be61d22392c053237112be8279079095d13f602484fc8b9711ac8b3456580ca050c0e681ba8abb0b7c831442b861208aa20ac60526b5075e03580fe820b17e401b85ca800310ac000806908ba15945b840a3814a076413a40018002314463581d719ba159420a810501461eac2ae81e703d225f44c080208abb4d7c69d843b1a55041620a8c6b03ae157408286791a7504160318c7903ae31ac20a855d00ce0194026856503c607a439487250116034408247298806337421d843f1a56342c6588605217e1eac10b917309f231bc3c1872919351c960458a248abb0e6403383a300c60aec0f28d131a2a)) (q (ReplayFast.packedGroup 6 0x464c3fc86570f191e5e05986ff0ece0eb417d810105b2342c1fa82e516ea3bb4048891926d234ea1fac0b30e3a0fd2059c3f50ece0eb4059872307960fcc1638b8d01fa3124140910f03c60f0c6198661208a33846718f37016e47fc7a492be8f1b410467d46c58cc2355a178c3d123890aa64c98997004108060f1886d0b26265a059c3f50ece0eb43918b8d05964d1415482ed078e31640598b59189a15fc37d8837107e3fe43c88201223e1a3c36240b385520a049a282cb0f322d44330857f016620dc37d42a98ece4874140934505960eb41548b5905e21e3441b92890df602dc2bf8d2b18990aa614082cb0cc20cb49b6883705521bec3cb8545109a32fa3ccc0e10f3134562d183c51ff23fd48a44d0f87a64a72305c3150c160c62657c3d106811bf61768d0e87eb0fd437e81011a711bf616a82cb16e90fd63b383ad23b20fd22dec317074e089413f829487eb1d9c1d693271a2a0fd416582810b7a2d6433086fd01661e3441b829721ee1bea059d3451fea1e541968703054e487435280b28dfb19841408395078e0c5c5948225065a1e3488f45bd8ece0eb49938d15195e0fd49a286fd1fed0fd63b383ad264e34546578b0f14ca2e642d185bd07ea43745b7924521521dbc7ff86fb0afe14945c950dd85da4c8c12683168b7b0e541e385bd16de2e4c86e90a89a2b1d9c1d691d91a2943de05b857f1a562d4268ac767075a4c9c68a8b0f16b20b2c14093450cc24dc441b883f0f2a1e4439d9355055134569bb8767075a1a3c8b286fd9a2a0fda100c0e105020b2c10382010a8a061c95c86fd046e4b0c41b4d15a64e4d141e38d1501c20a0416581df0382040490e81890646382473a806b21ee41840fa51659732168c1e286f7106e3fe47fa91b9040a31b45b781870d4a45929bbc767075a4c9c1fd937714ca4d147fb537782021d9c1d6932702de484c8c992ad256e0e5418a822d04c60354007801726854dd605b9044a6e702f414c4caf995e0e5495b53718d1e1bf42bf869f16a1484613a827d00ce418a68ac73d1a2a2ff208bd211022d4dbe01d817ea6a74d4c37d536d8f1a20749aa432d87861e5419647678ece2bd29b5c3b907c544a638e91ce8ecf44a414080bb05a61d9a9b4c4c116f94d8e38e92b6a6c3406c1f1535f8e463bd29add01b201d470617691c0a6af0f2c8035355852e041c33e53538a8a1c1a9a4c5ad0362084a9a3c3bb07862ff2178cff905e21cf45fe516585da45923b3cd050ece1e4414b4799a6461cf411b87988ee708dc13943238ede1dcc3968797064540b61e5902c8ea302ec3a8534587820f0c5ac47998f320a929a1c1db0a5e06fa99cc5af10d94cd681283e08a9f135c2d0854e830b06146065273844a49ca7fbcff714c94cb6006801f02fd4c9e1e583f6a64b18bc33453238b460f14176834125724536352818722994c8632c92b0a63303ec6ff46b589be1ad434c82aca5fb036c36a8d34a2970f142d1914b25614ba677083271e0936e621d8db8a5730bb419f52b3841e01ac8034ed3906e3fd46314e079da6381c1518eeea1f343e4105527980ca06d293ac039014949ce0a78314a4c3001c07a525f80c643e290ed21d16dd3fde52d8ff71541497638e83f6a4b313942b84751900e1d4408b524596de2e5c5cc8b0f247316841e28c63032a452a90ecb2917fa486e1e08ff6861b0c341d3520f9fd231a28fcc06d00e237fa8f5c2ed23c31af41a051db80ca06ea8ecc3cd07ed3d5e13e827500ce3d5a8e8c03b06353fde330873d1fee4ac28e7c6bd108d472e2cf8cbea39301ec61351c58d8247060d883429a57164469551b98b4642a28d9c3b306a20f828cbd3111539434e86986948e1b16bc1ec870ca32b29341a88ad2a31f0bbc18b50138b5e036c423820f200e1964352818701ba404a8c2c6c70e31460e07e8f408c5718ac36451678d3a08bc18d51378c224b6a3a7c22d06291b1611283168c670f5c33282bd0c6634d2143c2870cba0aa2195c0dd05490bc6070832a830b0ddc0c241d383a6083a0c2c2f105b644dc0c282ed079e32bc34786c507720f8c3d887b3047e3fd47ff83410df21a942a287048d8b44dc0c282ed195e0eb40b783150c160bc41e789ab047e0d043628c48830b44dc16d818507721d3a0c2c10105f6024489b82f105b6459c08084d52326061411690f325d21b7c79651679e9a1d3e1f187b31ffe1d3a89bd16705da0b6c178823f18ca20340c381a522fa0edc1f187b10f663fe43b182050b4244da8becd01155d43c61db90f0a2cf0b6c8af83b321e1457e6808ad2a02f347c4284185875a0f548c992ad202e43d40c2514d98da452e7fb8204a29331b490e8204a2631d8c16a9130a26f341457f51318f660f8a897c22320fd41ae958906b12f1352e81988069967155493942f1820232cc39182f08657077c7fc879506561e9239ec5a31a950cb619682a682371cf408d5105989e347a871c19d232932ce88282ed19660f4c16d86f1196a03941f187b320923ffc87181e3075a05bc65783a70d1e09fc37c857303fa02dc14b50e3a1c644a2882cd5505b60f8c3d98fff220a1d3e8c98d0b0e9d44a66808abaa23f0a0414a51059aaa0b6c878d0f107c5440e59d901ca1e31ecc3b190f0a1c71ec43d98ff90ec6341487150fb9a0a2aba878cd0515e9438e5578d1b15fd) (ReplayFast.packedGroup 6 0xb92345c1490d160be2918c581246145f60ee81df155d44de2c9816d272143860cd917c8f771eec631506b869a17d47c8d01b10713e36769901e9f1720dc80f4e298072076a6fbc5f518811c261df87088e7b0f0c39e4cef82ae4dda30ec3cf20d50a0e148830505fa438205cc28301720a5a1a4c38d03f509b61368c488673186430e867a84db0d24677809104da4df45e1426d99de0f6c13682db26bd09b692e833905363c141bf826b04c209b46c98ed11e6a3b8430c85f30e4a19b44098639086e44da19cc2b1055e095412c82571f2238a47c68da90ce6040c7c58df706723e3a9c8c0cf03ed4e3e1798c64901b0dac771434981222f0c67790f724ba0dac78282db047e0d4c1a483b907c61ecc7ff85f5101a296c9c4c53916a1203654a880d071a07e4620529b96c60d345b7525d99de0f6c16d935f19de0f6c90ec10105c91c3e2b0870ea3ff0ef41e28bfca29b0a043964c6586d63192677d0f7271233bc6064ff7879e08fc1e285a318ca45341a04cefa1ee0eac94690f72536497490e8b8d1fee0ba416c828119de47fc8e4529ba53643da7fbc0911fed4e367ff86f706034124396830105294dd67ff938b0a961bea9a4d03d0c8a4d228ffd37523fd4e2e14090490e5a0bf488f5389981a0eac1e5938786f60fda83ed07d1529203611f836910194ca623b9328a70b44f468d42a58032004c07a4201870e0b9c10082a4a707005c00880f8a7031af438c537f88ee15c224ac58f0ae2125427f5235877648d29bec34d17dd4a061e292809e930bd41a0468d87723d22271c4e30d194dee36986df0d194da69b48706a6db161c9b653798bc2179c333430b8d2615fc0ad830a8e13167c3844ff7963a3fdc5b1537782b62bea9b8d0fb206617d29b6c353266a1e6a9b4c84910a2347e8a48d1e854f0e1c17382a6a6ab31243308b8ca6931744334502f879640ba9a3c18d06694d161798342a6470ecc1dc8bfca6433fe47fa8185256203749904ffd86d60d026f0c15f1bc10d261dc85a31ffa0f8c06e87b11ff23fd41028c6d2562061c352865906914c8632c82c4a587036c1598bdca30b0f4c8c252bf8c4e17aa95dc38d06854a761e89348a4bb4d1c5b783bf1731496e11f8348a48f190413d522587a61af48e2c71d0e29465614083b5054a1cb411b82e7101945f61798c64a2cb0acc17242b7874e02be15b80ae854f0d0411b82a6866b0efc355833518c5457e16e83faa1c31eb442186f68d2f1a5c870506b9ff23fd468a839d20d545263b18fff203a0c1c807469b8d361a5c68950fb8b02057c0f750f187660f82835c3c520d534261de8d08a1b31d8c0f74ff78122486c5e74d2782b23572689c6631a4d313e0d6875a983700140bf49798632011c18b4731801e001406a45bd8b460f1410243f5878a313a0c2c3c512f102461ba80908167163c256856709fd024605985bd05f6040492d818505b20fd437f8bdd1fee024426a87311dd21304613473187aa0abc8f543f5a4b602cc0c282ed0b7a405c98883d503ca1c8c679823f18ca0d040d386a5181a1cc41d683f520520e9c14489ab00411cc616c8d1322ca45241dc859f248d061692d80b30b7a0f540f287310de216bc5ee87bd041e061487b83ad18360aac15983a721120bbc0dd4ff7a4b63032398d25b0e463c140c287309837496c398925b1dc60b54606473197de30341a88a948b7b1cc41ae80b30e620f3c2de823f23d516f6624873101660f3c878823f18361c8c6798cf105b20bb486c936b075a1ecc69d90491e7a3fdc2de4c1b96624c8c60d50d9a2be2cc486c90faa2bf34548a4c7610f6234149b58adca1e31cc405982dd1fdd1cc61ba8730a1b340949b547318e620b648788bd71e9a457c1f18d0b0f6643645fa50f18e620b648a490f11a1645f45988a5b16a23d341a8857f24d545f68788d0b0e620b648a483bd181a0f8c3d887b31ff23ffc37d85450afe42a454c50f18e620b648be90f11819452639881848913122491292848e6302cc39883d707524972398d1c524b61cc45948b3114b60d443918f048e63496c8e2872322923c148ca8bfd22be1cc45eb519585b24654685929d18360d44550529d877a313c3d8883726d634bc60951959a260ef462787611a0a465456e528187c23fec8dc525b816649161d483c92575471687b9193238a479e39191c98ca63cf28e2d0f7075a40ec05951659a022bfa8a4c2d926bd44de8e48a948e630dd416383b926d61ec43d98ff51ffe1cc437d85450afe1c145fa86a502f21bbc132831aa21f0a240638cfea2171a3c92d50f79a022bd286ec269063543266848c44a0fb06340c48b54a083196406e82bea02f06b49404ff78c06193a7a9c175046708cc18d4f49a02e1c1a775c2d9052e355e88586f69a9f181c32747098d561c226a3c2ed0d3a1a641244d3b8dea432269cc5db0c9d33867fa9321077a077c7fc8ff512f20cbc06e87a504fe0b024c9c1ad034e0082197c3bf0b4631b4197820492331bcc6a740438082010c18d484d8b1e41f23ccc00501f102ce1ba80b2815f02bc8f34797a26e0f8a3b3c1871dd51d3e2c983ad1ea50fd61d681750e9d080611b833e81670fd43cb82d301661bc43b383ad03c61e642d783d92052342c9598281221e08043c6891918091e6608083f505ca1e5c1698d468f1b342c1d681e30b26)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac0928deb0f0a3832239c40b003e003401b8305239a1dec41291630d2a11cc7204269881609a43738f2084d3500c21e86e71b261b5c37186ed1e8e3d14782826904be3b4477092e9006e44e433791cca80710243738f12a803120c9d486e727ff102c20493ff1e0e10fc78553ff8872111478b53a98816102478984391e4136e62248db88553007c00a800d00364ea44df82a8a7531024207858f09fe053c669d033203926fe9d4858492ef0b6c1f345319102348c4bb44838a6226ac24189a5a802334c66a85c51e59265e1708fee8a63263424189810b0e16e42cc852d1349120e4c08587090614c4296853b0a8214dc4df88b3136e135c49e45c58b8a1704436493d98d205643b287e509d914c62c3919b0ffe14b4a0343f987520fe2241c981090612c4a018531132e161c49e898da3361ffa49ed4070a46267a298c4b10a6224f44c64997936e265c2c793fea80726042c394030ffe14ec2968541280e22cca05d03318d1501ea0385b6a8130ee41f0493d8b164ffa43ec87d012224f2a03c5991349501625b89868907120c6a55033a066407aa01c7631ffe4074274900ea803171c67885c70b7e170c679886ca7ff103420484a7016e352e6a5901ea7fb191432382c0a7f7040c03e4e01809e042c22580809b3719b485b8e0122f101fe028807e9b2f366c6cb53f98af21bea9fbc3ab18dd4fd625b8c1ca04f409c80f53f388aa46fa9f8cc2518522f6491c8b36a7df0a7c3924d4d864214042b24d4180aa009c0e480829a7b19846144c5f99a2110c6294c5b98b6317c2218d3c9a63350469884391a99479602881c723c900d63418034a57f1bd4379840b257d4fb60a181cf03754fae01281110101337e66f86f51a9d479622491e4a24f449c9ef53e98b8e0fcc3914d2d8c1a321a694cd2d087e11146944d2d9a7a10ec69653e78a2e48528d6c45d235947be8ef84c723dd4f9685a803d807a09d29f1c05b22ed4f8625b93b0a7bf17c421d9108a7bb0eac0fa4035860e00d28e3c58f238e13fa9edd09b21e14f661da82d107c5423e330908ea7af0edc2ce90a0a6c70f649b153d5a09620b28e2c3cd23894f4e2d483cb041d4f4606684a8a79f018c05253cd824e13528b6c02522d94f2e01480808db31b4436c8f04a1ab188c86a53c987b2083a59dcb3b1fc94b2e1dc859f25964daa9e3c2e107f51a2e1d5868aa78b04a425453c3825e0fea60dc01118354f061d493a307ed320616b8c80a77f06241de8d7ea77b407489e82048f371e6c89e89c8a68f0ba49a353bb85ae0f8a9dcc2d724d349a41f153b785ae0f7a9dac34d07bd4c9e313842ca1d70a048758cbea50717d434992829ec70f0c4be4d9b9b3611242218f62a3d70d848f5465783c6195a6a4c3bd1a9143861b490e098b30eac9934aed8af22bb2271c3ad18b110ae019842a85ef0bdc271451b80e6146a9d9c0291d8d1d2e030874aa3ab00dc8ea4e0380d6380a8d4c63b23514ec62bc92dca56b01cc95a4b67877e2d9a98ec3b3263942362cd908d0b6d3dae28b8f6aa75f0c5c8e98314a75b166c2ce859916ad4dde0709376a757166c2ce89f2a75340cc94253a7876e272286fc0e121bd3dae03984329ecb003c00280d09b373d9421e8f6a9b33166c8504d979b36365c21d8d98a74b17442195253a4a6213a9d1c39507160c5a9d0c5bb21360f9a9cfc017001203529cec69f09fd4e6e0a3817ea1b70ea486d4d2b875a34aa707c4dd1c1d1bf60f286fca73305fc18d5397816e07c29cac5770aea300a9c9c0550f8d43d602190f48bfb17f430083169aa7354c20f48318bfe108a19bc3bf10620cda9c8c3b926c14e1e50182c914412ba62bd85770aea2ba24bec59b12f9354e1d68175008a07d2087c10f1aa54be61d6912f06320c5c10e8bf8a2ff164c2525065843a45fa737c3b3213d386e06580209c1f0bbc70d4ded876e0f8a6eec6a1062d356e05081389ab3010483246c387a61b0c7a441079ab6041c6f681031b0d041e083810b1ab1356e7078ddd0222356a6bfc59d25f20812555c0bd01762aaa089c6f105da39ba087c1131bda043c6c34113822604546ac4d539dd2354c6bf52b98bba139283fc06b00da4ae276ec3ad03c640a483f83a685430a8414e8edca037406c1f35361a6c21be23fdc0cd0ff54c761a8931c8edb16e43b68206a6ef0f0497d52f18aae0532930c7dd0b75046e08d83e6a4bb16642824d3f801e34fa90ecb3b0b091e3e944878f197d476604e92f0a1ef0ee41db8b58a1930e2c38a507d997e40c49424829a0621bea39ac1a3048e0d120dec2d903791a6e83e87348d1716440fd42a58756476207ac2a501ea17aa303c06324c20292209c36b047e466442c41bd837a3bd217ac607046909b663f82350c0e12920ded21d04da0f5c161868b24ba06f45f78c0d1e9a0f8c3d88ff921922d2a0dec26d0d7a0dac90e92d7105243dc34590ab037a0f4c15891eb1ffa0524111838d05ea104c0e78fe68827199433181b71fce00540028413030618fc34d86eea43b487492ed0f704da0eac1e693868d170b643458ef4a2cf0dd48b351cf87b2473c16181baa25b10dc896468b8d1609b4080925c8d1709b487b833b87564c9c1b7884707564c9c1ec85af041e0cec5ee80db03c61bc434582b68f33001c3cc535f800e001407b40f58826006c07a525da586) (ReplayFast.packedGroup 6 0x4d92205c5e50bae102c2048cfd0ca2190423a89671d8e098c2078d439fae3f3c33a8f7092cf102420586410bca175c3288cfd1a863edc7d08fcf0dd61b7c7c489671fb1350e2f285d70ca23f6a67ec1d9280a26aa4c8c3cb01fd261e006801b024203524b3c3050f89256e2cd93b092a71ffc7ff93f892971bc44a3c1d9135626c447ec59b11eb15e499c48ef887e112c6d548e98a66060a473c1d913552376077929c9197261c2598980918f350c9d348bf9f0e3dfc21d8f82915b269498b488b9b6e222c6e042a981de0aa2451c82925612186206840910c1227638d85c891330edc9dd488b8876374a443c5e50bae193a43ac3c5211921b697b92f480b7016c46e440f8bca177c207866690c3164c8b146af87560fca207c1d9135600d600f80150f0a00d42d783d9081e1c748e7440f881e25b2239c0ef17b9103e207803523f615cca0387ff1ffe1aba207c03507b216bc3c2840b081e1aec28f81b110c221d402d8473118d218601a852d0de216bc93f9405081e102c35d851f03624c043c285b30b76202439f84cf110e252c8d988a2806b00543c2801f006a06d444e88ac806b1e142f285df003e00541e986bd006a0b0c38981b70ef619aa429d3a71ff64caa3bdc36b25ad00d647788610f0a00d447a83ff25921dec9f0899112cd1dee2068409019a164c25384b1276100d6207840b0d7a16ac28f8187001a214c00f87850a4a060c36f86e70dd614b437885b30812222c3bd8573259216dc3fe8ff910da49fca0284cf1c863cac77d8f091e52221c01a486d91de232c7f188be8ef7102c204886d1fce4cdc3bd488b8b560f4c38c838d068217942ef913e910f4ffc20584091e123c5421d8f2290a71e142f285df003e0054429838b11321af41b089cb210606dc2d5913f0e3121d602d888690a71e14477801f002a222c43a85e5003e005400d83d30d7a0d844e5908305da06dc29286df06320c5c9a78853022522663c288ef003e005443ac1b5113a21d2445c37511de1e1400f8015113223f41e983d7036a22744458015003e06d427d8e82913b102c20788e891331e1447788fd07620f4c44e88e7113123a62d586bb0a3d239e16388e919fa239a474c59d0af2427a44ec3b1113a22c62bc93b8913323a44a3888f8af24efa445c01f002a06dc44e888b11622264447819505a23a3a27dc4fb12b6062c47348fd8f0a007c00a82c3036e272c456c8ef10eb4b2447a88ad11fa3fec43a48fd92da46cc4a94875a15221d41db894691df1c7494f886090eb42a44e4895a90c32184261887490c3218446ac59d2761218643084c325924ec245fc05b117d0a961bd871d05491e063c080da8a9f0ef40ca854e84d310241348f128f0b422c46a87850a5e4e7447e88ef275316649f0539d8af2167499cc73727f1267e1e6899ea2731c74916508b91aa44e41ff47858bca177c5ee87851f6b422c06d48d591aa4c041ec85af0a8216cc26a840b0812083c0e888751302130c7da8dc308764cbe2218daca1470ecc85153018dce1b5c423499f8e3a4af246ad32f259214e44b68875133e130c1e6871d257a15d498088d4a65f23d429c8875133e0b6c2ba91129f6b102c2048f931b723ed28e7d1cf041d200e3ed8802a65b473c9e44991876e15e44c888a7031635fa84dd09b07c147ee0f291fa9e8b412c634417982f23d12974c3d90585232e02d88caa593167447a527f83c6164c43652618b1e13fa8fdc6f126711fa687d87e909dd47ae3498e4a856f0be415b5163819a129a89cc5e50bae10342048593019a193c2565025831238c2807c281059a49327a2c409081e16449ce4f1d8b2603340fe4deb875237aa773c3d926113b962c992c893970bb41e989ca9db33be46c084431df93b5e21e8d889d8b08fc96b86d704f13b0e1ec8d448eab1d542fa4e0ba04a07ba6f5c2ed06b60c626f4c2ed06b60f1c19f49b787964a82134c40b1e4209a421d8f34934b412c2dd48cd87864232459c7ff10fb3ffc2fa4853847e0a32412c3d323d5201e2cd927e8f0b03bc33547818da234d23bdc05b11991b361e591fa86ab021c193878106a91a5615c80f88cdf0f5498446158aaa3f9a2e2d261108113ee0c4818d11f9120e366871288e70b0c38e852d1196233425e835127b616ea1ffc05b11a90aa61ea900683b314ec4c0840b03b1016e205848300b607660ec83ff0552333c21c89a487ff102c668843b04d23362154c5c5275226920ecc40919963c4c66485c480b7500402d898d0b75016e0ec84730812102c7838483280209a478584431b063c241ff88530c2a21f409781251dca382c02d80a7013a22cc33782a91c7e00b499742a989061024239840b1e0e09a478584431b06185443e809d03d64cb427d82a88cdf1e248b982931dae0944761461588e610242058f07090609a478584431b0607ac17d9371136e19bc30a8e3e8cdf007c00681d502f918560ab853911650766239840908163c1c241940104d23c2c2218d831e1210dc00a800d100e37a43b1876b02561ffc4219159014a16ec8078e3f03b221f41838ef688e7120c1348473087617942eb864f1e5d11ce24184370816500478a82691e2e3c842248d8508161b4c37586df1e3e3be478e86830c2a17c40f5840b08e63b1413182511dce3b64337840b002a00348ac90b51c820d5c73b466f8816)) (q (ReplayFast.packedGroup 6 0x169c38f83cd0e29356670594089a8f16a43de4d3d87724db2698c5a9228a003410747e98b02057c3f44a538606294a34ac06d0d291f06015844700a61f02689c0a900820032681d00719cf0e2c0fd4cd587524aba124c5db06c20bb42ee85d10491318635e8c608adf013c2b74cd180de10ba665d17321964832660c04f004a4fea65ecf2b1c2a042c6c84cb98aea16da653c6f107b2408264ac4d70b32141a648c58b09961722006c00d2011322e00693f698fb003497c4c6f801a44ba62fc00d1db9316e0068d5897f300345fc4993801a264a629c00d21c52b0e0068d4694df0034689478d801a1e324e1c00d191526f60069096874700341d149ab801a31ba3e5c00d0f952646006934c8493003412446bf801a1afa4c3c00d18f9248600693149033003482e47c3801a380a3a8c00d235117ae00685ea8043003401047298c32014c2f980290e5245e43a88083069e468c90047518be6445a394c6190be6431a03fc02b087a01fa1d0c053071234a21aac5ab0d761c42183c06923210a1608590c483ab0d8484141cf89f2073c760408789f2420202cc059060e261c64a81d50c6e33cc66f8275010e171c9e64087997a1b7c6628ce713223354037844b18a6048c8d69159194e0d5c6484059930e32540ea863719e6337c13a86df0da6337c04383db197a32e46628c7b19da29bc02c8354810f0b1c36f89c319be0e841c9831707361b4c1a086f1197a32e46628c7b19da339c10b861914de01641938683010e2e6c4908ba10f064dac83c87c30f6647341429049005e0a5a183c1d5192a261c679830719be32f465c8cc518f617cc02c88190e510c1e4c38c9503aa18dc66f830704f11ca63698cec860f261c64a81d50c6e337c13a806300f203744c3812322b2337c1d08393062a0b1c2ad8cb9198a3f9c648830315861d4450441d5860e325431b81d5135633020eac1d513790c1e4c3872918b633cc36f8cdf07420e4c18a8307175d1ca6679898719be0e4c1d082570e521f1636f83168e5333cc4c38c9503aa1ca436f912319be334465c8ccb14de1f12394d12307360e8402484f90846174439490810022050c83186d306851ca666f81c119a232e43948c5298b732548918c5b04ae317a62dccf3192a448c62d85c71321316e1c9898707360fcc69e49bd8dea1bc4992499199a210fc66a41d583aa095c2b181d519e6325489182af07361bc411f84af0b8e14a48038c5b27e115b62bf928283ab33cc4c38c950482090c68183a507360b04698863719be09f41d083930dbe0c5c2ad83f30ada07548ac811d03f606042998d3c8adb00341cd898707260fcc37986f5043e17ac66f83a119e61b7c18b8c95224615b42ad83071a7a14fc29989bd0c0a00fc0528991083d26f631b89bc9a7b33cc37887229a630e4c1cd86f127d1340e00686f30dea087c12185eb0de240d267cc03f083d12be16e8722839b050c0e6803b095d336639f8ca1869a43c2537ca6f1989325666c86e719e5324e1a8928094df0c14673430799be29bc67c8d03060e324a537cca1060a0c2464a4a69a6e22ce2529c1c514d2294c0ca8a6e937b26f45d74d2980a64f2a67ec0a5007607f2671d0bb07bd270e66f85f30bde340a4decd291a6126ae671867519b1264608e84aa930f1bac6794967988e19845c549639a7a2de24a3c12b24e9250e1a98852923b348c7fd873c920f0b6c26190a091cf0e741c78314917300340628e1a9103003406491a48f0b39d46c081c31c79194600491188a6312f49fa41d9801a1b0c689400d83b226ac0068785128d09a61af91aa82f30b541f1405b81de4c32006c00d11cd00d626182db2741003632888fd04d2003401a88811172016c2bc82db2226241c4b387fd10121fac39f853123660f9c1f1891d12c60d2c1a983b1128605e4176823f137a31941789083030e270c3528cba930343343ff496d8af20ee42cd909e9297387c3ff48cb86a60f82453c3d5244d0ffe360877a84d300341ff81d9135600d4391826890c312f49298cbe8bcb16b415443ff87fe239a2ebc5a70e210ffe4c080350b660ffc2f285d70caa00343918f3c87ff0ffc26488608ca300344b645b19b0e3bec0e48e4285430374150401f878e007a27dc35b210510362cd8cbe88170f0c84744099dbe3cfc1518e1485430a84703428d829e07ba006c00d07fd007e1ad8758802b0b74357400d802a13ec206840b0b260eac00f800d1fce060c00dc3732489005627d928f08120764206840b129649fc26a85930756179400f8015001a006c14680f91fce060c2d885ad1d0a1bf40dd45b1935600d429685b089f7076420484fb05c6134a27dc1d90812133c1d5924f03b226ac01a85e50bae193c20684090962007c00a88cb0a5a194445381bb1d0a13ec73e48cb88160eac2068409003e0054006801b130e4f740c1837321b626441f9440b919614dc20548a7a5be229a465c537251e232a4d8c3c321d510362a0840d119710240ec84d4881b48b41bc809d05c6175c006840d2516221e11a85df8dce09f2206d22d0dce0de404e82e30bbe175c00a800d04fa09ec11a91ed20c5102e20481d9099d102620588cb1362102c006801b01a21034204888722fd26c6205928f07fd259e32885b69197102444384a88ca3166c4d8440f87563d42205c1d91356102c4658f250bca) (ReplayFast.packedGroup 6 0x4e4419fc2c70e79036629f83db01a623442f0821f0016004c00e85e90446006421486c906c2436c1c5833f036e13a406c80bb018221fc3ba899889d30f6c06988d1043a13a206cd0c7001600643ba80d91bcd13a61dc858709d110a61ed80d306ea007400983db01a61e6c0dd88d1043a10a44ac89c10b0e0ecc274c4e92216356241dc5a9041d10a641d895f085222d241dc3b9204d1e6e10f836110f20d12244c7b11ff23fd424447758016007410e8fd90dd614cc36f93988ed31d8c98b473da1160b5c776430b91920e04185471585d20c2a36ec21f04460f4c7fe46558b3a42a2274d35b07c1129699a8c688913061482092b08867061c28341b58b361c1a068c6db108d0006111821d00020e2c0da8373062e20ec068436f897a4ec20dac48900020f241e383cd076210cc25281df0b3a06d449f895f12360a04174872d0ede495c85488b4836b1294219800106de495c1e383c912160f2c009801d036a22340c48e8286df1224252859d197e1294219848900020f1c427877509d20dbc48f44e9909e1dd439e88491ffe1d8c00083c709d221949429257129a22549479317118913a642481df00020ec4174914c894b00041e588f0886700041e483cd0796179c2f085d921ce193c219890325da237a219c5e70bb2193c2f0800121ce12241e483cd086624fc97689088867077c00083c9078e0f341d8843312be246c17493f9050242e2219c5e70bb2193c2f0800121ce0f241e3843325da242a219c59d03be00041e48433121d122607b800107920f1c1e683cb138a23fc4ae89151272077c2d1843385d226c21c9c76924650dbe92b91b9112100061bd800107260fca068c36f2695000600080d120510c167a78f61052637d2068c48907560ea41bd85e7043e002c110821d00324d2c1fd84330dba3154068811d1dda3bfc7658edb1e720aec7088305053a2422244c21f043a0dec13944338bce315410e817da12e37ba07bc0d30e424a7c069853f0bb2002c009801d0bd212241d5817d0a6614ec35180a501ee108c21984a500f6216a252c00b0032034400e817d1122215444190811bc222ba244c53f00160074299848903064992244c01d0a7e002c0be80d30e4249242ec80130bd2087429985290a761a8c07b81bb084602949e98433094a034c390853f10c621543cd885c81a725a429f85e70bb2002c00e85e9043a13a449785330d46060c0698ee50caa391c76583091e71034e29f84e901a6122442a44e981a614fc2ec800b003a17a40be85330d46358c42d8715118624cc0ac8c6911361d8c91784e90f66242449f82d126d51c5638a815b02ae235a38ac013003a392c34989b90e36318438a81b512aa409447b485b90c6216c43b815723d521e610f8013003a088c0db8caf037512262c6800b003a14fc2998183103602dc29d852909123b94431887726b221e2244c2d709120d4c38885f5250a2622388c83f10861e4439f829707060f7a244c933124e24ac25a8411091113a638d8714894b01ec88a8890886708746c18d5d1afa363c274893281ef002c00e81830bb217a4351889f124e260c0ad91ea81a7034c080853f043e002c009821d0dd614ec37380a504f1034e299810101a603dc2c680190ac214fc2f385d90016007440d864f01aa16fc252853b084503de2c6852903c614fc005801d0bd214cc2e48183103613947f38393212615c2069c0d30a6614fc38a801d001605f46b180f71ac2393a069c0d30202007429f800b02fa17842ec80130bd214cc294853b0d46358c21980a5084603dc6b08d271c961a4c49340f792de26e449940d38a7e040400580130032169c38885c90a76162c05280d301ee041a6b1c53f1ac622ba388c53f0b4e040400580131da2131c05287110db61b5c83247118bce17843884ed18202238629d84d08e2b004c00e85a926591c4638a88e10e2122ee7688f05060622ea86fc6611fc134f6239866b01b51e6e43c885b0b0e1e6c1e283bd10fe318443249b991ae34f44dc4ef18e364ba26b5c3cf264124d61dc88c892470edc46448e187ae19aa464d0df0be922ee1828ef09137087c6b18d6b0e3622ec2c093711246238449f83b70b4635649de834b1136061c0c5891f22a624d245dc8c911760edc71fc57f277135ae00e800b02fa24bc34985d90bd2139c3518e6c9ac722449b888829ac305640ad88c29abf179c00c85bf24f5349e10e8d2702b6357c720843d1c7d357e6b28d631abe10ec6b486ed0dc635841828d6a9a4f218c461807b1a4d437e421873f1195226e86f834f069a226a86fc89106a2248a86dc00b003a088c10e8317062a1a7c0bf50c781a2379a862c7b10a8a46ea85dc59d0b463122081c1031b25425e76582931dd9422e2f385d90c9d420e1c5833ea10302ec441505d937a2f72749c4bd1449394626189d29c6739446ba8e93039238ca728d05d1ace071c728505d838a070c6d250218582264415d486990d20812804c2ed06be0c627f1c57f0ead3f662d48c909faf0ed4164921c91b30edc16788d921bd3dc61ea9144897f12fc2dd4f5187aa03bc1054ec38b5e3b0a44ec5a711393ca616488389dbb039c0064e1b8756163490b8e1b1fcd3b062cc8cb8802b0dec00a4b718af62dc270fd1db001242d270dd3d31a26320a705c0bb226207c2701c59b0aea1cde39b85f49b57))) (q (q (ReplayFast.packedGroup 6 0x43479985f304aa3932127c11d1d9e043479981e1047236442f98e4d049e3d0c12ac8270855093e0868f331c9a00cc30484f7084a108c24d84511e563c7c05181111c2908e6013826b1de5078608e8ecf004e3bcc0c7826b1b21063e0868f33046e009c77980530886112c78f8f2b031e001c002933b03c21ddc336823b0536349420441e19c9a10ac7a184151e75063e6338f3a823b009c1308ef2822b1864084c2551dbd02168918ede804f04347998239004e3b3c79d804b268100b627b91de804f009c70a810d00ee3b7c79986791e560a4c33a8df11e7e02a40908694804f009c767810d1e660a4c6f88f3b0c0a128c0428114804f04347998e4d0c1a042401680271be236441288edf22e61e243e7811d1e3e227c7958465101d04260848d9104a204246c8810d1e663b7c8b987890f9e047478f889f0f163caa08ec10d1e660c1c316811482131834025810d1e6639346758ced021204740e481c31e063a041278edf22e61e241a38e01031e3cac21b8443124e3c7c2899214823b04740f084271e3d078608e8437241a1d0485b81090c1a20d444f8f3b1e7e4d44795411da41a1d0485b8ccb1dbe41ec8918f1f113e3cec24c8f2a82231104142410d8dce3d1a051c0771de6028c6f880a9023e32a479d40a381ba01dc67480a31b22112c08886730741028e03b8ef300c6048c234803f00ee3bcc1358f03224242d48ac8f431d020d5c726407781463c7c03b8d91021a3c442e58f33047201dc6c880a31e3e043478885cb0239058644a8114821b04340b08f2a821b043470a80771b22028c78f86771e7e482422f896e82c3043470a80771b22028c78f8459023b225479981158cea3cfa086c0a31e3e01dc6c88069022a043479588951e7e41dc33a8f32822b01dc6c880a31e3e01a408a8f2b0cf24554799411580ee36441498df1053a03740518f1f00d20b1c11b845b112a251c09582bf13f23cec24e89fb082227fc29391be80ef028c78f81611e2204747998115088e3cac22c80771c29045608e8f3302c23c442fc80a31e3e01dc70a84591e5604544a687c11e7e11f48ae8f3a823b058478880a31e3e047433a8f3b0536317479f416180a6028c78f81611e66078489291731e7e38549048427889e08e633c8f2a83c319b44c18293086e1eac6f8416181463c7c22985ff0c4e014c0b08e1508b248247958f3f022a44943c48c871ed60d1c7268cb11d0105860518f1f08a6189c0148f6b1d0208e43768f0280ef0a7408e80771e65047602984490e4a19b44c1407780f20b1c112823700ed028e11280a3023a1bb41638772823b109c21b80a30c46018408e8f11006e10e4795895f04e23c0c0b0878320f247343e44161847607848d8829b1c2a3a04031918121690476051862302c244842338f431c9a10ac3bb866d03c2385408e895c82c3028c2ff8427086e00fc21184e7216a09c489084671d023c0c7a18e4d006604fc0e28160884f187c6c8846b1e56109c788878ba67e3cea213c0a30c3e3644213895912a9187e3c58f2b0c3e25723c5c0a30c4601848b481151e7e34a431287410cda08ec79d829b2281187e05184631e22187c3df8c9d0e973cec23e86528c3f188c030866d224a08ec0f08f3f0536385407e8121015203ec8a3806b2269028e79980a30cf20a4c30f8f2a81473ccc21f8f2b05263ccc1638225046e37c430f8437088610ec6c88f1112be00e424d87310145187e6f8862300c21e2c6c88029130619b430f87251c2a0a6c09080a901f201ac7408d9b0e96020a4c1c0290e820b64040478b8be61e2c33691b522e63852235c46b12df19e4799446ba02238541498df1007246d408e87bf23aa3c4423587ab8f563cea4afc12b12bb0a4c6f84959839a393408287c98dc63d0a0e6c62300c207343c187c922f2353486a49559e3e09c47408de31e05253608a8d2921964cca49fce4d039a2052499cd131c9924be002842e815b02b4249909492570834105855519cd249e2108423092e123c2788570923f002400281ba92370b5c80d86fa92170edc9dd90c5277124269ea931691ff0ee42cd936891ef057c97748d7869a356243bc36110ed1e5e1648796919316bc653401587920052462c3a9136d230e2228db89183014c8b648bb869e4d1a45ac2cd223d13ee1e384fa915f0d844e5489f887e4f8a1d1c3970745226e38d8c60912b116c8c54891859246521ddc3bb20250c8e1dd832287134acc7a5438180a60e22100c38104010a9e1c082a6911b0b349c54883859a4dd243fd193138521de1e78ac28f2f0ed43cb43a59a16354a1d1c3a5074521961db817890c70f3438e82c290bb44cc76e8bdc90b7426c2db48558442088c37883cd074d1226244932a87d708846798cf104460e9c10e83ab07520004460890907d622ea3e2c72301ee0dd410e82230f890a862f385e1079a439214fc2a11c0e384c14f8e04909f179c2f08d3c8f370ee46cc477589ca488a36ec4f10a21183e261908e89d31af436e40d38a52034a18ed01f05ae406a06cc3b72771034e06c83db01a61c6c2d3853f09d2432418e44e98016007410e853f0a6605fc274431da1b6002c00e8223043a14cc372831c89d31b6c367831a885300646a2433f86ba183a06cc9ad11a203641a583db01a60874214868f0636053c80e87630f660cfc9b544298b0e) (ReplayFast.packedGroup 6 0x24e437b830106120a4472381f31bdd0186030805f10e2002c009801901ee0dd41d68c7d242e1a3c05b86f71dd6210c1c1873f2775018601b896880bf21c468088d0806f00dc1f7803d8bb2179c3278f3c806f179c2f085d9006e00f416e805f10aa40a4334864f00c2237c362890280c3158c214405f8bce17643278cdc807b0b740ff803710e2179c2f085d90bd203d401e80e118f231ec814403d807a245402bc4c311a900f639083ea806f17a42ec85e7079617841e480f5079a0a841f488710c9e00dc48190df11bd00de48780e11c5d00ce2bc92688063385c0818df2805b03cc078802113264e3a015c03d04f5000e02b80a70005008e0868f3300463c4401584491b221114795843b1e3e225479f80311d9e098c016403180623c0c015843700463c440868f33088a3cac21d8f1f010a11246c8806900663bcc891812f1dbe456472687a10eee19b48d8811c8067043479980231e2200ac2248d91088a3cac21d81611e3d00c60868f3300463c4401584491b221114795843b1e3e225479f826b005b19d4779402b80463c440868f3300663644015802d00ee1d0a016c10d004600cc01880a308ea3cac7888d9100563ccc7008e1500de00b40298edf0c6a00da016c10d0062008c01980a308ea36440168f031e223ccc8f28e810a2e00ac7958e011c2a020c9f581c1039237c443c8932805b0434011803301463cac0168ef31e2236440158f3300c2017c40a8817209e0d1c33884bb0101017e0868023005a3bcc02f8f110f9a3cca051c0331b22041478f80550145041622b803081f31854107402d805a3b7c0868f330cea3cfc3178f3b0c8a03e415c866a81f3043479980310cf23cac22b8f1f0c2e008c78880331b2200ac8f98e14806f014482d85171d0100b60868f330cf23cac018802d08ae3c7a019c0331de60434799867902123caa019cf3b006200dc1318ecf01f23cfc12b8edf0066043479980231e2200c40888f43020a393422e8f1f113e073470a81230566173407e85af21590446301903c821311bc01840f9821a3ccc0188673006f11bc795403181f2044478f80231e2200dc6c8802b021a3ccc40b8347006204247954031806237c40868f3300463c4401b8d9100562054827867108fa0454779812d09a1045640b8347102619b40888f1f00463c4401b8d9100560434799856f1c2a48248428f3f0c6a4fbc76f4031821a3ccc0118f11006e36440158815209e19c423e8817068e044478f803122ea3cac70a90850c6a3b7c029808102021342088c0231e2200dc6c8810d27263cca084ce011c2a482408840f980463c440868f330be2442431c8f1f010b0434799861901090186029810880bf043408a8f32806f043479980611e3e185c01b8edf00463c44128825b1d9e3c0c02f93df234e24fa02fce8100be028e0868f3300461f1c7884061810a00de01b8ecf00463c440868f3304c63bcc0308e150be245cc33688132401018601b8ecf04c63bcc0308f2b024a13542e38f4680c304344b74037821a3ccc01b881500c100de0118f11006e04347998077a09e1d2c338406180463c442f892008067008c788810d1e6617c43e79202805b008c788810d1e66449c0868f3300c245da013c1d11c3d008e013802308d23642011c023005a119c799402d81463cac03b8edf005a00ca051c461004d01de013846101f2008c03b8ecf061e31fa03bcf2b031e04fc3a0866d0e4a0a6c07c807900ee028c7798f471e760fc4251813305c9063e09f8347102e009c21b802309fa3d0c2f79200827f009c21b8079027e3b3c69484611e56028c65e413f81f2009c21b82611de623046f8802301f20c3c3a68f3a81f31864013843700463c0c3948ecf0aa23d0c70c8813216e10dc86b84511e3d00b607c802d1e7d03e601384610ce63caa019c6791de500b69ae8f3a804f008c02484f924de3cea011c0f91e3e008c0c78e81005a00cc78180271de604347998e4d03c23d0c8f88357027e36420f0c02301f23c7c0198f03021a3ccc726912109ee36448ef84431a821de4767402381f23c7c01180331e0604347998e4d086e11a46c88d41068e205c70c8f430dbe3d1a0c7c18f005b043479985f30bde3b3c0168f42831f03e478f80331e0604347998e4d031e3b3c3d0877d068e07847a191211b22110c6a041e180663c0c0868f331c9a063c76787a120f2205407c8f1f0046009c77991f11c32364421f803f216a04bc795418f81f23c7c0198f03004e3bcc0868f331c9a47c41318d9081f300cc78180271de604347998e4d08a203e4767824d23be3b7c27b8f4306ae04769f38e8081f311440198f03004e3bcc0868f331c9a03e46c8803f22423d0c08e8e8106ae04fe12b8ede823b42d47b5812f0c5a3cac088c6731e7d03e601180331e06043479980f91dbe063c39440f988a2448a011c0331e06009c779810d1e66393430b86190c263c7c76f8f3f08a20934642807504ae0ac47678e810a02364482a87a100a2070c09f8321004500ce0138ef3021a3ccc08a80271de60424726811d1d9e078411c8d9100a600cc0038005008a37c43728f4308561ddc3be866d068e08ec69491750536040407c8e1480670474767810d1e66078411c8d9100a63934019802719d2093c6f882551e86182427b842308a2118478f8f2b047a04441c093ea84ab)) (q (ReplayFast.packedGroup 6 0x23ac42f850509da222423787e688a70984219858b1d0e053c2b784fd0bce100420381df0bd21f8427644338ade13f42cf846b04c2179c21988cf0b1a093c28288ed08be2292219c56f09fa167c13085e70802101c22981df090a1f5c3ec87eb0fca10cc2c68e87029e13b2219c261080e100c45e843327a512162a98401080a1212229c4fd0b3e154c229456f8afe179a2a9c5e70afe0984390853b12fe12c413085eb22c226bc25885eb0aa613f2282c2610bce100420384031d0e0eac0a792130a09154e2e485a90b2e09842f38401080e100c29f85530ade3a1c1d5814f2492141627687e10fd617a428281df0d5623922b7c8bd110a077c2b7455384c2179c0ee855309e6113c1e3836724921a940c392ba8aa71004203840503ba154c27987e50d5613b40ac88968bf309842f38885112e057c00f88928be31a9427945eb8b1612d44c245e9880e10142cf87a88bcf14cc4ce456f8316113a279c407080613ca27ac5bf0b1a3a1c90c81e30de2123405684f489fb14a44d144a58b3e113a130c26112d511ae130872112d5113e203840308d50ff607381051dc9098629f84fd04c222ac22784a507fa162c265889d0a6615bc46d45d98e363f62227c52904c214cc46981dd0b0e1264227859f13650ff646785330932262a130c8ab0a66267429484a504c217644c783fd11d9176613085290ff60eb42bf85d907fa13dc47145d991f6248c49b42618bb214a42528261131e15fc2f0c7fb09ee0eb449b4261a45e16a42c684a50a76100420185010bc2033477287fb0cae340c1c5826101d601242178f068bc3266c48691cb0afe20a22ecc4a50b4e1c6c64889848b9b141c0e283e08b970114405456f893226ea2a8c0590ae113f6439853b0aa20b6c29f856f0dfe25fc455807b09fa172c4a88351023603747b8891101fa19846c68f0104d63bba2e5c5a90a76100c98883d1256610bc79085c71e2913f616d84fd11e6486c488801912a222643d88ff91fea16f463681870d4a1dea2b7c53b05b614fc2b789af0b4e1c6c687852912a206e44bf85cb11560ff44d145cb911223ec03d8351031a35bc739826b1ce915be29d855105b614fc20185a9135e226c38d8ef11e5a0f645ee913501b64acc69f9215195a3dba2a8c4c112fd15361c5921688df1f542374421885a10bc2e88005084113f62d188f289ef100420385f50d26430a279c3ef23ed13a689a83891a7e4252237c401080601ec226442b8802101423743fd8b4210ac1fe93a689771c6c06d44a58a7610042028583250a20fc3ed84a5090912be497841e894b12d44bf44a386a21292237c58308dd126620084070913160449e42f185da0bc2237d267250911ae1f787ed0a0d11a6942883f0fb6122a232c5a90b1a172222fc5a103be101c2028fe30fda10aa22dc2db08b3160c934445792d6218c4d144538802101c20285830f521f5c242444f880e101496a4437a482154a215c4070806062c283442987720a046714427879e08fc15e8489073a0d2c7fb4425884a3eb421e8fc4884b11242218f9c882b1bec2c1857f187510266268b0326e22f3a1f7c405080e1d5a1f5c3cf25a50fa62fa856d108215343ee8cb887cb348437c43a180de20ba1c0c24d1c3a02d21abc5a9043a083a187c59b0b3a2d4a184c9a518d10c1e14480b4854303bc15f429d8e36175a149c81d103e3fd47ff9352805b434c1154001800200b2148c00110b90a160008d1284c30004698425580024172124c0010491093e0008e1a849b0004440423d800222e20ecc00103b10036000800c84730004645422380024afa110c00118b5087e0008bf8843b00044c941f38002314a0f0c00110ed07360008a6e831f00043c64161800221fa09fc0011379049600089aa823b00043e5411580021afa088c001130d04360008920820b000440c410380021f0a07bc0010ea103d600085ea80430004010405d80ba44ea069c1f503ee0e2c053c555041d021635d8d34803b0f0c805400b899204ea000c00b000225a4005873c80270eb43fd400b80260b8c4b4800b014e03d407b810c803342a47fd83e4801703d405385e70bb2021432789a70b5e079437880130bce002c00e801901a62f742c68104810b03d41ec857911620ecc48d834b010a253a053c0f5014e040c086c9a7058e00cc1db88f0814f004c2f385e1109e11cc3358d350da2029a07bc0d30e3603da082c127023e408c40d84f909ea4f4423d40f78b1a078c2d386f10026002c00e85c9025a357c81184f3103503d64d68969077204149bc8013043e088407b86611152243c07a88f12776324c3d88d6b129d03de0868969135a4de408880f7075a1f147a0411187720b1c4d3859b0e0e214439f936a821b26b44b480d307720b1c4d388d10b3604262bd909e820b25a408189ad07720b1c01989a6820703dc96780d2814f027405340f5843e08840778d0c81e74bd44368fd50892372a053c37f20c9028e1d993b8810b087c11191e08107492c94240818786183a03bc3c30af2183a030c4c32761017e2bc90590be900f6174872c806f14442b84013807a017c01b82e50bb2179c3278871058e0184257801312e615e426190030cb242244b885992761004e27480130766253a009c6f103c60f5c81482210032004c0058c5f058e08747658cdb07c649a43d985791ffe) (ReplayFast.packedGroup 6 0x3f9c020855387a20d5c054914489331c7492b4453878e0d8c357440787720b447f68cbe880b1c6c77a4401829201c40dd432f878a077c7fc8ff5065e1e9200fc76f109231b42de86a5030e007a1f7c72124910686168909c814f06844d783ef133a126445584011dce029a1f7c525014f029c1f7857b03ba101c2028ec908a60fba156c2ad01e9100620083ee89331264053450b8b02401a27bc2df263d137e0ca85a110d10ab626f82ac885734d426c85af08561d6a130c2d124d102661e585ad04c21b32047c09921c2023c01044ed843a082a245c5ad021a084a243c6a5238911a606380cf0041115e1a9891a85230f6414844538b32268a228cee5019a164c89b816308a50f961a683e481a7034c985816d02c616021cdc5ad09b216440f1820d200e340c086839b22e110de140801c814f029c0d0c8fd07dd034e0d093092616034c1ca838b01d63f9c978824c8857147c291920884c30a1410741af87b21b1c8e041719a224112053c8d3014e26bc22b8261086e26a40b884b7085505c60b8857908a223cc4c281af1dce4c4442b931d10cd06be89a8485035e063c49884f7133911464c788fb10f612142f089b2886f0fbc201c579098626042dd440182e223ca1f0d28505923e421c2c4e10352059c6ef41718b3a154a053c8d3014e142c1f0817107de21cc21b896b0b32101c2028ec9070a241a0b8c261135205c44398437130a16649ee80b708021014243417187de05c40b684370802101c20184050b323b24663845119990f8628580a707c24b8c234843784c215e42c18994886b02740ed43e1814e142c21a83e10ae615142a58579203210da1f0c48b02c605b40a78401080e0f8427687e10fd611a40b782610ade13dc49d456f82de058c0b6814f080632540c3856f0a0f160449543e184c226d447c85810b9a2f744ab89bb0d560f82245c261080e100c24589b511f2262c2cc846901a6061c28387f12509122e13085e9132a24042f580c90186122c2f389748bd709842008407255a24ec275c69309d64304943448b84c2100420280b70192030c0f98f51122e122c3c992da8bd31664203840308d24ab42f487ed0a0e061c06984f711c517a620084070fc63ffc2758693250a24b2234c0b7130a100420284688bcf07cc2194435814e142c21a445188a2107a21ac5a103be09842008407080a179c80c92ad0ae602dc3d487d7086a122c4ca45e78b42077c2a9843784c226d421b893a88a707ec1c585810416340c0ce845303e5160607585808b9b4c34237858181ce00822b7c40711f215b4471450b8a16029a2a9c1df080a101c2bc8ec88a1714e44ce83ef0b32464c89b8401080624c421b8693198e3334672860923f913f61ea813f041513de2bf84f6886f100420384050afe1a4c21b44f383e644d2053c0a71155129623783d10b22082c80381a70ac209341c0846a88df03ac9834435880e10140ef8ec887c31664203840324ba13cc39c83852599029e469850107de166425283e1014e25ac2008407080a15e4764846f086a331c0e284f9191911be203840510b60e1476440a78756062c0c380a71fce164421988f8814f062c47981870316029c23783ab031a0f2c742820f09fa155411c904312ae141608f924e814f0eac0bb804111f207ec1e580a688df061c0c583ab031a16642828e8511f2217c472859121d2410c05b850b11da031c010846f080e100c3fe87eb24ba1a941b192f28a1710042028577090f12e42db8803090d141627e8239133913f60c3801100de01b427e81831bd2255a27ec401080613e478344a587de100c20385990a0e1ce4400846e890b0ff45ee446f8af216da235c105229d117e39181bc88a715841c043fd81d60ff2227c21d0ac90f861f083ee889b01a49d290bc87c30f8422684e70a0210d613084010806333421a8cc6889b15d42cf8407080a3b22219c3cb014e3a1a1f0c45f07c2241413089c70b3215fc203840309ee10cc76089410d4a1ff43f58507030e06344b083d106c21d621f0c3e111e510d6228854287c30f844238403226a10d47904433880e100c92e904d1d810f8638e857f0802101c1f084ed0fc61ffc76083ee87c315fc27b8261080e100c20283e1124a24ec2cc8cb91d921ff440483850fd61cfc2e643e187de16641f08cb887df09844d443e1880e100c20287fd10121fac3d4873f0a0e0e140c3818d038a0f84457894484c30fbc4d7846b04c236ac1e684330db64a4a219c8d309fa0fbc21985a1089a113c229818b116d114e13083ef086611342d0844f032a25841e381870bce16040ee846b06ca484c1c685f10685113e2f3858103ba113a226c5a10bce16040ee82610be236aa219c8f307de26bc13085e708064f4c0c385810802101c6d586a50a161fb43f184ed02b2057c45592c712610fbe13085e70802101c27e859f086607742c085e90fc20fbc25284f309da13ac0c386ab029e057c34793d311ca37ac47143ef89fa167c2f384330b0207741f7876f0bd21d8423582610a760f144e4844d1142342487d8949253224a2226c433078a13f42cf85e70b0207741f7876f139217a43f087d303d6154c1308401080e100c22684a509e613b403c8187032a1a940a785f906fa076a219c8d30866162c2b784fd0b3e11ac2a982610bce14ec2008407049e3a1c947814f08a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc431861d0fc228c402b8b4490ef1874407c59b06224ec230ec7e1101e068400a87e1167e15e42cd81a105c21f84573861d17c242a4866876e8c3b0d9c30e8f8a90e720a44e643ff86a2246a0d8c1b107fd21c6116827c8b0b1d8c2c2486d814204ea434c98118e9219e6f289d690bf08fc13c485d997227ba42bc3cf21a1215606089d8909f46cc592484782ee05a441ac0e901da0082414c3b32775209e1c6863c9033166c9f04817859a0072380c59b24a61c02259c4b3097228920d0c8170fc2203c0d048178fc22dfc40ac5790fa5204e330908c901f218c61a47e1896e1f82401c3cb06f61aba400c59b16991a86171922084671a840bd82328feb0b8c7f845858b0a2b523e4c4bd16691ebe0e2894a8e2b1c5450e47938f9228e226fc2d90f5d0ef61de84de86170d4c185476d89863a4a188c4c30ed90c36188830c8b9f0f3c2e7435787a20d5a22ac3b70f25113622a844c8bcf0ea42f3433f879e0cfa124c3cf04910eee1ec83ba8fe70edc43447f186d63b120b0c1e302c11fb61da83b9076e2c423f3c3b50772280a0d0c1a10a5a14c23f1c57910b51ca63948a388e5f15ec42d450782ae4ef20d0c1a10a0e1f8c46a8b090e5e2c42283c5070fce16741db87e30af216e43fe87ff10123fe47ff873f040a061c3f68a1b11964a145b488af16b91fb62ce85790b721ffc7ff928514c11f9e0d08b0b0fc710ac283478b8b3a4f82283c1a107264f8460043938b3a2cba184c281072506860d087e316fd068628381a10fc6298c6f2928513fa210c1cb873f26221e2c18447e38856141a3f0c4050b7510ae1da82c900650c2646591b316b506860d083091fae2bdc16487e0861326fc55b41a183422adc5318309171210ac3c58b6b06a2409a0d0c1a10109141e6008507181e1cbe2cd92de8a0f1f8c53d85070e5e28723f1ca7b15b20c242d6c525181116460ac8ba6834319640d044d98b5a13641cd8cf501d60484235439b8b2216b41cd80c91a05141e1cb93110b5a0f645ee91352566039c0d4824d08d630245e986f917490e5e2d68385072e03240618581021a08321cbc5ad070a05d4283810d0b020e5a1c9c1dd05d20e4a0bac3ad02ea07d23f0c5790f351f6e4fe866114711cbe5b992c118010e5e80383970e5e340a3ecc6b50d3a03d23ebd2c1180d1f5637586e704e910ae0d886c708551a8e35186ee8fa7198446646cd8d9a3a521bcc37904f51f3e2aa912a8f9b16ac8c247cb89722eda3e4cb4d01c22e3a3e3c1c71ab919362e8864c8eff079c3bf47c594c6038452c41b3848e06cc8a947c38cc22d323bec77d1e691f062cd87bf9e8a32e23d5c3b3076a27da3d0d11b215d1e4e1dc83b316551e361dc83b5171d1e2e1d983b516d51df621d8f208ef3277c87d8a068ee71dcc3bc843b1dad1de678b84491b091dce7838f0b0886360a071c0e313c627540ab8a0c8edb12dc51547578b3a1db23a9c0e117111d4632480b108f51d2e1dc87fd220a2022178c36105e11d0e36f86eb06311b5636586d506310c3666f830c8e83370c461932f1f251cf61dc83c316cd1cce2fa8a9a87d3056c1f44425884a222a351c5d10d451cbe2ac80b484d306941344729897230d2393cc030bea2e8a392c0a5216a018c10647158972300237cc34f0e291b96008800503051b360e18e52828b005c0a291e88b9f08fc1b48f488803100415d42298aea15dc61b4227844e08a42e746b18d660732356d10f04391a26344814b09c91a461b091aa8ce30f3c94b40f98332058c07c46698baa467a196c66105020cb441b40198c1a14fc00c465f89fa157c0b187328c73067c35e877a8c3f443480f460988d241122f8c06d0a821b9c26a826d04f117ae81885f48b9f19a42e745e9875640ea271c593208a44dc74380c702c607cc27e4405a08e4a1208cc59d1691029e3358d3480332a4c2f88a350c1a029c2028a3505aa1afc1f187b10d9a1ecc3b18d0515e6311c7ff8ff51692046432d865f0c3e168c00c8c6d13421bdc271868317821ac43488670880b0b5444d85e8814f183431c84050be228d435680a70bd61ecc3b18d0515e517ae16a936b0bd5029e2d481e502c21ef47b880dd01e20b5430487b70ea61ecc7ff80a7016e11ac08ccd2f187d029e08c853b014d1ab651a82d50d5918e631c85f08c130f9c9b586088d9b3fd462392b116911b161dc83b317f5187e7fc861f169117a62f492690a8a2d2400c8bec8d7f0ee41db8b568ce31fd433845e9876e17a2356c71b25863bd2202cb8b0be20f6c1728a350c1a0b3c20280fd12ce3bba202ca35059e0f6c1728404814f13046124003814e000a2e7c0a70b9d19c605387f28cdb029c3934669814e1cba322c0a70d5918e651a8de51861184e1db83b5161917c654986130be118d68c681b68c470ea4946461f988e46e45f6461782b24ef2309c613181618345a483ab0e4249240dc8e231d0518568fa872b204515be1d6856e8c2718341278c0a8c1b183462243019ffe1bec18086f68c1f0ed41ee87b327720a0464083018a960c02306c403146918261a98bcc8c0704fc88745f98772382a2f8ca351a022bca2f5cd01160117162e293f88bd30ecc59345e7879a1c74950432385020c8a19dc71d06751786887802089eb48ec90c858d03c61bc42d3848d1b56458405684f5254e15c22b7c58d242e) (ReplayFast.packedGroup 6 0x2daa4a7cb71171d253625b8ae69297166c57b4949a26a2f7407381f3012632d4386894586ee250698090048dab21fc36a493f8b0233fa084c3b505a204221aec1a71c1d06be1ae81ae8e8705ac3a14221a0324ab406480c3044124f6623852518851fbe2818f208d671aac63187ef1975029e89a819917ba3b9c2d786f103ca164c29c8ec3016215c427285dd0bc61acc05345f98af617e249dc42b16bd24e600c89378b320182499ca3d18c62852498c6df0f57464c87a92ac85e3100c21589f50af216cc9dc93f90f56210417887dd11521832497c3b5277124b68888041007604c2495ca7915421aac54e491185020f0491b88b4918f0f0414146c3876e231a209c23f079e0dac35e86c308264b5c1f58ffd039a03a407681490c7e008404a827a9203168c0ca86ab066d0de637383788b9b02740cf81db02c605b42e6489587460af217ec2e305f922368a085d12079066e0cd934485fb303417e8bc291070edc17fc58727710bf617e82ff05be0b1c1a9888d076a429444187b2911b07fc94d8a65196a240217fc2df058e183c5c642fd912a0b1c16f888c85070a0417f82fd05062442446c0e507c61ecc7ff85f5111a24ac1a988831726291c532492b81ca0f8c3d98fff0bea183c5878b93148e29942928943172d223607283e30f6645f44959149111a2aea495c0e5204e183c55d439b87fa0e6a17fd2a305fe24a66ab8294924b36fc6e7843b1b6505361c6814c9247002400281be9243049c5ee4917875e0e9a48ac12317b92256171889490df01cc0db4557800e21ba046c097011a00821afc143219d049609287ef0e1108860f985570aaa083c106839501d61604110814c824b167c0924165a61a067c237835f02c9243e1c69082826f0f44237820b121e04da3c7c4c91ab5007614082cd003a037467b878f09624b62488c2cd255113b61e884ec921f069c11e48738c9212b2381c11501e90a9e7fa87950f4a0a9c381428b81de0b7c11f887308260a841459038921b027c2648132920708f40b94901920640342cb89011719240e550890314b6167c8cb4905895212ac20d84790041240e5328407154124062038c4891f70d443dd48f98d4a061c32c925a82cb039c04e816503b523ce07e8fe08c370d34180861a912b225461948f182da07da3ddc3b90f75225644a8c0c91db0f4c9c048e58a82133a44ac8e505ae2252475c0890041225632982df1dd9173e1b686bd0e6a027416f8413047e438413985cf07d603a444a802091cb2e341da88b682e7027416f813082cb05940b980208437030456e42198432086c3d248e39482065452148df832a29da3d3d031197d120694284810f4d236e76992848107020c181856c877720e43d887950f3a0eea274c3d924161af427448d5913613a2469c79517ba037488346118c224a22468c661114518463088f28919f06e474748cd952e29dc3558a92918302b454b4115879e08fc1b581151e911fa634987e8917b25e49cd48b1875a33ec0b3824d03f510a6164834d05d210a2439c2df10b10ef61a683bc8a1f143c5314867948a29f40af8a6a8a1f198454b44f5952a219c32987211e7902b66d585a7091a1bc40f1858d243213d48b080ad0a1d219e54a8a8d10ce226c4338a7b10e64a14421873f27b222c445e882914bd22f6917882914a922c6421873f113121ce4398a8c89d31c6c06d8ef10b1a13a2439c89b250a210c39f8de510e5219e4588aa115062a3c94288430e7e4f6453388b7076e29749178866917301c413c48b1916229ea45bc583277122c6546858311570ee49dc44e98b5e0f6437884e88dab0eb437883d90b5e44d49598bdd1a7e247c6378c5f043e02bc06d86d51a69224e0c6818b164521fe89a846f17ba069c126817582ea1602153c6a5054d21a62bc87a88a8f166c1df86ab0a12151c4be4819a0624fe2202c579080a068461887a992a622a2284cc63031a14223b2c84b0e724002252c3a924910a8e1518e7e824b06343559000820b11bc25280e7024a11ac082838d0192093410e926288ff1d843b2847f0f5110160d08819080a21a49d485af00320aa44494869834215dc434887e915316642db48a5896e0b5c9eb48a187b210043ad489f876a232a449c42b171521fe08c93e0880b224c2bb810110fe12e42cc8404912f06340c589e891274ea40d08c0b0342224c9d48a34912b08c40e648939032222e38e929e88db11b4267488999422fc23f6c7ed119522161858c4a90d31664434447f8fca11fa284c6ab0a112206117811490ff068400c4819a752206243dc98d0b6d20660d08819188d101620285b490f34eb49f0485b8aca04c2348c3d1200e082c2aa8690901f2f149ac8c428fc3318c567469188de12940d3824d103604c401d81f68c17166462341a18fc22a343f0880f0d22068430583b31161182e2018a1083430684407885b0fc24c44305487787720ecc5f44691901e216c3f081a10bca182c43b88b08c1706cc29288b1076e2d041858b16849312f42dd41b38d820f3c0f183ad06c2092417686b50d2206cc69d80f5035607843058f5300420c5c144830c90ef0ecc1db8b2290b71f8457387e1101e1ebc59f931110b60ecc5f0485b8af64ee23d7c57b0b3a0edc2db885b0f5e35fa407c61d0fc2300230ec7e1151a218c3f08c35034218742f2880e8c3b)) (q (ReplayFast.packedGroup 6 0x1db429687d790d200623b6c5b309aa1db4796478b8dc60c6a245c23d0915113e04a887085ef0afc15d8625074502062278080845b0e741c7897882c30dd443a930110ea0bec1738bdd02c20acc7da416185f60b9c3658bdd01e216bc3de8161226a0f543eb878b045a09540068c6f06360c64128838f057a1c2c17b81cc8f170bec1738bdd04f60ae47da46cb8d3a1a64365878a90eb0bec17385b300361c8a3e3c1c50f8d1f5e1ba91671a0e00ec857422d845a47423e7d3fd1a9d1f162b288e68f830e7417688a088030e74200478b839a34d2245c28919fd0e161ea83850e9e04fc887848a886b17542e886c886e31f144e9435b9d0639d41f88e7285cf21a40d0c07703422d243c580770a8e1f040d08b4906b60dc41d484350af21f5c17380b7255a2baa21ac7150af20dc41d485e705ce2344580428d8ec60a3421a435b80ee151c3e081a106b62d2238ad28f00310d6e202835b07520dcc2bd82e785020f040ef901f106e20fc42087a50f223fa417388b524e607ba1adc019251e2bca0d0c52f0f821f3c43a854703424a3c43185790b3a16dc3fe87ff1fea0d6c38a93bf08190d6e1d483c705da0d6c68a8c6b15ed10362068a968e2b1c5456748758f82151c03b88630af20f049bb92fb0f261f6c43a47cf8a5e1f3a422c40313d91f3e3e0854700ee1f3c43181a1251e15e43e9881794ba2ac440b852516a5205e634876b10864fe23e7c8630af21f3a409c9f31a022ac23ebc281059a44349fc47cf8fa6100c4f947c18f82151c03b8b49035e302a3e0c54708561f020d7c2d1035d1f0603b8b2f0a4a1674604895319710496597859d02491d4633084368e2b15ec2ce887a8c3b12f459b409f898627b2005c09f001514c62a085308c1b19dc451459592a63b022a3c077273a2c2a0fcc2d7035f15e4889418f8a06008a03bc1af00ee063c0fc8b5f044205942978b7326c62adc5c58b6b1f1a2e3a0fcc1af00ee063c5af8b7303f22adc2a389fc831f06bc03b818f16be253c5b9418f80ee063c4fa84c30b2a256c5b2459580ee063c4fa859506763404559418f8b2a01dc38a840514c6100c2bc8a0327f220dc4208ff50fba063c4ed88a90c1a149451a418f875218740c7801918c627da38ac5e70b29063e49e818e8c1b27fc3e08a028b2b01dc0d78b72828b44d40cc85af17ba1bc40f2833b0e3a429c84c85390ea2165492c407780ee1834445814480ef01dc5e280770e2a0f0c2388bb68e2b01dc0a28715127e21123a6c2e3205d1c563068077028a1c5494784048e2b2f141e1881315891b5614088168d9b04141fe81690416476c099414580ee282c0a2860d18ee24e2306c077035e2e920a2c14500ee06bc366860d140e2774431831f1469183603b81af028a1b342d9860d0a021b52306c60d10c6340456046d58b6618342cc930515891b3619d8ba48b8b4f9413d444f8d9a07240e38e34828b051403b844e8b771e649e7444f8b8a130c507893f13b9051603b81af174a0dec0d78077174a0eac30e8405208a1fe406385931d0e060c2d9814518b216ec3738279193e3a140388143043a06ea0c1c44f24be3a120a2cc7f19be0eac1e581e5208a164c3fc8d110e9a3a1c11a87cf0ba613540a28537030516ee1e586ae810335ec6d481c51ad901de03b85bb129202022ddc077035e02042f38a7b0bce16ec36a8c0b063e2b622ddc5e7072e149429687150ffe16ec25e8bfe8e2b2b643b18c6918111c061178ddc810302042f38076810306bc040412580c22872040c403143901de0d780770102253c0928c0e88e30b3423841258a5e05941108ad90af62f4c60586ab0cc21c0425e854117fd02060d78077024a020449f8a390a8f31dc00c85992609020603b81af181e049450e857b0101049609281f90817205457b41f987964adc1b890190aaa24c49ab412595b2464c09287d714410496297930f232614bc00c816f19f615548068125075a07e48c993950e2a16d2092c7fd0ffe3fd47ff8c63250a2f4203bc1af081601dc4a7840500262b6203bc40b035e20546078077102a0ea42d98a4f13ae15e4261895312a216642da40778752101449d80771a1602640c78019127a151c3ed8a13024a28ca2a3c54717d615d40404077927601dc4f0493b92aa0ea449d840492ab00642cc806114712546306861d8132187249ec3cb06b641fc983493b95ee02662c98e87013207ea205c93b035e102c4a78a7a881724ec0d7893d0b36253c20587bf1811102e2bd840b097a14dc5ff494f87961fd24a2d311181524f62bd93f910823fa43ee8c69115224f249dc93b127f0f0c409c57b102524ee6808a38835f06bc49d484588a22b12238c59b0cc22112178c0eb189d06be21582f1035e24fc20282210b6625142388ab6928b14e411081e50de216bc5ee913503323ed42ca915b0ea2496249fc52f034106be21582f1002606bc55b8165127e2f7489a870d01ce07cc0498944927f14bc238c0fd07b616cc3918f4112ce0c7e4a9882c835f0bc421581af00262ada0d7c42b05e206bc4a7831f08e2255218fc5af0d3e2544457882506c223b41ae81ad0c5e08f4335831f0c9624fc10e495192a225564168b8a88e311c43ff494f92a6253a0d7c42b12ae06bc292895508e31d8c7f2847114c5255e988894f12a3202439f895092ab1ecc4a8ca632366) (ReplayFast.packedGroup 6 0x616109801b0cde02747a880ef00b6036c0c3819d03320c242bd818505c204e409884b1016e16e482581f0830b006c0c28bbf066a2fcc61b8c110d8a0c6219acc090af60cd441687fd0ffe3fd43b18c6303e203045f1433597ee30ec1d98319869a31c20c2c57b01b608f4099813109620b1c2dc87fd10123fd439f81850f360c645e44185982a06145ea431999421e6c5fb4309958e2bf45688af905d21aac19a8337069a08dc56d82e106f248b2109c21300ee4dc410982b780ee102c7018abc842715d4337809d01de036c15b830904260d84170839d027243ec25892fe86130adc7a88199033a19bc06d805b01de02742ba801b12060c24243831906e643ec3b187b319422fb218ccec106321ffc1dc83b30b09121e2ba8877063230f45dc8be502be235a18cc5751d82427c3ff82c70ec64e5c09842b780360adc18c8ac4856f3d440cc819d0cde016c077801b12060adc562447980362b120a2ccb50b6611e40a28ad888f301dc23c8acf156e11fe1a683e088f301dc55a81d51599105e7fa8c6317d510061a687ba873b31dc1b9c01b17810d8626b87e918ee036c00d8077013a3d44077805b05c2061c09c84b106c21acc5ce436180364b7c5de430986c2303c1ce894500360dcc600873d17a60c245b9439d8cde302a1b9c0770cde2ea21b0c01b174a057c26b859903ba0d84600847f24650d862da87ff18021d8c91943199296027407782e1027212c402f430d90fa1eca15bcaf312962ba44a685b50ffa20247fa873f0fc22b546508ade8513006c50542558d4a0db496b4233846609546218c7701b621842a08c2284ab08cc109807718ee057c12a80db04d317ac65f42558ada135c62342478ffa1fac121c487197508ce1098b89042601dc63b815f25de2e2a0d0c1a10bea21043ee85b509620b8c09d422d8bea01da109c09d1ea203bc170819d033208f409841e1a5de30620eac2c920d507468ad82b683431664579418598c6302a0b7c2df0541025e06584c9012e04ca06ac59906dd00e68c992ad0e624e7c80c855502de0eb41bb83d7030a4d0c01c80d50512459c48c81cd0e2e1b4c38c408d816a023200dc57905f6006c3d481a0830b05bc1d681e305da0f3c3c79008814718344b6401b80364e740c289ed003e4a2c59785792672007c2cc8b4903a2028c592418580ae04040c241d18d8209a20c2c01b1089000e2de8003030906ce0ca87f282f71674400401b803603b600f8f51033a06640778173047a47642d988e48037007c00d80e9003603b45ee41358d321a72076c01b003e0ddc9808fb505660ae413d40e983a244d200dc01f003616cc2a087230ed9010e0dc8e82803f1014021801f01d2004c07640e98086007c685918901d215e49df81670e9e0eb40f182fb05ce04d42bc859d12a622a465c8bf2826b0f3c17683611a76078409a831705120084123888103a903a617d82e7003e010c0d9801301d103b62bc859d1ca24b72074c579277e16740308a128087010c52c8043003e03b4685857902f604644a980e882f7010c17d82e703664fe4421873f109e2cba076c01f0af203b43d4871481db4a3c02188630a4a03b420193aa81db4fe442087dd00c2217200fc0ed0af2007c0218a5902f60364522417b910629ea076c04301da046447a40ed803e03b40bd93f910861cfc44c8ad882f716743d787bf0b5903b60218525155a4fe4420920f168d007e2f380ed0086296454b859d05f60b9c1e493f900c220dc7ff801f13a629dc1708ce081db03b447e857927f221043ee88a9188d03b607682fb05ce23f40bd85250b3a4fe441b88411ff21f7432a8cb917ed05ee360833e81db010c2bc80ed275a4ce2076c17b0b36010c07685230c3a4ec20bdc043102d03b655687bf168d03a665c88a9169d02d614480e908f2031405a408d8992023409c813b01da08f20b5c4c9082d04662cc811882c30abc12385e0826b0bb442b8cdf062d010e0218404816743643ff404385f60b9c02182df0165034637580d081670dd405940db8b36182a059c2fb05ce0584021852501de1a7c1ea85b3016608b40bd875b0f8234fc09a80db21220734380916719324fb209ac5af0de20f5434f80ef016614942c781e5042600843a184dd02d60e3c24a853709fe459c49388750269084e64c905f0e020734385869682f70f5434f80ef016608b429283730e4605ec1ce82ef08020aec10982410ac2008411e80b482f70f5434f80ef016608b4292817b02d60c6c18c838f05760b04129825482f703bc1198c9902f508ce1ea81e51a760c6418b830d051200840458242845b03bc176835d202e05ee24580208167163c20d817b046608b405984ff09b640821b9c37319a9010e20281610b66010c319887b0e462f748b28fb48c67010c17d82dd05cd095671086ee808721c41ba85b302c2010c2c782fb05ce1b2c1c6838f10f61c8c12a8633119213740b5847722ce4dec07a46cb85f60b9c0b085b3008621ec39186cb04a921ee29b876c8d970bbc3a140438d3e106c0bd80430a6e13548e340b3883605ec02180b28487417c12186668d3b1a74365416182c2101243ac3d5057621643ad82510aca0c6a365c6cb039a036a311c71d0c4521c617d82e707aa3fc2121c2430c7609ea3c7cd3b03c105860b082fb05ce16cc43880ef0bca0b7c3c7854290e3))) (q (q (ReplayFast.packedGroup 6 0x3b940b19137019a06cc16b810980362d1c58c869302124d820d9c83502e506c667f88eb026506963e18b0a83430f141e08b76830b3fe47c54179813a13da001c3c50432000a047c6bd011d031e29c80c71812031c56c801b26e22e920a2c34d0365031e0638883018e2bc423c830d113104261da8b0a818f00cc063803302124dc45a3410980662ab207cc1a525ad031e00d8b18811f0db439a83cf03360082041c2d90ea100ce29c808f00663b9c0638063010632d400c859906760c4496f8a2d17c6300c16a90a2818f020c047803300c644d40cc83d90b5e4acc65a8bdd1dce04242c0824d00ee05b49ee80c704263042063c59927c2023c0198063185e020e019808f0676020c03b8cb51dce031c5c581b11815031e0478033010601dc0318599014f14c402f4083811e00cc7738473003216642ba806306224b72031c451029a029a019c03301f2018c0a2808317120f0c2388c2e810730ec9608b948067051407c80630106031c00c8c7726120ec46048b89059600ca063c179011e03e40318083003616cc28080c71812060e2bc88aa818f44dc2c980c682f3018c621414580c6020c51940f980c6023c0a680f9028a12e461741458cde15e44c080db0b7103e60418063011e05343378019145a4a1441b8ff501a624ca031c14500c6380c03b406380c60514041857501f2380c0bc40d3a01a067c1b680d30aaa05b471481f682f3023c2cd801b0f9616d43ff88091ffe1cfc2f4801b02f24a143934179877205e207cc0f91456150425940f9830a0a22031c52f011e020c0318018818f0eac82283cb06fa4af474380f9018e11a438781f3030617c4742406389ae053403b81d5029a44dc2c987d11fce031c1c581f3041643e4031837f03b506162cd805e829b44dc0a681990c0607ca0a6c3d509fa083c0b180f90abe05320a2c083028a06840c28c770cde301c51092c116ed06160a28083030a00620d0c083045a0064984866f26220ec403b81a105aa0c341f141a187b60682116c145010606120d0ca03270e41ac50c41858b321ca402f8184828b020c047852f0b26006426b8145034201dc6078e8703ab053c2b641a189c6303a0a2c01909ae036c89b857507b605140698077171e0ed448393870eaa0a04349856d060624a20a2c575028a17d44218cd917e1051600d8a0f17420b5473740d3a01a067c32f4083811e034c0418c3f011e020c0a28c4327f2105c41b4083811e042403b80d301b6020c0d08269188d020e041808f028a07541168bd307561d32116c57501a6036c228822d0d563d8a116d3e118690756047814502122dac041808f02122dcc1d583cb01f22e3c359818708663a140b685808107023c0418145021201dc22880d303aa084e5f98b9108fe30da0eac145021201dc22881d517d60b241a6840107c230ea0eacb9506322db2041c08f028a042403b80d3010606840d8c1d517d9068608480d31715020e0a2810900ee114426b81a105920a040ea8be101060f820d0c145021211445c78b7f11b62daa0a2c36d0b9904261548f5101de15542b0819d033209341c088f1004102be2978018811f02bc29780190b3202bc04780611465023e297808f07b216bc0578109034200642cc8ec10ffa1ffc3f5876321f605140d841a1811e0f642d780af0342083c00c8187048e3b020d0cad90213042405780190b324c1405780191d821ffc7ff822d015e006476088090e7e0684650808f0c722b3a0d0c0af00323b04404873f0212023c00d8179076618e455f4109811e0f642d780af003628d476087fd0ffe1fac3b181090ef205161078187048504260578a351d82202439f87ff0ec6051403b90fb021105160578a351d82202439f87ff1ffe1d8c047801b028a43ec4148639140905162fa89dc811f051404781a10426310a0d0c08f015e28ca0a2caf1011f02bc04781a126e2051400d8a0b0427166c98241b180364c145034145828a31dc6074145803605143b187ff1d8200620d0c08f0aea02bc0d0807721f6057c3b087631fea1ffc0d8859b077216e459d8677036906c603b90fb0ec61ecc0af81b11a462e3a0d8c3db0fce4e1c59d41a1811e02bc0d0819f0362084c87d87611fea095440342138bf20a220d8c01b028a1d8c3ff8ec1036200620d0c1a126e20ee42ba8e0b0511068600d81450ec61ecc444818580362f120a2d0fb18ae283a047c08f056d04269ec89da811f19bc57985750cde036c2db87ff1ffe1ff47fa8109261a03c40cf90e1011e0da427e81db008e1fc2084c01b0bea2b2c6318abe815f061489c8185015e3b9c61f8145015e0614604859908e604245c4414595e202be0c2847300ee4dc40c28ee708e605140c280af0aea2f74073913503e6024c0cc83d90b5e4acc23980771dce08f40d040af830a3b9c579818517ba44d40cc818707b232d423986f103ca006c76087fd0fd632ec3528d35015e456c17c8916830b0c242bd8233201a067c2cb818506ca16dc14687fe830b08cc1848185042630240ee8b89261a03749ec87b10f661e541b6889084670c240c28213066a31dc61f8213188608cc61788db17d508ce109818506120cd4184857b04650cd619a8c0900ee310c19b834d17d50cde2cd930907621cba19ac0771812077419a8c4b17e610a45c8433598862fac18ccc631fd63282184c21315e1) (ReplayFast.packedGroup 6 0xd62bc87d30069067e0cf91c282130e6c15b403580ae01dc0d7836907d207e4080803504660064084830d262e148c3b187ff049100d60fc8057035e0da407c80350132036c0304249897e30a201ac03503f3015c03b836907d206bc62181f90a4a0dba0fcc05700ee0da40fc8233835e242457b41f9835e0da407c81f9251e28e20fcc2330af206bc1b480f900ae01dc19b889f0f721f7445481f90736311a119c05700ee0da41f48109835e310a01ac36900ae01dc01a833680af06bc01982490212151c5888a510b36015c55181b58af64c0c98b41098492042458c805704660cd41e18249035e06940da88490ed22ab202bc24902122c6402b82cb04660cd42cd8249035e2cbc1a981a50d1908ce1248232866b0cd4124c3730a8e15e4144836506e62adc02b837304920b2c0518b7286e72054124c579021209241b4836106cb055c04f4249835e092457b4361835e2f12146c2cb0519092602b82cb021206bc1b28361066e0da45e281af0fda1ee43ee836f0a460924614436f835e311a1b0c057021206bc1b08369178a16740d787ed0f721f7465c8c4286d300cc0d78a9686cb06bc1b08bc5006606bc4a18a9686c30b2c19bc1af181d0c660d7857b0aea2bf202bc31900ae166c030405780ae0cd60d78b4c863306bc9d5805713ce27cc40c8cbe80af015c173430f835e2e3a186c1af15ed0b9e4fe881503f328e40d7c01b035e0c3417381f908e62c62173c30d0806282a0fcc1f9061a0b9c5d241af861a042403b8b19061a151c0d7830d05ce04245d2430d861a0cd48199316861b0c341888334861b0b9c56c8319048e0c342bc833507d20c3c2d78485055224bc5c4433586320c3419a85af055210ac14443358af20c3406c8232806b0d4c01a4319861e0c3416b8319126e006404286590af2130c8014319861a00cc4e9831186a615e448d430f861a15e40fc845704650c3618682e710d2302a186c52505ce00cc60483e914f50c2601989d285f30b741b19295249d0b9e44588630fad0b2e947824685933d9493a41f18ec607c212ac065036d090e21686310bba1a8a114c86702b61642109c42f242a01bc105415b82ae056c56d40ed8066084c03b80ed14d9084e123803301aa084c24282291dc9084e06a84730592084c47b80331521084e123858f042603541ec85af0de214040198a7b048644a406a4243871211dc38e8d36842703542398033042623dc524421380660b2454885790b3200cc5318213097a0b2a06ac2470066090c9478a7b0486091c772814f25de00cc06a8a910486091c05a87fb019a326423540d58486091c12a84b1099215e406a82d712c6400a165c5371509090e1218033059223dc165828d05ce0c2417c8a76861300cc54d80d50a6e2a2a17cced327f10b9e1238033026e0b9c26480d5150d0b9e17082a90ac215547a880b508de493c0d3821d071e08f420d88a7207e12b2165c03314c6206420642c980662922121c5990066292454b8243276219dc4b6413781de0b8409b42b78ff60e2c77280cd0d990a360198a7a851300cc5314255848e1fec1c7838b1dca053c066850100664bbc12a8cff041604cc2b2803b043909561fe8a90848f00cc2024213842616e2121c8ff152d08ce0198a58845b16bc4764229829e4bbc54842198cc2303a109c3b50ffe347c40442078cc22dca0ebc1f303ad028e2ce80a3276107de1a6926a83b7163c48241d58a7e13a20d9c59f0a11031e1b580c683630b7c20941158baa04520d0c3b7034102661d58098824b151c5b1401f8382007a084c2fb05cd03e60e08404805b17dc01640a788c2249a044c525003100ce29c803280bf40d411a403381f200cc053808900be267c187806080bf029c02f803314662d1c2ce930515e103e6053805f1465029e2a080a6816715d40af809e814f14bc02f80a70112267c2ba80330036006407c93ad024a02cc9bb80150a8d02ce1b78a08814f02242ba805f0066029c43193390b36167440940a7814e017c08440a780be14bc00d80190b323b043ff8fff203e01844ee409f8b3a02cc2db405f8a5e06c402f80890066267c43c405f8362017c00d8089013e4a3c2bc83ab014e267c1be8c3b255e23445c040a78b3a022494780a6813f15e41d5928f133e0df45de92af11a2151a02fc08903624a3c019801b162e2d045a18599013e017a00ec661003906c69ce80890066006c2a08125036644e40d841b394d22aa20d8d3ad06dd049658d80d5162902260448125006612dc1c992de811304940448c00824b14bc29c8125036215dc45241b1824a0edc04481b104524ee20d8c0890b2a30ba092c033169200cc00d8b1901f22d1a08cc3b32769027e2a087c88113027c04480330249028e2bc80a2813f07e404f4109803203e64598ec0813f00cc04f80f90a4e2d1a07cc033011227b408c8060818f0f5c35e863c813f006c019808913da0b5404f84e70aea2c6406386930bea04241f2884110861f7439f85b907ce2004592834b0d7603e2063c01b00662c64044809f0232017a044c0c7148e02242bc80330726006c60487371749022606387fb071e3b940b19137019a291c2c98033036616741db85790362037441a82070eae3fe425887b107c60b1c005813b011249c407f41b199fe06c401084b1011242841638130836700cc0638a470af2)) (q (ReplayFast.packedGroup 6 0x7c600d8ac883df006c57d41e180362e120ebc01b1575074600d8b96837b006c5ba41af80362a520d1c01b16b1067e00d8a3e8337006c5cc4193803630b20c8c01b1451060e00d8b7c81e303c41ab417b8de61bd407a415d8e3605740b8c3d72415057635892d080df040401c4053858e0c12025ced92246360477e84491dee112c77d8ed9198633140298e0900de42142e8842f04f2144c02580a680a73b546c08efd08923bdc2258efb1db2330c66280530f120d1c13c907b240a34b424b848f1bce477466092150f09014e30c80531986331411d8cab05363c04316914301fa10b433580050b56174c05341538b1a33ea049c0350036024c29f81531592220c58e415382a614fc049815d00362bfc55783bd15a50576049853f02a6006c7a69027069a220c594415382a6173c049853f00362bd400d80e505fd024e0a9853f003644d42398bdd01ce075c0498199196a1c341ec81e50de20bf41d781d10f024bf413d415580362d545ac91cb161d054e29f872302a6006c57a801b21ee0bfa0a9c01b05fa055400d815282ab3d44077809d03320674098823d0ca60b5c7bc4153a6aa460a0a6c01b15e9051600d8bcb163a48e45cf414196fe48bc59f413583be231a08cc283204d03b600f852b0031037e00d81bc81b7028c06d80af803637dc5e1408f8036309a01cc0af003f007c0478039075a40ea01cc01b011e4b3c00f837701be40642aa803907aa401c3d5813508bd00e600d808f259e037c00f81e30072117a06fc01b011e4b3c51b408f8a7e023a069c6ab004502f61d980918d263202047c01b1786007c2f4808f006a034c00d801f017a05347a6809105b62ca41a68755271102f600d8c3300364df405e40d3811e00d400d8a1707660d3416b87550a7228ea047c01b003e034c030845f226e164c04780c7221e02a41a440d38036007c069803500c2028c06d86fb0b0630ca06dc8430e7e219205ec2d5017a1c4494240d5885a189c1214091803616840a28bee803f14fc00d801f00ee024403040838036024203bc01b1785007e29f801b003e2e32031c01b1881007e00d8077003e0f6c031845f00c1018e1da8063196a44d45ee818701ba020c16780b902321ec43ca879d0fee1a9469a8659220d020e00d83b5145e285c168858303ed007e00d807701aa036c22f81bd1066007c041805718c621247ff8df68107006c5fe808317e9007e1d5902f003e4c3206dc01b143e28fc8e58833109221f451d40d58036267c60640b980362fba051c01b169501de29c8077014614fc00d83db05f603945a88b0f13e21a4c2bf82cf24da0b941418d1d25ce3462051c539014502ce3298eec814701dc05180b3076e0b6c1f187b31ffe17d45c440b38b422362051c01b0a7e28da04fc01b01c22e3203bc53f003601dc5988b0f1066267c5a88b59010717d42cf87a680ef006c04f81bd0b42020c5ba89131066267c1be8b93173217d41e28837107e3fe47fa879118c631b49588b6f0d4a1aa4353865b078e103c0cd82c700ee18245c280a30326037c10440a38172135c26f9373070e089c0c881550281020e00d808310663032041c01b013e03842d08035133e0df404185f5106e3fe47fa8d49014632fc5fe40a3878e103c16380a28107006c0418c4c81470f040ef883710863fe43ca8209030e080414087ac813f006c50f8a0113e220cc2d0899f147609a451f408980362e3203bc36d034609149754061803628da02bc01b189100d600d8c0c80670e3c927401fa01a15548218c9f0da6067a00dc01b11fa06bc5e288fd00c200d40d780a30af6007c98b87630ffe16dc2cb82a902f5007e030801f006600d40d78a5d01aa179454f401f80ae018403b85790202027c0448101013e0f142ce8033003e00d452185790b6e423497d87fd0e96196406e832f148a09fc91f409f8b3a077c01a829b0af6027c2db815d02a61ff43ff800303e1022600f93bf159d01de02b8033003e06bc044857b0166027c0ab8077153502260d78a4f111e2b52001cff90005015e47e8061006a06bc051857b00ae036c01981af00ef0c7c2928a9e80af028c2bd8061048e00cc01a81af00ae02240ab88ad013e12c40b8813711ba221403b40dba62e055c3b1809f0ffe16dc06d88dd1699036e0d780da811300cc0d78a9b153e02cc46e8a5c80c323f40308033030603b4044418391fa060a0dac0f70b89060e00f81af08062792076c1af0b32242498289d68147007c1864061803e15e4051859b0b6e1ffc3b1806103de00cc68280e280c3007c051859b1c0601844f140a3806603b40d780a30ed6210c0c181af0e6503b600f81af15fa0fa40198a4e80af06bc4848056814700cc00f8319035e4c5c7cf89d680af23dc54d401f8af2028c45580ed00ae007c1b0409b847e190413c90b3013608749c7802083070fa46214171835e0fa45a940f981e2443a076c0570622028e47e8337002a00d202bc3690b36018402b400186d6000435692d680ef06bc60a81e11759015e01a8309006601dc02b8a590bca2a4a03bc369061200cc16580ed00ae060c52b405786d2028c1468308806b07e42cd823300ae01dc0da803504920b2c02b823301f20f2c0b8859700c2092416582e6849308cc02b807703f2166c124835307721f8a01ac035156d092601a8b72846700d414441f9861e) (ReplayFast.packedGroup 6 0x14fc090c7231e81031629f82fd01ce0cd41e58c77042603142678373027604e4077840901fa3ee46e3843d08863e8c7e880451c6d031629f83cb05fa074c06580c503e63a1410781210aaa158413683a683a70cd429f8c770796084c17e80e7026203bc20480fd24ae1b9c0e9837d0a72477c13e43a786fa177c92b41d3924a074c221843d1f51074e7e084491f3103a602a807c81cf14fc2d783d9226a3b9c07492b30332039c17e81d30932024a0e9c451049a49f2073cbdd01ce13cc2d783d903a603a42398cb50e1a25021cdc0ef02e6476411e84ce872f194c2678fdb06e712d41bb433b8cc22fc219ac08f24522ffc1cb8373011e0cd419d8404872f023c1b9889b17b2023c0a082d106e60d4438d83ba86e70e9c04781410cc20e6c1cb8187066a0dcc53a85290a662a2454387090d56167c3b2437386e60e9c04781410cc20ed416883b107be1ec47fa87070a8a49aa1d8c373011e05041cd83b506a214cc71f8bda874f0ec4572839b17be0dcc19a8587074d0ec61d8808f02820a041cd8bdf06e60ed416880130c362ed21d8c39b17be0dcc61083350b060e9e1ff8a8a87370dcc614808f26220504612859f080d0e5e1b98397011e16a410680eb041e0f44614839b0b1a22c42948baf17b21004612439b866a023c2d48533041e0f441d88bd915c2308c2518a84872f023c0a082d106e7023c9148bfe866b14fc04742c581fa258c77741b3901e311a0a0c533245e2e241628fd90ca648bc29f840502821bfc0d980fd1fc214a44b3414182820b147ec800d245e0cd44628373072e3bc455c92ab16c10e5e55e92ab16c90dce5c38ef117050cd691782c51fb2050429f840526b22e3c2f38b5e858b1c840a041b3858a135c0d98141245e2dac9ac8b5f0e4212920a0c533058a0504294922f1715050629f84d7066a14ec2d483d9256648bc53181ff16f20cec0a0857d0822122455b858d116213ac5af433b8996405219ac3350afe48bc3c693b8866b48bc5b942c5a45e2e22155c5d911a9093e39088c4847300340a6416182c20b1210fd291052d07ee20488a283eb0b74044872105c60b7429981f501f6087c1d580ad2492385c07e879303f63d040d2875316d615fc37d88371fea318c2948018843f27f46808ab683f727fc3ed89e70afe228a0fac1e527a616a464183cb1a8a02c479e86530cd2162c0fa84c70a2215420fac58b27a616a46888d450e1e129c8c38669033e1814288817b0ae1067e2e88d3882db1e146b781c91c61013e02780551c5504fe6478c510386329204cc681203d0036006824f01320e5c17e8802813304fc006824f0132194c08084d321e63c92055c36f0df20492006c24f001a006400f81af03f60f2c0b6800d0032007c05581f51a7e35142cb8187049e067c05c41fb801a006400f80ab03ea34fc0b683cb049e35142d7805683eb003400c801f049e07ec0fa81ae83f702ac12780b883eb05b400691350032093c0c680fd081239fa0cfc6ab1176318c42587392002018c685807682db0b74401413f849e0182081c3f10187037c03040ab879602ac1079135049e030c20485971d0a03740068103033e1b541cd4103849e02ac89a805705b202ac74283cb041e030c89a824f0812165c06e84370111030e0558e850796083c2aa9043015210cc02083ab027e0e9c155924e8157003400c801f075606b406193570aaa158c8218e870082087405586fd21fa040c29b9274820706b40d386090ca600340d680c3034e18241278d8b09a63844792810b00c1030e0068019003e069c0d68609080a030c9ee911d06ce194c064ceff1b16072472340c386760eac061828503f615cc0d68239001a00640d38609049e194c6f78cdb1e4a43cc0cf8373066a167c26b8480818706b400681a70c12093c269400d8756003406180c903f615549ab8127249d003600681031d090036006810326ae1554743856502da04b4401416d85c604e2081c00d023e200a006c3cb075607d40fd855526ae083c073800d02da247a064c3cb049e0eac23780c303ea07ec2aa900d26ae083c0738103043e00ec17e813a81870eac06480c30a0a13b21d3c3cb0756078c22f9357041e052400683a70ab63a1a22fc3cb075615542b1877f1d0d115e05c81af069e01da215c3ad1e390ab611782ac84c3075c576826088530a241c98aed01ca098220dcf211b2610f478944179a8619dc33c8fdc88270b2c4518192881f0b3c6848348881b16840c586168037006c49540e580360392205c01b19dd102600d935485fb006c17e4405803613d210dc01b0435100e00d845e87fb006c20443e980361a6a1f2c01b23fd0f8600d9322877b006c7a643af803635521cec01b14b50e6e00d8a008727006c5874381803629921bcc01b09890dde00d8c3286e7006c517436f80362dba1b4c01b15a50d9600d8b9e86c3006c5f3434980362f5a19bc01b17f90cd600d8a3a863f006c61c431980362d42188c01b15310c3e00d8bf4861b006c609430980362e4a182c01b18990b9e00d8c4485ab006c61542cf8036305a165c01b16790ade00d8b28851b006c58e428980362cc2141c01b150109a600d8c048493006c5dd4247803629c2122c01b178d090e00d8bca8477006c5d5423380362f3a113c01b14f1082600d8aa08403006c52641f980362b720fbc01b1605)))) (q (q (q (ReplayFast.packedGroup 6 0x73444a4113875a078c17681130d8e1f348cc862f0c961f64156831682d702549034165899613e4254415b84da111421f8e9682b3062c0c68b2480bf096c4498be48057017c17c802a80bf0d8c9e3402b86c608fc0ac899707920b841f9838f252e1b4413a802b00bd05661b383cf104e4aba08dc6531f110466114815b158104267f08fdb0ce63f7a060c0c102123f4c21c8faa821310fc21d8fa481833eec7cd84451f8502d616d811a8157395c0e28e9881370d441a98364812f08ec18686f90691024e9b882010df20da2046c38101560c2202dc32d0df500ce11d81f926e20c3200ec36b0135006e04b80c1076a0bfc0a680930026342c00d857f0b060c7a00dc093044200cc0f9801d003500ce05a8200803b03041da808d00b606641168659003a1bec4698836803b023411682f1012621fc02d857f15da07bc1ae823d111a076c2648032803704242b985450182024c237801b116207dc050801c821324bc060c09300b6023406081d70442004c1c0865303c2160c1ff836f10fe1c8c20488f281830bfc02d901f10823fa4049808d075e05941c08c6901820c22049c08d006a056408c808d0126016c0cc816b262208241b283ff0afe160c12281090491082698883af06a6183c93587550b060c240f0810989b204220acc119011a024c02d819905060e041239311076a0a0430d82268233024c17e805b011a3b9c0ce409384120bf4046805b0332082c049811902d606f411d81f9050207742c3901f02ae20dc10f9235016e0564019834882d705ac0eb81f106a6183a08cc3810402091c14183b503ba0462105c2090472023402d819908a23b9489a8291123e08b4446820a84730bf4046805b0339082e17e8eec8413194c17e808d00b60664776419d8e46102407e819c83db1504062416b8b0e1bec669884302ae1cfc9ec812482b3132443640ef82ae334a04bc08d0069016e23980ef05ae025c2c3901f19a60c749dc883f029e0d2c1c183b907c21e4414a805b044a0c0c104823302b20c6c34f8304812f025c0a640ef812e02340f681f8812f023423983d501de082c15491e70ac2006c2288ee5002603340b5809721f907b604680ef137e407c6a58269108202dc7f481ed061a31a4141890d018907b623985370035030629b8032811b08e4060808d017103061e581dd018202247c58281246a1fd403b40c18bca11cc1738f8d00ad023680f88411fd2161c1bc81f501123fbc2398f5100b601dc00d81a7035e055c04681ed01820dda1bcd31105ce407c41b8ff5239644a402b42f783f2502c18642bf88820de2150c0e507ba1ecc7ff928506ed0a7622e91be843308643a088c311dd0a2e73e828b1b1504fe64d813e8517070c723426d9d523a8421c8e9a84b7224c0c48b4284a308048818282843b30d43308b7e84331d0410c8447087236ea10ccdaf08823e52109c82b233a175a103c3bd037a0f0414441d3840e08645bb41378ab23af2095c42d0c6218b414e40e7a59e02d6009840480a70eac1f74033803603140d7803300ee014c0a681052622018c9ac82e680a700d41a9831c806700d443f814d0b0e06c49dc83b50111006e00d83cb01ce0bf4062833503a603bc09b837b07e60e3c91e82bb206a40dc4c88f25018a039c00d81d305fa0a2c05a80ef07960dec1f9838f0576094491e9037206a2644019812b08ae014a05ac1d301ce0bf400d80ef018a17947a8828b123e0f2c94f86eb07e60e3c1f6923d206a221a019c335018a039c00d81d3026e03bc17e8f51055215842aa83cb04b6133c05a821308de069c10e823d026200fc25693fd033e199c01988a68427006c0e980e705fa084c32c88a7071e0dec9574213866a0314073801b03a604dc1548597001a084c31b867f103a207c7fa8fff04da20840fb426d8e0e0efc80f836884b70bf477441378bca12c41b98137035e015c03b82e7117602e2109c01b03a60cd407382fd1dd20bf407783cb0bca084c12d82a90ac21554267812b04da12b49fe819f0cce3bba136c12b05fa4cfc63f817c84b704e46cb81310936133a0e9c0e701fa102417e8eef02430b34044401b8036032e20481208037039c17e872304b6074c0628335072e053405a9035207a03bc39182fd1ea21794496801b043a032c04a8130803738847bc8f3b1cd60b5c00d81570475096e07783d5018a0cd42f2869104160e5c77280cd10b5074e39180e705fa031419a88a7072e0e3c3fd82fd05421c8c12d8f7b02df0b5c01a40e7818a0cd407386590812074c3918397002605bc12dc409029a161c11f8035035e07ce1ff80b883a70f541708ff081cf253c0738120833b06647bd412181fa04820ccc2cd05ae06f2073c723066a039c16f80ef057e448c7e483d505823d442f28199027204c46ec84cf093610f47d8419984a208fc12d87c481cf031407387230bca3d4481b854306ea1a7c145862b0aca437437740e79ea20aa428d855f0bca40dc81a80ef07aa1c8c062833505be04e409884cf093602d40658425043a150c17b869f04824fb493040c58a7e039c06280fd1ea206740cc839a818b03144a780e70a7e074c39182df08123d020e9c0c5205a02740e940c5813a14fc17e80e7018a074c07e80ef0cde04e40498451099d074e073853f03a610241ea80ef1ea24c4c09c813103e6032c26741d381ce) (ReplayFast.packedGroup 6 0xee0d4874900c2195c234810d22ca1f4401d8047021e135492386e904ed02f6147809100c2012c06d4097880a0b6c1a992550491024600d804b10c603cc292852f012e026c05e8077077a046c048830e82371be403140bd8136091c18880bd044d026e04d81d4812f025c14140f3836203ca089c01b014503ce044828f00964f643d98fff0a4a02ba025c3750a5207e4025817f023614a41688088809705fc08d8529003614bc02580f301ca0f8c3d98fff035503ce08980f28357407c0a640f38036039421580f282ff012c35a908922ce073208dc529051d012e296804a81e7006c202845905420d441b0404b8a52012c00d81f8809714a40fc804b21121ad40e6863f0a5e012c84480f3056a0ae415891230b561aec2928859089e0904830851f0ace13849cd8021049a0c1a079c04b21121ad40e680f305be08bc3ea40c180720dcc267811a809714a40a788630a5e03040fc801b04c2149460d81ab224641d48a1906f104a1744044817f00960a7c85e812f0252067c254417f8aae005c0bf404b840e00e413d82c7009609441328351006906ae292852901e614bc0fc801b04c200e40d5829105de1b9c867936f0ee506ae130852f0d761494079803907a61d640d5835f26de1b9c3b94291983616ac35d82910f420e2c28f88110dce13849cd936f20090a463d0851f0dbe22f2130c5290182004c0fc415ba3be060a060c52903f214bc29480f3099e00e40a785ab10c61aec00d82910a4a1cac130811302ce1b7c0ad818324f203020adc4cf00720dcc14a86531f423f3c2248dc481830dcc06088bf02b60ca405c429588621934316871904da098c9d142918dce03ca130c40508520bdc1db8261203a1d8c3d9819907c509961a4910306d103ce29486b50b56218c35d86f106aa4b94161839507160e6414880f3052a189407a84cf0c920664426852f09aa133c01c8ef5002609941378c1b275e450c20d429586aa1aec07992e5215614a43778c89062613547ab8039025e1dcc8918278852317f483940f385860e2c1ca92e506aa14a443186bb05221bbc83991d301be018401c80f3207a0e5c0cc93c51ef10a46371831704ca066477a428f90c600d213ac5330b8616fc8f141958992131c03040d3801a14a402981b880f701ec01c40418a5248642028041093a003452c82750642033400c81b9032a1c8475b40418a5209d4460832124321014066923b008200340568019037214ec2998a5900720c840ca80d3086a20ac36b842302b509d60298a768443194c1108dee84db105c7b98d430ce63dd2032c06523b645ec0db40ff834a062c4b34017802e004407f4269896a00e212dc0390efa3c4a11ed05722de0aea10dc195059d086694f80608233070408c41d5844e0d341234193a45e006a0c8c7730071060e23a8219007103462088038811f0ed493440438536027a01cc03917fe010c0c18bae8087023c39092430326010c570819101a207545438c5713a107560c9804315c206446348d05144d064e299808e8323010c8198ae08307023c0c180d100862b840c88a890a6623dc5434191811e14cc390804315c2055c17d80d10302393a0c1c529011d034629f81830322034406f418383060b2c068804315c2161c92b81f505fa23442f381928307034406f833500c103460c1872100862b8463b80d117b20b5480f88371fea318c38e819283071c74390804315c2407c41b8d4b0596161c0688bd90826064c1be8661065e0fd40fa828f1dc50346297872100862b8416a871d0326407c41b8ff52396060c01580cf9a020182021c0d100860034067928f03220b2c06f871d0326486c00a818281a3010c06783ab015a014c39087f917b214a438a8c290d56008c21a85330846034409b917f033e19a436440d1808602b402980cf0e4214a46148bd90e2a1aac01183ab243212747108f37251a258a067c08f23921c84021cbff0073010c57089bf00723072021c0430073023c01c84cb0b1622740674039807230a4047853f01a103c629f871b113616342d386f107b23bc40ea870f0711010e067808f0a7e010c20240d181a22a12067cc29007300e457083b905fd00e611e821b144a023c10d803904d22f64136856f04b6351c7b880f101f2033c5428baf08d60c2c611426d84d22f6416d936b0f623fd47fc83b9166e168c48e8d17040a31b49588b7901ba23e2134c2db26d61ec47fa821b0072318c00c8269166e324c5424269811e086c01c825b0a420e145428c23126a2eba12dc2db04361bfc1ed82e5058908f611e8c1d0772116a11ec21b077222dc511421b8436220c19a8b368437023c29f8a85011e1bfc2948335166e4fc410d88988473169c38f8c90801f10b42ee85db001d0886555885513d5003e217800f00221dd20b6c7850f8e05b20f0ce391c6237ec4bd8e4882bf0784100824702be0c420adc15b1d523a6421d8e9e843f062405c40438e36075429f889b0a522c8402140d191362f641a883b30a5214cc00c885301a238fc59c40d18e360344782421b876e1ec43d98ff91ffe4e9c9428ae3183e1fec009838d12160b5c5d9818706020a046328b7a8417148420f41d785fa07d468581bd03ae006c44183928413086c13441f981060182035d13500d62f7204fc09f014507de041807683e70a3400681f083c3102c03b41db87ae)) (q (ReplayFast.packedGroup 6 0x4140d9402f83260314287804b00d6198406d80d90b520b1c19d835101d62bdc2c688390f6641240178d03016e4a22017c2c7024600ba078c0d9235e20ec08f854c81d7012c03583b505fd036e035804b076a03642d48193058e1334265812704a224840629007080a0f4406d833b043a19841a88c7315ed036e06c85a9024e401c1e884cb099a03148d78193124203f409780db1b1a03ac9f38f1a81d706a40a08f311e1e148484340dba42a247c6c68f1b035205047988f0f0a6620c2025c0d90096132c49082e30326074c07e80ea80970a44171819303a603f406d821501b216a4299804b013a048c13580a104de098c04a91af0422401c8578395062a03c47348e6502be4f9c72f404b85220b8c0c981d301fa036402586e71fb203aa025c0d90a76012a075c6531e6d012e14b86eb01b6085417185870522064c0e980fd03ba01ac16382810476403c80f82b5016e089441b819f026609e460780eb0aba092c02542b5a006375408a8fdc852f0a440c980fd01b23f643298108852303640c980f3922a44d425d853b0076226c07993010a7e106448f829081b703640c980db04a20364232806b0b5214a429986e70a7e14ec14b80131dca1fec372838b042210bc10781cf8246073c0c142978ca600b41348f24842b0b8c56c402f876a0f7c3d990490f621e5414088b5052e085405b802f065604ca159cf131e5a046c79042b1a3ea33e409d42ad9bd2147427d4227844e0ab4785811b1e2d0ab60d5815f1e0d0aae77c8ef702563bf2154c65303323de2104c03504120a1a153cd0102990a1e067814c82af055c0fb41cb80f6072a017c2d707664edc3db873b06721ecc7ff86f7209249ac2a585490f6218443078281116a00bc3d285f705d608ac3bb866d0cba190a10fcf871efe04ac7c14201a1621bba0f8c01b043e028a049c09304020c449b882468127018c049836503e207dc63480610ec2006c7fc828d050e46e4121803b07f9024e049806284733da47b781411b3d089e78a8f0902563c8a05dcdcb02823ef2042c1b5035e021454980bb0082292480f8587106e21047fa8fe918c63e7c53b802b13a502ee9e98a590b42298c16680bb044e2a5c07e843727a60dc41718eee844f010452484050472089c4e940bb8cb212342874085835e02144e980411492407c3908041149202ec41f87912512298c16e90ec810b0b8c042921f03710a862c585c9026e32cc8288049045d0a7e2fd818284ef1bfc0daca97036a06bc0ddc5a70e361014648829f015a06ec149803b04ee4b4444d81b90e361b6c7418ef51e0a0ac4770832514ed0a7e0dd82770d4a226c01d82a10a660a7a150c1bb04ee0a6c38d86db03ea0fea14fc29f14fe29cc52b854f14f90a7e1508883053e242a150ca5514820ecc17f41bb8b4e1c6c2028c9103750a7e4718a4a837700ec00c889b0376237c52c41bb86e200ec44d81b9263106d654b81af07b216bc959820f17ba00ec37884050b16226c29d871b113a12ec0dd83891a7e3f649058cad0d2a052c0a48477036908ee14082cd0c3d06d636d81b48137026c1a4834f04750a5603080fb013e37fa149c2d705b2273a148c1830a66108a147c2db00690a1e1468d0906c9007e00f8018850709ec13e807523be06420adc27b04fa01d40ad41bd85b60b4c0de42778e3605c2132c25f0579098629784ae849b00142114221a37e334409c408b9e5a3c4c0d5811b04423cd202dc02d05be2dfa016c2e3005a016c60383b501162bbc163824c81170b8c60380d90a6614a429f8c3b187a10142bf935907fe2ef40ba8be880b70f0c330808b00b5094606c858d0b5204b40938d02811703641638653052619ec33e85330a5214ec30a81ab02be04547d78db11f2e022c8db405b805a0b8c163825115ae077414086610b0e407c02d883717a20dac1e8804a84a30f0c1638ae7049b161c934402d986a2cfc16382810cc24ac44248fff2092077c1e188d1271a22d414b872d0dee15fc0178685005908f67808d8d038e39fa117c5330a7649ba114c6511eca18d2113c587270a3e7a068c0d1168d07be03d8d6e83af09a493b41138076015a06cc0d905c600d206cc0d9076a075c2bf82c724d1036608981d70afe03640fa803483af0bf4171801b03ae089c186801303dd089e171803505fa342c104c01b029a220c05141d785c60b7c17e82c7044e342c0eb801b15da1bec41f87912512082407293b8844f006c184830d06320c7c1e0845884434c9c79041ef83de220c18c421785ce1b0c05142078aae108a0bac3d108de22c42aa820f200e069c08f817481af035c1104039889200e20eac4c10071073622380388357111401c41a9888600e20bfc4410071057e21f8038828310f401c412b887600e208dc439007104562258038821f41b411e410d801a028a078c1eb0451036e06d80f081e700ec09540db8a7e0aaa05ec10b057d02462f18114811b14643444085a452006a035c1410035012e1e182a6808f077c488403b8a521494147809100c202f497483d9010a012c431930917ba4c4489a806b0136011c01d90f309a61bac77d4047809602f41ec9309051e4c4404d9135012202145ee874901ba018416d92e90d76140437f818102be008c1f38e391c7a38ec3d882170c421ba437082b30f2a391472583af011a17bc34182870c89) (ReplayFast.packedGroup 6 0x33c0808079003e0fa40dc8019075603e40fa8103021a010c65180c3243639d42d082030e3a0c8c19b40f9810606bc03d8101003203e40a29251046503e60dc83e9035e0d6c1a7853724a20cdc0a29359061d01e6067852f0a5a01ec2928311001a15fc04182470d260e7407c8079036a0dec08080c30dbe1b9c16c88d103ea0e047bb827d07921f3a07cc015001a2592075c65300863842067c101019e03b402040cf8a7601ea063c00d01f5010e02181f480df0a1c030828f00c2020c03781af0076006401a80eb051a0d4c01d8216818b005c0fa829b052902ee06280ba8183011409d409798364562031d0a90171007602b80350172324c0514001819e16bc912801d019e082408280350002018468580630b5e23b41b585370cb2025c060400181f200740678209020a018c061822d0e16199433180c70e060e34179800081f3033c5ee801d019e082408287991a1616bc1e882e511da106444682351a2205f2067c127001a053400d80ce811f49d467e40638a7200760318123023e006c03081f902521bfc2d7808f006a08fc16d836b0d7a00ec47680c7036a076400c8659071a0bcc92a8001063e4d64124400186d64b5c0d6863f0b26000407c8469046207f400e915710bd023e00d81f9023e00d403081bd024604a413b808f06a60b94406408f848a04942bf808e8253047c093c01b0e46030a091c01b00c2047c0378208823f0034031c01b029a018c030937103ed046601d840280d701d4156402d805a01aa07ac157029903ce137826481cf162c8c340bb81763e9a058c029267a4732054c0b1015212b206cc651216901ae7d08fb702823712016c02d023605fc6d8402d9f2e07346de401781ce005c07982e3181603d401680d902322d1c29d857f023e03cc016801700d6036444d83ff164d047e0798017005a01ac16386bf16ae047c1a98b1b05be004c58681d71685047e0798017005a0b1c1ef87b31ffe1d549428b1b00262d0a08cc0d901ea0464815812d002601ac079802d058e0b7c1db858d113a0f8c3d887b31ff23fd47ff84150b7a03fc958411981e6005c5e0806b0616046207ac2df01ea00b407980170c260bfc079801715e504660798017187d03d600b82e3181603ce29480d88193360c0d58d88814335a40af8d6480b7028402d81cd0356369a050cf7f1b4a00e47c3405b9b4204547c0404b9d52073474d401781e6036429d8533002e0284329806b00b6062c280802d0096070473e865126ce42bc064404b80d6070401680d902a60e940b38e7d10de012a079c0d90a7614cc0508653025e33e47928f0d035609bc79740a181ce0282078c53b01e1028600b801300b601ac16380eb014201ac02d82e315b2302420683c5181d03c62549051033e19a423b842d053e03d206dc6ed0f15028606c85a70e3632443298501005a01ac0e080d9113606e402d818b1cf9005e035805b0316168428082c701d60b7c00b80a105c6068406d81d32295036e03582e301b6141c56f40a180d6070401682e301b2226c07381b903020464718401785be0b1c035805b01d6062c28080f101b21634171802d0ca6067c26580cd1dca22749a481d3002e02841378431192e3acc752815f1d59005e035802d01b204cc0e080170aae23a2078c0d900d6016c0c58501038200b407380f10b4e1c6c44d853b1922084c0dc80f30c2a3a8c6bc81411d3903c616f82c700d6016c07580f081e703640168129025e09bc8118c971d563ac40d5815f1d3a4fcc75140f185c6074c07e8f3681d74e9c7fc87b11bd9036e03582e301b22b045d6889b01ce2e6c5d390a9227a31a202dc0eb005a2ab4078806b005a0b1c06d80f3023e1bfc1dc859f00b6160c83e926b06a60b7c582411f81e2036c035802d01b2039c5a3857f26b20ffc58f889b162503ce06d80d90b1a01ac01682c7099622740798b1f06a6183c16f8b1081e70b1c03580d901b623ec77280cd023e03cc0b2411f80d600b45a39359163103ce0cf80d90ff60e3c1c5858d09962274772806b005a0b1c0bb816920d22c6459283530c1e2c2c423816081e303ac01682e301b203c4553858d002640ac596812d113a2ccc2cf907d05be2c1a078c0eb06ea03c417680f3005a2ab2079c02d01b20b1c6858153075a40ac5a3814f016e135c2bf86fb107a20fc3f2879109de1a3c18b8225053103c6016806b06ea036416380f10b1a342c8158b47025a15fc44e845524d103c628081c103722a941a8818d11f63a5438d8ab081d701ac01680d90a66502c5a340e78a660362035c0d90a7e03c407983b7036a168c035870510a21cfc16383e280d703cc07580d90a6614a401681bb0d4a01ac07387fb1dca047c1c6838b0dca1bac88083431199047e2658ee5019a0a82079c02d14b103c61718a7a81d7220c52440db805a0b8c59740c5818a046c0bf8db6818b37040e68f9c80d7036429f84048097362c78681411e3100be6c98f1302823c82016c0d90326036c07980db01b200bc02580c500d60b1c29d852904d203ac23280f10dce4f9c01680f101b21fec7728013039e0842075c3b507c6101c3d9859f1ffe407c579402f805e064c07e80db1e4d03160f68a9701b214cc621806b00960ed417f857f15ee0ffc0758bf0805f036429d804b00d619841da8193018a143c01780eb05fe2bda075d31102ea))) (q (q (ReplayFast.packedGroup 6 0xa0400d93bb27721e5c3d9857f016e0c045a38d2b0519010e01d800b1132242c3d887b3030e062c8248fff115e074437b8047048500a600e80010052002c0e0801b00860fa4485800100c20b5c00581c1008600f400d81b907d2005c15b83510dd63a2a021c03b003900a60d88060803b0b5c1ed800100ae00740308017033a00a40008061002e006c21380a28017002c0d740298002018400b8723206a40f47bc400b8052000403080431dca058c0668593226e464c523800100c2005c0058013003602741bf813104fa09ec41a886b05ea477c05440438002018400b80130086194c472826c808700043298061002e3bb4021819906fe004c000806102f2027400b827b22a223948ec404380520004030928f080a0eac1be92af002e126432980fd08123cda014c029008608241b6814d002600040308017005614bc24c804d0336403c11292e0809b00040308017093200ac00d804d23420552026c5870002018400b8499005607ea021c029029a006c0008061073a06d42c38209005623441c040298052010c0da80850dfe0072021c14d00260004030801706fe027413d827d046e089402180770932048400d900f072607441b7819b12020e1c9264043829a01cc05c82e70002018400b84992516006c7c681a30466407c41b88411ff23fa46a480dd02e602dc9188539060900a629781ae80270254009801d0052006c01d83e903721b9c7414013802608fc04a81990002018400b86e71de900a60148013047e010c014836d0036190431f86e70a72081c0008061002e0fec297801300ea097c0264043802600a41b680430002018404e8641002e04c409c84630a5e415c37383fb009b066411c4043805208fc00940298dce0004030922d0026097c00d825300f201c402786e70052415c6ca8e891eb2248c31f8641028241c47aa402980f201c4027801d00860f5c009825d04be07040009057005235ec74a8ea700aa02c475d804d1d6d013e00d82d70512086c1a440298026097c0148dd7003a01bc02140298026007402183d704ba00a47c7916b0db21c4a014c01b0026010c1208079037e050c00e807107ae0704000804f00aa00a40588e6b009a39b2027c01300f20074021905707ae070403e804f057201b203ec3d7000202c47e5804d1f8d00a618180290382000407487470f460b5c1ac407180860074373800100c2005c7bc806f87ae45ac036c6d70e2501368b584828087004c129825f038218a431b800100c2005c82a906303320134038806d1d7e010c0a686e70332000403080170552367c7b78e2708fa00a403e87450fbe02f404c4043838200040308017027204c406684630ca63d9c7b68d9d1d1a3de403f86d11e75004e00080610dce4a7c04d86e700260f3c02140138036004c138800100c2027404d80830dce18ec31f806f01960e8c079916b1e79020e35e83d30076020c1a2409b8dce004c0008061013a18ec138863f0036005c04a801d0dfe00ec0da803d07d206e40cc8e9507ae076c848809a812b1b9c000821881070d04179825480ef007401d814d00e7006c80f88371ff201cc207828880e7006c1de82fe802701dc03980130dd2010e0cc804280ef0dec009407380e63cf4374801280e717ec039800100c2005c0cf866903b501ce2fd800100c2005c8b5864f0c8e4b14338801c80270004030801704e60004030801717621b9c000806100e601dc009814d0dae006c0008061002e3bd47708f0500460664193833f0692220c15b40798076007203bc0730c020004030801718fe08d4002816b032a41dc373802e80e7190483d800100c2005c320863b08da04e484286e7017501be35b8f4880c7006c051401d8002018400b819d0e4600d400e801b02de028c0008061002e220c0a68f790ca6067c89b87fb1dca41a41c5838f02c620d4160401d835e006c00e40438002018400b8ef4807b006c0008061002e0fa4467401f801a20c200dc00100360182006c017012a0302000c03d035e0a9c16c800101be040403c800d0e3a0df435783c901f6027c07e84091c49000601a808300ee037c1ed81010e4601bc00080b901be0f6c08c8101007a1c8c37f81b5003e05341a690f123361eca01ec03d03fe010a01ec03d006a00f404181010186018c4bb87b31ffe1c8c03780730a6e25dc3da875f00f607540e58767016901ce04180ae80c7070404d835300020a32021c03d020201bc201803d854e00f40e0800d0082010c1f481b905b239ca01ec119007a0034153403d814600f408c8043029a03d466940438082114a01ec1130106077c0e083c50b46486c05c80630112115c03b818905d21dbc3b88ff922961e7c3d886590666232c11b803503ea0f2415e827f0079010616380730202010c90c80b7018a006402080c703e90106021807900820314056800d00a606e416e8101003203f40d2872102b23ae2063c0e1022e346a062c529008501e6021810101d9010e08681f52436020c0068043053604040618103058e031c38e8e09026a08ca039c0cf020201e400f81af00f6006400681eb00e6062c04181f326b214dc5a34073820a003403c8101003e031432880f90642033c0d7807b05ba010c041811f00e63b346fe80ea80e7440414291f900e638148968e0c823f4f7434590fc818b033c00680c5020b114c07cc2d9001a) (ReplayFast.packedGroup 6 0x457c027801d09a2010c01a8015010a00cc05480d7054a179c03b86b90302450420c932902da42fc16484ac81af02a43678015003a18c436b809d00560fec021804f006a021401980fb04c6095c0fa93c10156039c07a80d7013f027c1d586e5011d02a604e802b07f6013c01a8015010a007405480fb04ae02ac07c40fb81fa08f407f81ef0fb503e6054804f003a134404e802b07f6006c021806f006a0054042826f04ae0a740fa86ef01ce03d406b81e3013e022424990b1018d035e01583fb009e007401a825704de00cc04b80d681eb03f407d82ab038a39c41518dfe81af005400c801d006a0b2404e8607008601bc04280d701ce03d405480fd03c103d604e80f501f238840f040f98056429c03b811d022221ca07ac41900ee10d2073c02b002a00cc85f91210baa174420c86ef00ee1b2206bce310316035a055c90f2491001e03790b5004e001c32883c71a89029e06d80ab038a039a050c0a70141039632881b9067a038640586ee814f029c71981c3039205fc74840a78142029c71981c51aee057c6b940a18142038472e817f1cc1033620280030b61021e066849f010d02362b88823011a1bba070c0a10202045472d40db820a0382025c0e5009600e408a8e98818b036c07c80c502fe374a06dcfd51f7a06a46e540c582be03e2053cda51b46057c6d340878ca201540264063843e018c08d81ab1f0901ce027801702b501b6027800d0845018e7c0815f1ef9017601d804c805b036c071402580ba009407a802d0066421c01d8831008a32cc02680618dce017607a802500ba36f46e2815f1b99017602e811502fe3efa02ecfcf03523eda028c01b008601bc8eb804909f2126c24780a701da1754028814700c2139202bc04300de107c20e80070baa174c36e847b01d90146024814710364e6a012c02500a2362c01c8f2e80a300549934025818a014408980871e1a043c8918f5f19ba018c9f3882b1d623cec198805d0f061e1c83c875d00ae1404039850d00da4cc425091df1cce37e47ad8c87004a17b42e8822b20de0bec372405790563cec8918f5f27ce3ac402e8789068e337402b8fcf012a334427c8e2d1cce042c658410f821e3c32062cf0d08420314002906f0ba201b420e41139aa234cc2ff8222821f17fc9939075000a01b4211405180a2021e6d880150225014608a8f0d00a2021c2108cdd00ae025427c8e6303864f9c755408780a2045466e8517010e015c7924087a3ae0a2a028c11519ba043c02b80630226140403685150a2e477c79d8eab1d8e4ecc89180510be63d74198805d0f061e1c83c875d04564cc40cb82fb1cc604f404341138066025621781130859018e0308063012a10bc089c5d10499043e202806304c1015e021806f091e015c076850d021b10bc216801125710416082815f03563952082ce5d02363962050c0a11acd040e7d98fcd0282376a079c103009e00cc00b80f30561040e00a804f002e088415940f3809e00ec0598033001a0334211863f206a005c07941018352057c6b340f99f8a04546e040f381e63f7a02bc05700de13c4076404f81ea013c32940f5808e3cf2079cfe10cea3de2078c51101d902e61258082816302c405c915a81df00cc00a856b0ad2031c288816c81db006c2b840eb827e1012074c3d1034e142a070c0e11cc1039e74b815f1d3503966ba8d71035635da070ce5b0256395a06fc017237a0e8409c40dda4920f1c7f940d385ca4842000c0e70001033e0788000819b08bc00040cb81a60002032c0650001031e13a8000818b082c00040c3849e0002029c0530001030609b8000817f054c00040bd82ba000205cc171000102de30a8000816b154c00040b3913a0002058c5d7000102be1ab8000815b482c00040a99b560002051cf710001027e91d8000813b4f4c000409ba3de000204ccc830001025629e80008127485c0004089a4320002041d145000101fe8d7800080fb419c0004079a046000203bc48d000101ce2d2800080e31704000406f8b7e0002036c5210001018e29a800080c314ac00040578b12000202ac5a90001013e2658000809b172400040478b8e0002021c5c3000100f62c680008077162c00040358a7e0002019c533000100ae3908000805300a40158dc903563742015c039039a3f4a014cfab1b6a04547d2401d8a76000200dc0010a76016200ac5290001004e470800080173a6474f812b1d51000e0ea82691455000600e8033002a000c00581c10026006c0008061002e00ac1e4837b006a1c74928803b0c460e3c1f481b90052043c75b8eb51d4e19d433c85371d723abc09581a921fe4f0c6db403380060004030801d005600cc01ac063002a0004030800b03e2053485d83e5030a0812019c00b03821c7401d803c802b007400a8002803b007401a40298006007400581c100020184019802b0125000e00e80350036010c1c980470336000c014814c8007077c0058001203e352c6698837017e054400140478002002c0308017079a1c7482983f9029a03bc0924043859a000403080171dea00a438e814d0086161c468805680870b3400d800100c2005c0d186611dda4d24777402981120b340008061002e4a3c059401d803600a407282d7003a002c0e0803b05fe010c0a683e91216011a021c3db003a082400d802901ca0b5c02180478726)) (q (ReplayFast.packedGroup 6 0x4600a801d0006001c99386d700de013c01d8001006a18948b580130cce11dc256801101da07940f1822900550046001803b00020074003916b0c4a004c3338477095a40dc07e8015264e1b5c027801b008e00d4019856b0a221394063877b002249d40b688cd0205004e00e8003000e45ac31f86250dae01bc023803b0002005401a80330dfe02f405680b1036a19ac1cc8477263612b407784e50022251a006c63b0c7e05ec02a81e50076052c0a4937f01ed002e3729158800f001c00e80150dce0004045400780020074003818327ce012c006801d002a00040038035036a1bfc0c180750c6200a41a288cc800f000400e8015053a089a001c001003a005401a84050006005c00580070086004c14e800d80b6071c0648d86800f000c00a829d000e01bc00d80170016000c01a8405003a0054019800f1986071c62840078006007400a8631001a006c00b800b003a00540018075006a10140008033000e00dc0f28055001d00de02d81c7068a017c0398269003236b40c580d0802f00749f380028027007400a8003105e46f401a8033007a010c60d80df0199002e00a800b003a4c9c001400d80a6000a005c0030002007400a8033000e012c0378043003632940074009818e051c9528200800f000c00a829c80070074001804f09a1000e000801d000e000c00e82270dce3cb2003c001003a089c373801d01e50006009800b003a005401a80330002013c02380510032003400b8009000e1b5c016c023003f1fbc7414009880a33e40b640078002006c021806f008e004c00a8033091e15c4003800909ca4a9434386ee800f000400d801300de010c2478571006600d400a801d001a005c0288007009e006402384231016175437784e50d4a0044052816d036a29ec14992ca802f006c021806f0ca2108c20f85d5091e00da006c0010036010c03780470026007400a8033001a0f441078083002e015c247808c802f006c021806f009e00740198831210e123c3cc857101221442006c00100de013c00e8015006a00cc006801f1061003601a801d0002013c037800d007e1c92006c001008e007401991df002a00d413c827d001a005c03f891f21de038200bc047009e007401988050dde1e64405400d855e028a000c035002a00b40008055001a005c00fc91f041a083c1ea8798802f00cc01a801d005a000402a8017001a477c00384230ba2007c3de80d2803f029413c827d20c60abc05c4001805a015400b800d003a00cc0004017803a00cc373805d210d0006000803f07a2020c8ef885f0f310006937841f015e02d4000400d805a0154006801707a203a41074017805a005c00e803323be007c03685d103264842016c01d006600b401e80b3008a20c4211926f0092005c02040498066007401680450846175493780b700b2004c00a8035009201c40268011014a0182031c1b50d562732026c045007a206c27284a0809300cc00e802d008a108c2e985d1106200f405986671e6a3cb43398f40808b01140248078805b00d4003804d002a006400e800b0066477c01686e70da6018c32881b9216a217c172828280c7008c03185031df23c5478b8329022a361401f80a500ce0d140ac8a76805b00d4026800b003a00cc8ef8069008a00fc024935f020e01ac0168e411aba05fc721406b803a0312034c01d006620c4211926f083e00ec05990350211018e73b8e7b02be39e2026c017003a00cc158803b01660034937806d003e010681a826c8027004c01a8267003a00cc8ef801503ca06e41c8839f062a32946478cb714a6330a015c04f003232940c78cce8027079c0f2801d0066477c00a80350026194412a81b7106222e2009c399073e0d0c3698cf080170054019801d0129001e00e80150066010404a8063005648ac0058013000e0074026804a80c70104029c015003a4c9a026c02b2456002c009809d000e00d400a8085003a0064026889700f607546e5404d803a0054020802b006601ac06a4041805648ac0058007003a02ec015922b0016004c01a8015010a010423380808083007401991df005648ac0058013000e00d400a8085014201248e984230dde010402982a5086901060c090cf0752463a005c07d009a007401a8013000e0054042803305ba09bc005804101ce0a7403b4041807a027a005c01d006a098c13782dd009a004c04e800700560054042803307520064031803d01120a94020808f2782172c44b87db00d203f475a800b02be3a92031c015003a00d41378033012e0a740098007006a0054042801d0066459c85f80db00c60714053800b0356046c750404d8056004c02640778302036c03180e3038a0754005404d87f6095c0554013800e00ac01a8015003a00cc009807700aa0f2c1fd804d07ee005c01d838d004e33e495a826f044d01de32881b90d4242d2009c0350196001c015801d002a00cc06083fb0152005c0c080cd0076013402a8229019e021c255400780560fec16e803500ee00cc00a801d0056001c9f383fb009e004c87782590dde026c072880b0f32026204dc01d0321004e015803500ee00cc00a801d000e4f9c00d804300de013c00980c30372037436b827901360642061c1e501320f2c3879383071215c495280dc8027013c00940a98056005401a80c3094a06e2003c3fb009e0b7400340778056) (q (ReplayFast.packedGroup 4 0x5401980051e5a3cd40d581151e2611346c940058006000437586ed003a3cb479a815f1e41000e00e801500060a740128033006a005400e806f0086006c0018001053a001c2178005085a1744211810d0dda124400880ec800f10bc002800f03d2078c0f380eb18360082001c00300021b6c011804f0dd6005400f80188007013c00086ed003a005401a803300060644003804300de247c0dc8423083e07942ea848f01e1001e1b580008007000400e801506d6009a000c01d0002001c023800d04b6001c0018015003a000400680110016124c004804f0032011c01a803300ea0a749f3842f19a218c460d8345004605b401880628023335c664812b0072333c14e8c5080170034001800700de011c01d8001003a005401980ed021a096a004c0110006001c02381e3001a013c000801d002a00d401980090926024c1d680d500160642008c007008e0034000801d002a00cc05f80d504b50026003806f000600ec076800d0036011c00a8033001100360098011002a00740018007264e1b5c0278019008e000401a8023005e007c2dd800d00c9004e36b8015003a001c993804f0032011c0008035004600bc06c801e80231b5c0088015003a001c993804f008e0004009802f04de0fac0134013800e005400e86d7264e013c00c80470059) (ReplayFast.packedGroup 0 0x6000437586ed003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29427 : (runProg 6 (evenMask 217) (s29427,get4 s29427 0) p29427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h39 h56 h62 h64 h80 h84 h86 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),Z4821,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5717 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z7054,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4048,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z5007,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1928,Z6130,Z1928,Z1928⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z353,Z4235,Z353,Z353⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7440 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z508,(R (R Z4560 u39 39) u103 103),Z508,Z508⟩,⟨(R u29 Z1473 29),Z5552,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z7091,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4083,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1158,Z5050,Z1158,Z1158⟩,⟨Z1968,Z6224,Z1968,Z1968⟩,⟨Z2992,Z7364,Z2992,Z2992⟩⟩,⟨⟨Z383,Z4423,Z383,Z383⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u108 Z2269 108),(R Z6490 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3309 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z545,(R (R Z4625 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1495 93),Z5597,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6829,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3581,(R Z7743 u54 54),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),Z4904,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,(R (R Z5818 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u22 Z267 22),Z4134,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1198,Z5116,Z1198,Z1198⟩,⟨(R u56 Z2049 56),(R (R Z6304 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3035 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z429,Z4467,Z429,Z429⟩,⟨Z1408,Z5278,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6580,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3351,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R u29 Z1567 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2467 108),(R Z6855 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3633,Z7783,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1026 84),Z4970,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u108 Z1855 108),Z6014,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2796 56),Z7266,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z308,Z4202,Z308,Z308⟩,⟨Z1235,(R (R Z5149 u39 39) u103 103),Z1235,Z1235⟩,⟨(R u109 Z2122 109),(R (R Z6333 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3091 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z483,Z4511,Z483,Z483⟩,⟨(R u124 Z1443 124),Z5515,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R Z7638 u54 54),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4760 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z5672 u39 39) u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,(R (R Z7845 u54 54) u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,Z4828,Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5725 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z4055,Z172,Z172⟩,⟨(R u93 Z1082 93),Z5015,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u54 54),Z6154,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u113 Z2933 113),(R Z7319 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4370,Z359,Z359⟩,⟨Z1327,Z5226,Z1327,Z1327⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3237 u61 61),(R (R Z7445 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z518,Z4594,Z518,Z518⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R Z5559 u39 39) u103 103),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R u109 Z2356 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R Z7707 u54 54),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3850,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z901 22),Z4863,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1788 u39 39),(R (R Z5767 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z7127 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4090 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,Z5063,Z1172,Z1172⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,⟨Z3016,Z7371,Z3016,Z3016⟩⟩,⟨⟨Z391,Z4431,Z391,Z391⟩,⟨Z1370,Z5253,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6536,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3319,(R (R Z7465 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z551,(R (R Z4631 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1527 93),Z5602,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z6838 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,Z7755,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z4913 u39 39) u103 103),Z980,Z980⟩,⟨Z1834,(R (R Z5831 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,⟨(R u22 Z1203 22),Z5122,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2069,(R (R Z6310 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3051,(R (R Z7405 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),Z4475,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z5286 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z6598 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z7501,Z3357,Z3357⟩⟩,⟨⟨Z579,Z4733,Z579,Z579⟩,⟨(R u93 Z1581 93),Z5637,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z6861,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3644,(R Z7793 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),Z4979,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1859 108),Z6054,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2835 u120 120),Z7279,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z329,Z4212,Z329,Z329⟩,⟨(R u29 Z1255 29),Z5158,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z6341 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3096 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z492,(R (R Z4522 u39 39) u103 103),Z492,Z492⟩,⟨(R u84 Z1447 84),Z5523,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R Z7651 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4772,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,Z5679,Z1641,Z1641⟩,⟨(R u113 Z2519 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4840,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,Z5732,Z1723,Z1723⟩,⟨Z2575,(R (R (R Z7077 u16 16) u54 54) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z177 84),Z4070,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1101 22),(R (R Z5029 u39 39) u103 103),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1953,(R (R Z6176 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u62 Z2964 62),Z7344,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z366,(R (R Z4391 u39 39) u103 103),Z366,Z366⟩,⟨Z1350,Z5234,Z1350,Z1350⟩,⟨(R u108 Z2219 108),Z6454,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3258,(R (R Z7451 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z525,Z4600,Z525,Z525⟩,⟨(R u93 Z1487 93),Z5566,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3531,(R Z7729 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z925 84),Z4875,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1814 u103 103),(R (R Z5790 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R Z7383 u54 54),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4439 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u108 Z2279 108),Z6548,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3326,(R (R Z7475 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z557,(R (R Z4648 u39 39) u103 103),Z557,Z557⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R Z2433 u103 103),(R Z6843 u54 54),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3614,(R Z7765 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1018 84),Z4923,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1846 108),(R (R Z5970 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2783 u86 86) u120 120),Z7240,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4158 u39 39) u103 103),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u56 Z1210 56),Z5131,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6316 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z460,(R (R Z4483 u39 39) u103 103),Z460,Z460⟩,⟨Z1419,Z5293,Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R Z6656 u54 54),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,Z7522,Z3393,Z3393⟩⟩,⟨⟨(R u108 Z600 108),Z4741,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1591 93),Z5654,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,Z7804,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4018 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z4986,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1863,Z6078,Z1863,Z1863⟩,⟨(R Z2839 u103 103),(R (R Z7294 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z340,(R (R Z4222 u39 39) u103 103),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2164 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7431 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z498,Z4530,Z498,Z498⟩,⟨Z1451,Z5532,Z1451,Z1451⟩,⟨(R u109 Z2328 109),Z6769,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z7662 u54 54),Z3463,Z3463⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4779,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1650,(R (R Z5686 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u49 Z2525 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,Z5742,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z7084,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4076,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u22 Z1121 22) u30 30) u54 54),Z5037,(R (R (R u22 Z1121 22) u30 30) u54 54),(R (R (R u22 Z1121 22) u30 30) u54 54)⟩,⟨Z1962,Z6198,Z1962,Z1962⟩,⟨(R u124 Z2976 124),Z7354,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4404,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1356,(R (R Z5239 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2231,(R Z6473 u54 54),Z2231,Z2231⟩,⟨Z3263,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z539,Z4618,Z539,Z539⟩,⟨(R u93 Z1491 93),Z5580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6820,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,Z7737,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4882 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,Z5797,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7189 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u22 Z250 22),Z4120,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1193,Z5109,Z1193,Z1193⟩,⟨Z2045,(R (R Z6296 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R Z7394 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4450,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6566 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3333,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z561,Z4670,Z561,Z561⟩,⟨(R u29 Z1557 29),Z5619,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6848,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3618,Z7772,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1022 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨Z2787,Z7251,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u86 86),Z4170,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R Z5140 u39 39) u103 103),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u109 Z2110 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z472,Z4490,Z472,Z472⟩,⟨(R (R Z1439 u20 20) u60 60),Z5306,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R Z7538 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u108 Z611 108),Z4751,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1595 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R Z6880 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,(R Z7809 u54 54),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R u84 Z1039 84),Z4997,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1906 109),(R (R Z6110 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2859 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4227,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,Z5172,Z1304,Z1304⟩,⟨(R u108 Z2177 108),Z6360,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z504,Z4556,Z504,Z504⟩,⟨(R u84 Z1456 84),(R (R Z5543 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6774 u54 54),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3489,(R (R Z7681 u54 54) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z720 u80 80),Z4816,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1656 u80 80),Z5693,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7022 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4825,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5718,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4050,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 (R u22 Z1050 22) 29),Z5011,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨Z1321,Z5186,Z1321,Z1321⟩,⟨Z2209,Z6392,Z2209,Z2209⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4562,Z509,Z509⟩,⟨(R u29 Z1474 29),Z5553,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3500,Z7697,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4859,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R (R Z5761 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z7092,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4084,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1167,Z5059,Z1167,Z1167⟩,⟨Z1969,(R (R Z6233 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z2997 u126 126),(R Z7365 u54 54),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z385,Z4426,Z385,Z385⟩,⟨Z1362,Z5249,Z1362,Z1362⟩,⟨(R u108 Z2270 108),Z6498,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7462 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z546,(R (R Z4627 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1496 93),Z5599,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z6830,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3585,Z7744,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z969 84),Z4909,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,(R (R Z5822 u39 39) u103 103),Z1828,Z1828⟩,⟨(R (R Z2705 u54 54) u61 61),(R (R Z7194 u16 16) u80 80),(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨Z1199,Z5117,Z1199,Z1199⟩,⟨(R u56 Z2050 56),(R (R Z6306 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3038,(R (R Z7401 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5279,Z1409,Z1409⟩,⟨(R u108 Z2290 108),Z6586,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3352,(R (R Z7486 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4692,Z567,Z567⟩,⟨(R u29 Z1568 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2472 108),Z6857,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3639,Z7785,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1027 84),(R (R Z4971 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1856,Z6030,Z1856,Z1856⟩,⟨Z2828,(R Z7267 u54 54),Z2828,Z2828⟩⟩,⟨⟨Z321,Z4203,Z321,Z321⟩,⟨(R u84 Z1244 84),Z5151,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2128 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z486,Z4512,Z486,Z486⟩,⟨(R u84 Z1444 84),Z5516,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z6754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,Z7643,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4761,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5673,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R (R Z4830 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5726 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4056,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1083 93),Z5020,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u54 54),Z6156,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2934 113),Z7332,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z360,Z4374,Z360,Z360⟩,⟨(R Z1330 u30 30),(R (R Z5227 u39 39) u103 103),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2213 u44 44),Z6418,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3242,(R (R Z7447 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z519,Z4595,Z519,Z519⟩,⟨(R u93 Z1484 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,(R Z7711 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),(R (R Z4868 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z7144 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4091 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1177,Z5064,Z1177,Z1177⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨Z3018,(R Z7372 u54 54),Z3018,Z3018⟩⟩,⟨⟨Z392,Z4434,Z392,Z392⟩,⟨Z1374,Z5257,Z1374,Z1374⟩,⟨(R u108 Z2275 108),Z6538,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3320,(R (R Z7466 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z554,(R (R Z4632 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6839,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3595,Z7757,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,Z4915,Z988,Z988⟩,⟨Z1837,Z5842,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4148,Z286,Z286⟩,⟨(R u22 Z1204 22),Z5126,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2071,(R (R Z6312 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u124 Z3079 124),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z5287 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z7511 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4738,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z5638,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z6862 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3645,(R Z7795 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),Z4980,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1860,Z6062,Z1860,Z1860⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7286 u54 54) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z331,Z4215,Z331,Z331⟩,⟨(R u29 Z1267 29),Z5159,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2157 u44 44),(R (R Z6342 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7428 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z495,(R (R Z4523 u39 39) u103 103),Z495,Z495⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5524 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2324 109),Z6761,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7654,Z3458,Z3458⟩⟩,⟨⟨Z671,Z4775,Z671,Z671⟩,⟨Z1643,(R (R Z5680 u39 39) u103 103),Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,(R (R Z4841 u39 39) u103 103),Z776,Z776⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,Z4071,Z178,Z178⟩,⟨(R u22 Z1107 22),(R (R Z5030 u39 39) u103 103),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨(R u62 Z2965 62),Z7345,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z369,Z4401,Z369,Z369⟩,⟨Z1353,Z5235,Z1353,Z1353⟩,⟨(R u108 Z2220 108),Z6458,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3259,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z530,Z4602,Z530,Z530⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3533,Z7733,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,(R (R Z4876 u39 39) u103 103),Z929,Z929⟩,⟨Z1815,(R (R Z5791 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z7180,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,Z5102,Z1184,Z1184⟩,⟨Z2041,Z6270,Z2041,Z2041⟩,⟨(R u124 Z3026 124),Z7384,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4442,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6552 u54 54),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3327,(R (R Z7477 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z558,Z4651,Z558,Z558⟩,⟨(R u29 Z1554 29),Z5611,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6844,Z2435,Z2435⟩,⟨Z3615,(R Z7768 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1019 84),Z4924,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,(R (R Z5972 u16 16) u80 80),Z1847,Z1847⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7247 u64 64),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z295,(R (R Z4159 u39 39) u103 103),Z295,Z295⟩,⟨(R u56 Z1211 56),Z5133,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7411 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z465,(R (R Z4484 u39 39) u103 103),Z465,Z465⟩,⟨Z1425,Z5297,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),Z6658,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3395,Z7525,Z3395,Z3395⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4743 u39 39) u103 103),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1592 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R Z6873 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3652,Z7806,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4019 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),Z4991,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u108 Z1864 108),Z6086,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2846 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z343,(R (R Z4223 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2166 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z499,Z4534,Z499,Z499⟩,⟨(R u124 Z1452 124),(R (R Z5534 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,Z6770,Z2329,Z2329⟩,⟨Z3464,(R Z7673 u54 54),Z3464,Z3464⟩⟩,⟨⟨Z714,Z4783,Z714,Z714⟩,⟨(R Z1653 u80 80),Z5687,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4849,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5746,Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z7085,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4078,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1148,Z5041,Z1148,Z1148⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u124 Z2986 124),Z7356,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4418,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1357,Z5241,Z1357,Z1357⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,⟨(R u124 Z3296 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z541,Z4619,Z541,Z541⟩,⟨(R u93 Z1492 93),Z5587,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6823,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3566,Z7739,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4884,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z5801,Z1821,Z1821⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7190 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u22 Z261 22),Z4122,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1195,Z5110,Z1195,Z1195⟩,⟨(R u56 Z2046 56),(R (R Z6298 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3031 124),(R Z7396 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4451,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6570,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3335,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z562,Z4671,Z562,Z562⟩,⟨(R u29 Z1564 29),Z5620,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6850,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3619,Z7774,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1023 84),Z4932,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z5996,Z1851,Z1851⟩,⟨(R u56 Z2789 56),Z7257,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z299 u86 86),Z4187,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u56 Z1221 56),Z5141,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2115 109),(R (R (R Z6329 u16 16) u54 54) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z475,Z4492,Z475,Z475⟩,⟨Z1440,Z5509,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,(R Z7552 u54 54),Z3422,Z3422⟩⟩,⟨⟨(R Z612 u80 80),Z4754,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z5665,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6883 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R (R Z7811 u54 54) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,⟨(R u84 Z1040 84),(R (R Z5004 u39 39) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1920 u103 103),(R (R Z6112 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z4231,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R u108 Z2178 108),Z6362,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4557 u39 39) u103 103),Z505,Z505⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5545,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2333 45),(R Z6778 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R Z7684 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z721 u80 80),Z4817,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1657 u80 80),Z5697,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4826,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4051,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 (R u22 Z1051 22) 29),(R (R Z5013 u39 39) u103 103),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨(R Z1945 u54 54),Z6138,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2902 49),Z7308,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z356,Z4251,Z356,Z356⟩,⟨Z1322,Z5222,Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z6402,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z511,(R (R Z4591 u39 39) u103 103),Z511,Z511⟩,⟨(R u29 Z1475 29),Z5554,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R (R Z4860 u39 39) u103 103),Z883,Z883⟩,⟨Z1763,(R (R Z5762 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z7114,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4087,Z189,Z189⟩,⟨Z1169,Z5061,Z1169,Z1169⟩,⟨Z1971,(R (R Z6234 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2999,Z7366,Z2999,Z2999⟩⟩,⟨⟨Z386,Z4427,Z386,Z386⟩,⟨Z1368,(R (R Z5250 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6524,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3317,(R (R (R Z7463 u16 16) u54 54) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z548,(R (R Z4628 u39 39) u103 103),Z548,Z548⟩,⟨(R u93 Z1497 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6831,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7746,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4910,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R (R Z5823 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z4142,Z277,Z277⟩,⟨Z1200,(R (R Z5119 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2052 u39 39),(R (R Z6308 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3043,(R (R Z7402 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z440 65),Z4471,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6590,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z568,Z4706,Z568,Z568⟩,⟨(R u29 Z1569 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2473 108),(R Z6858 u54 54),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3641,(R Z7786 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1028 84),Z4974,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1857,(R (R Z6042 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2831,Z7268,Z2831,Z2831⟩⟩,⟨⟨(R Z323 u39 39),Z4207,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5156,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2133,(R (R Z6337 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z488,Z4516,Z488,Z488⟩,⟨Z1445,Z5520,Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z6755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,Z7646,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4767,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5674,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4831,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5727 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z4066,Z174,Z174⟩,⟨(R Z1091 u86 86),(R (R Z5021 u39 39) u103 103),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1950 u54 54),(R (R Z6173 u16 16) u80 80),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2942,(R Z7338 u54 54),Z2942,Z2942⟩⟩,⟨⟨Z363,Z4387,Z363,Z363⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨(R u108 Z2217 108),Z6426,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3245,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z522,Z4596,Z522,Z522⟩,⟨(R u93 Z1485 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3527,(R Z7722 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z4869,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1812 u103 103),Z5782,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7158 u54 54),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4092 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1178,(R (R Z5065 u39 39) u103 103),Z1178,Z1178⟩,⟨Z1975,Z6254,Z1975,Z1975⟩,⟨(R Z3020 u60 60),Z7373,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z395,Z4435,Z395,Z395⟩,⟨Z1375,Z5259,Z1375,Z1375⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6540,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3321,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z555,(R (R Z4646 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1532 93),Z5607,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6840,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R Z7758 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u84 Z1016 84),Z4916,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1840 u44 44),Z5846,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z288,Z4152,Z288,Z288⟩,⟨(R u56 (R u22 Z1205 22) 56),Z5129,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2074,(R (R Z6313 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u124 Z3080 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z455,Z4478,Z455,Z455⟩,⟨Z1414,(R (R Z5291 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6608,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩,⟨⟨Z593,Z4739,Z593,Z593⟩,⟨(R u93 Z1583 93),Z5642,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),(R Z6869 u54 54),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3647,(R Z7796 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),(R (R Z4983 u39 39) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u108 Z1861 108),Z6066,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7291 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z332,Z4219,Z332,Z332⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),(R (R Z6344 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z496,(R (R Z4524 u39 39) u103 103),Z496,Z496⟩,⟨(R u124 Z1449 124),Z5525,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),(R Z6763 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R Z7655 u54 54),Z3460,Z3460⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4776 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1645,(R (R Z5681 u39 39) u103 103),Z1645,Z1645⟩,⟨Z2522,(R (R Z6938 u16 16) u80 80),Z2522,Z2522⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4842,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5737,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4074,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R u22 Z1117 22) u30 30) u54 54),(R (R Z5031 u39 39) u103 103),(R (R (R u22 Z1117 22) u30 30) u54 54),(R (R (R u22 Z1117 22) u30 30) u54 54)⟩,⟨Z1957,Z6192,Z1957,Z1957⟩,⟨(R Z2970 u60 60),(R Z7352 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z372,Z4402,Z372,Z372⟩,⟨Z1354,Z5237,Z1354,Z1354⟩,⟨(R u108 Z2223 108),Z6462,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3260,(R (R Z7453 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z531,Z4603,Z531,Z531⟩,⟨(R u93 Z1489 93),Z5571,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),(R Z6805 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3536,Z7735,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u86 86),(R (R Z4877 u39 39) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1817 u103 103),(R (R Z5795 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7187 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4118,Z244,Z244⟩,⟨Z1187,Z5106,Z1187,Z1187⟩,⟨(R u56 Z2042 56),Z6278,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),(R Z7387 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z402,Z4446,Z402,Z402⟩,⟨Z1383,Z5268,Z1383,Z1383⟩,⟨(R u108 Z2281 108),Z6554,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3328,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z559,Z4655,Z559,Z559⟩,⟨(R u29 Z1555 29),Z5616,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6846,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3616,Z7770,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3974,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1020 84),Z4925,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R (R Z2785 u86 86) u126 126),Z7248,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4160 u39 39) u103 103),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1215 22),Z5137,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6320 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z469,Z4486,Z469,Z469⟩,⟨(R (R Z1435 u20 20) u60 60),Z5298,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,(R Z7530 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u108 Z606 108),Z4744,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1593 93),Z5656,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6874 u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,(R Z7807 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4020 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z4992,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1867,Z6102,Z1867,Z1867⟩,⟨(R u56 Z2847 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z347,(R (R Z4224 u39 39) u103 103),Z347,Z347⟩,⟨(R u93 Z1293 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2175 108),Z6354,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z502,Z4535,Z502,Z502⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5537,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2330 45),Z6771,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7678 u54 54),Z3465,Z3465⟩⟩,⟨⟨(R Z718 u80 80),Z4813,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1654,Z5688,Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R Z6987 u54 54),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4851 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,(R (R Z5753 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4080,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨Z1966,Z6210,Z1966,Z1966⟩,⟨(R u124 Z2987 124),(R Z7357 u54 54),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z380,Z4420,Z380,Z380⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨Z2235,Z6481,Z2235,Z2235⟩,⟨(R u124 Z3297 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z543,(R (R Z4623 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1493 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R Z6824 u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,(R Z7740 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z4888,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,Z5806,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u22 Z263 22),Z4123,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1196,Z5114,Z1196,Z1196⟩,⟨(R u56 Z2047 56),(R (R Z6300 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3032 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z406,Z4452,Z406,Z406⟩,⟨Z1406,Z5272,Z1406,Z1406⟩,⟨(R u108 Z2286 108),Z6572,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3337,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z563,Z4672,Z563,Z563⟩,⟨(R u29 Z1565 29),Z5624,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6851 u54 54),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3620,(R Z7775 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),Z4936,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1853 108),Z5998,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2791 56),Z7259,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨(R u84 Z1232 84),Z5143,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2116 109),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3089 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z476,Z4494,Z476,Z476⟩,⟨(R u84 Z1441 84),Z5512,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z7607 u54 54),Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4755,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5666,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u113 Z2512 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,(R Z7833 u54 54),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4032,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1041 84),Z5005,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R (R Z7302 u16 16) u54 54) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4232,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1309,Z5177,Z1309,Z1309⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩⟩,⟨⟨Z506,(R (R Z4558 u39 39) u103 103),Z506,Z506⟩,⟨(R u124 Z1458 124),Z5546,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2334 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨Z722,(R (R Z4818 u39 39) u103 103),Z722,Z722⟩,⟨(R Z1658 u80 80),Z5701,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4827,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5724,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4052,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1057 29),Z5014,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1946,Z6146,Z1946,Z1946⟩,⟨(R u113 Z2927 113),Z7314,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4252,Z357,Z357⟩,⟨Z1323,Z5224,Z1323,Z1323⟩,⟨(R Z2211 u44 44),Z6410,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4592 u39 39) u103 103),Z512,Z512⟩,⟨(R u29 Z1477 29),Z5558,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6785 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3503,Z7706,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z900 22),Z4861,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1765,(R (R Z5763 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7117 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z5062,Z1170,Z1170⟩,⟨Z1972,(R (R Z6236 u16 16) u80 80),Z1972,Z1972⟩,⟨Z3011,(R Z7369 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z389,Z4430,Z389,Z389⟩,⟨Z1369,Z5252,Z1369,Z1369⟩,⟨(R u108 Z2272 108),Z6534,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3318,(R (R Z7464 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z550,(R (R Z4630 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1499 93),Z5601,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6833,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3591,(R Z7747 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨Z1831,(R (R Z5827 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z4144,Z282,Z282⟩,⟨Z1201,Z5120,Z1201,Z1201⟩,⟨Z2067,(R (R Z6309 u16 16) u80 80),Z2067,Z2067⟩,⟨Z3044,(R (R Z7403 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5285 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6594,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3355,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z573,Z4707,Z573,Z573⟩,⟨(R u93 Z1580 93),Z5633,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2478 108),Z6859,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3642,(R (R Z7790 u54 54) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1029 84),Z4978,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1858 108),Z6046,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7278 u54 54),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z328,Z4208,Z328,Z328⟩,⟨Z1254,(R (R Z5157 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2136,(R (R Z6340 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7425 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z491,Z4520,Z491,Z491⟩,⟨(R u124 Z1446 124),Z5521,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z6756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R Z7647 u54 54),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5675,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4837,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5731 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z7074 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z175 84),Z4068,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1098 22),Z5028,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1951,(R (R Z6174 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2946,(R Z7342 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z365,(R (R Z4390 u39 39) u103 103),Z365,Z365⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R u108 Z2218 108),Z6434,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3246,(R (R Z7449 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z524,Z4599,Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3528,(R (R Z7726 u54 54) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),Z4871,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1813 u103 103),(R (R Z5789 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7166 u54 54) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4094,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z1976,Z6258,Z1976,Z1976⟩,⟨(R Z3021 u60 60),(R Z7376 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z398,(R (R Z4438 u39 39) u103 103),Z398,Z398⟩,⟨Z1376,(R (R Z5260 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6546,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3325,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z556,(R (R Z4647 u39 39) u103 103),Z556,Z556⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5609 u39 39) u103 103),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u109 Z2424 109),Z6842,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3613,(R Z7759 u54 54),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1017 84),Z4920,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,Z5954,Z1845,Z1845⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z291,Z4155,Z291,Z291⟩,⟨Z1209,(R (R Z5130 u39 39) u103 103),Z1209,Z1209⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6314 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z459,(R (R Z4482 u39 39) u103 103),Z459,Z459⟩,⟨Z1416,Z5292,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6614,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,(R Z7517 u54 54),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z595 108),Z4740,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6870,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3649,(R Z7803 u54 54),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z4985,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u108 Z1862 108),Z6070,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7293 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R u93 Z1286 93),Z5164,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3100 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z497,Z4526,Z497,Z497⟩,⟨(R u84 Z1450 84),Z5527,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R Z7659 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4777,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1647,(R (R Z5682 u39 39) u103 103),Z1647,Z1647⟩,⟨(R u49 Z2524 49),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4844,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,Z4075,Z180,Z180⟩,⟨(R (R (R u22 Z1119 22) u30 30) u54 54),(R (R Z5035 u39 39) u103 103),(R (R (R u22 Z1119 22) u30 30) u54 54),(R (R (R u22 Z1119 22) u30 30) u54 54)⟩,⟨Z1961,Z6194,Z1961,Z1961⟩,⟨(R u124 Z2975 124),Z7353,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4403,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨(R u108 Z2224 108),Z6470,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3261,(R (R Z7455 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z536,Z4604,Z536,Z536⟩,⟨(R u93 Z1490 93),Z5572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6819,Z2382,Z2382⟩,⟨Z3540,(R Z7736 u54 54),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4878 u39 39) u103 103),Z936,Z936⟩,⟨Z1818,Z5796,Z1818,Z1818⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,⟨Z1190,(R (R Z5107 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u56 Z2044 56),(R (R Z6294 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),(R (R Z7391 u54 54) u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4447,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1386,(R (R Z5269 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6558,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3331,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z560,Z4656,Z560,Z560⟩,⟨(R u29 Z1556 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6847 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3617,(R Z7771 u54 54),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1021 84),Z4926,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z1849 108),Z5990,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7249,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4162,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5139,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R u45 Z2084 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7413 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z471,Z4487,Z471,Z471⟩,⟨(R (R Z1437 u20 20) u60 60),Z5302,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6676 u54 54),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3401,Z7533,Z3401,Z3401⟩⟩,⟨⟨(R u108 Z607 108),Z4750,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7808 u54 54),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,⟨(R u84 Z1038 84),(R (R Z4994 u39 39) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1905 109),Z6106,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2850 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4226,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2176 108),Z6358,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z503,Z4552,Z503,Z503⟩,⟨(R u124 Z1455 124),Z5541,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2331 45),Z6773,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R Z7679 u54 54),Z3488,Z3488⟩⟩,⟨⟨(R Z719 u80 80),Z4814,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),Z5692,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R Z6991 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4854,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,Z5755,Z1760,Z1760⟩,⟨(R u49 Z2589 49),Z7089,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,Z4082,Z185,Z185⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R u124 Z2988 124),Z7362,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨Z1359,Z5246,Z1359,Z1359⟩,⟨Z2241,Z6486,Z2241,Z2241⟩,⟨Z3300,(R (R Z7459 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z544,(R (R Z4624 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1494 93),Z5593,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),(R Z6828 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3575,Z7742,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z967 84),Z4897,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,(R (R Z5817 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u22 Z264 22),Z4124,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1197,Z5115,Z1197,Z1197⟩,⟨Z2048,(R (R Z6302 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3034 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R (R Z5277 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6578,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3339,(R (R Z7484 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z564,Z4676,Z564,Z564⟩,⟨(R u29 Z1566 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2466 108),Z6852,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3632,(R Z7782 u54 54),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1025 84),Z4967,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R u56 Z2792 56),Z7261,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z305,Z4198,Z305,Z305⟩,⟨(R u84 Z1233 84),Z5147,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2121 109),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z478,Z4510,Z478,Z478⟩,⟨Z1442,(R (R Z5513 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6750,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,(R Z7618 u54 54),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4757,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u30 30) u64 64),Z5671,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3691,(R (R Z7836 u54 54) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,Z4046,Z163,Z163⟩,⟨Z1042,Z5006,Z1042,Z1042⟩,⟨Z1925,Z6122,Z1925,Z1925⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7303 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4234,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1311,Z5178,Z1311,Z1311⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨Z3211,(R (R (R Z7439 u16 16) u54 54) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z507,(R (R Z4559 u39 39) u103 103),Z507,Z507⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5551 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩,⟨⟨Z724,Z4819,Z724,Z724⟩,⟨Z1659,(R (R Z5709 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29427 ok29427)
