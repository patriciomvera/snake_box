import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34816 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 81372987424776) (lf 90117)) (node (lf 125906229502117) (lf 123156241973344) (lf 8707908134668730171440) (lf 125906229502117)) (node (lf 12819292335) (lf 109961766567966) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 1144019866925006912) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490135177) (lf 864780749122306076) (lf 9395699724) (lf 13490135177)) (node (lf 130303739125925) (lf 7896017195049270280216) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 109962706092076) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880275) (lf 1135024762163953750) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 878307491996762156) (lf 9002749780780306956310) (lf 46731190542357)) (node (lf 7717969971) (lf 6420241642551826022428) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 1008901980485681198) (lf 1761367) (lf 1761367)) (node (lf 17114783935) (lf 1130538755930636302) (lf 17114783935) (lf 17114783935))) (node (node (lf 3825410069) (lf 107215269232704) (lf 792724797640802342) (lf 3825410069)) (node (lf 35737953542169) (lf 123155772080156) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523603999) (lf 8265006136212335362102) (lf 8523603999) (lf 8523603999)) (node (lf 3277113) (lf 1062946277337956400) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3416479) (lf 91268592222216) (lf 1335443)) (node (lf 3288653861) (lf 6420169582758764707864) (lf 1062963868517138488) (lf 3288653861)) (node (lf 581699) (lf 8265096195010743402526) (lf 581699) (lf 581699)) (node (lf 62129722712141) (lf 1008916275210747976) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887652997285959254020) (lf 1144003926019784732) (lf 8560027918612425900046) (lf 9887652997285959254020)) (node (lf 26941189349415) (lf 7822284261949826400280) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 139649520484396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443416757) (lf 882790748243132424) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 1135014320024813612) (lf 1062931982679736342) (lf 117108257235077)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 9298122879135705120814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 137999715598372) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 13422362691) (lf 1071947978161717286) (lf 1269899)) (node (lf 1564851) (lf 1144000075715706908) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1144014369366573110) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 138004547862584) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 711652308504789016) (lf 1044909887320424456) (lf 13221568645)) (node (lf 3825606665) (lf 7379409281792660979736) (lf 8560226106682844512324) (lf 3825606665)) (node (lf 1026930679425286276) (lf 783720898263105580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929839) (lf 1144030862041055308) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1215997190170861574) (lf 107212987531294) (lf 7305649324896429572116) (lf 1215997190170861574)) (node (lf 131404458762415) (lf 117657945423896) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 810743595539005486) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 792718755963994124) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 8560036937906308562980) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 7084369465202851627036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 7896071253637961613364) (lf 1827019) (lf 1827019)) (node (lf 3260685) (lf 1130500274633703462) (lf 3260685) (lf 3260685))) (node (node (lf 122608365592727) (lf 138546787221571) (lf 134151559610406) (lf 122608365592727)) (node (lf 4094074925) (lf 7822203200455068467230) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 9371954895824997842998) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 1071964473856475204) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 954852741401444376) (lf 8781713103371979554824) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 774702706307989528) (lf 8781695128555888640080) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 819749695282135084) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913489) (lf 139652339056726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202697) (lf 1134993975838007326) (lf 8781541973183208931348) (lf 14027202697)) (node (lf 62125695688749) (lf 1143997876692451352) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 864786791067549742) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1098963530625744908) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 864791188510081078) (lf 107763145932836) (lf 100615985488007)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820701) (lf 123157382692916) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 1130534359494672422) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879068287000) (lf 1597552) (lf 8707746005082144538672) (lf 1297071879068287000)) (node (lf 9298023808193998979228) (lf 100066161770526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 123158187999296) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 1130534362313244752) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 8707538817509052563464) (lf 1106053)) (node (lf 1026919682161262724) (lf 1144037459110920227) (lf 9076870037741356564528) (lf 1026919682161262724)) (node (lf 17114325167) (lf 963857187447865374) (lf 17114325167) (lf 17114325167)) (node (lf 15638257865) (lf 109958679593032) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 10940022812) (lf 8707754992490189996044) (lf 2885804043)) (node (lf 130304007577765) (lf 9371756720948718764056) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 9371846803936382615596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727329415253) (lf 9372081019704308629600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980732527781374738436) (lf 107213927055404) (lf 7305658333195195957270) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 774704902915325980) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 116559910174766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833121) (lf 10403086356) (lf 17114833121) (lf 17114833121))) (node (node (lf 84122707067016) (lf 954868679756505152) (lf 96768163708966) (lf 84122707067016)) (node (lf 499763) (lf 8265096193911231774748) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 109963377180726) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 107762541953080) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3539325) (lf 792708304966385672) (lf 872488965)) (node (lf 3825606695) (lf 7379400274593406222360) (lf 15972810808) (lf 3825606695)) (node (lf 1630403) (lf 8265105202209998159902) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 1144024264971518024) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11610988683) (lf 783715955963707422) (lf 7674638246268285353998) (lf 11610988683)) (node (lf 25841409253391) (lf 9371810764144247308312) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 9371900847131911159852) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298262528114529304756) (lf 9127026696) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136348821) (lf 819750800632234030) (lf 8560181045397803286550) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 9297942725255005323292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 9371954891426951331886) (lf 778323) (lf 778323)) (node (lf 3318163) (lf 11006148635) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 622627) (lf 7674737338654227218470) (lf 103914386137229)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 12214730806) (lf 1876131) (lf 1876131)) (node (lf 3260743) (lf 891820488761327684) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 783715955561054232) (lf 107761266884616) (lf 11074183301)) (node (lf 10920940896786848202788) (lf 8264852997332330070040) (lf 130855037943876) (lf 10920940896786848202788)) (node (lf 12027736542807803314182) (lf 783720900679024684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438291503) (lf 123152819290188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 954849988058832926) (lf 7305658332095684329492) (lf 11745222791)) (node (lf 105015105872015) (lf 139648178307096) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206729) (lf 9371756733043346669614) (lf 15101206729) (lf 15101206729)) (node (lf 9372058511608756486326) (lf 1130511268005314572) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 87421443301523) (lf 98961147322420) (lf 7305703376888051138596) (lf 87421443301523)) (node (lf 65424767508531) (lf 7822239228152575868956) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 9371810779537410097204) (lf 2056403) (lf 2056403)) (node (lf 3391763) (lf 1130511269750145062) (lf 3391763) (lf 3391763))) (node (node (lf 999903581552459918) (lf 139651063988300) (lf 9076870032243798425638) (lf 999903581552459918)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 109964048269376) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 13288824902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 82472767504396) (lf 13355835527)) (node (lf 59926672416805) (lf 7084333434206809341976) (lf 135255500439656) (lf 59926672416805)) (node (lf 44535120437257) (lf 8264961094718503436332) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722695729) (lf 16912449648) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114361021612168) (lf 1144001175226966046) (lf 129752305074196) (lf 114361021612168)) (node (lf 4362477613) (lf 6641539521041959993372) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726246480931749908) (lf 8265006131814288850990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050138345532) (lf 1130500273023090702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 8707755005684329529380) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 8265042150715703230492) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 954862084565925940) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 882802294390292528) (lf 3244331) (lf 3244331))) (node (node (lf 352291) (lf 16913031292) (lf 8707755012281399296048) (lf 352291)) (node (lf 4362592287) (lf 819742001116659742) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 7896161332227578953792) (lf 7449927751) (lf 7449927751)) (node (lf 3195235) (lf 15838961772) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 7305649318299359805448) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 138546787516483) (lf 1044942872669356088) (lf 88859811120685952352403462)) (node (lf 4362592313) (lf 1144001175227039774) (lf 4362592313) (lf 4362592313)) (node (lf 109412288176133265261412394) (lf 123158724870216) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 963859940924637212) (lf 127552744914956) (lf 13624254603)) (node (lf 130303739076749) (lf 7896026202248525037592) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 94565516804140) (lf 5167996939) (lf 5167996939)) (node (lf 16443662549) (lf 698136016694919176) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 954857684640227372) (lf 8560081966206000955414) (lf 117108257235091)) (node (lf 1482805) (lf 774704905331245084) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 138550143057966) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114603713) (lf 1130537656821645332) (lf 17114603713) (lf 17114603713))) (node (node (lf 10268868744) (lf 1008913531800387648) (lf 9002803832771928522790) (lf 10268868744)) (node (lf 516123) (lf 8265105201110486532124) (lf 516123) (lf 516123)) (node (lf 6510338129) (lf 900819988549009462) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 114359611818040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 96766150443016) (lf 2483134469)) (node (lf 7046897703) (lf 8264843990133075312664) (lf 1071984262045827128) (lf 7046897703)) (node (lf 46734412161093) (lf 1008893185466564638) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127590573) (lf 15033172044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 810734798842003486) (lf 107761669537806) (lf 11611119757)) (node (lf 91277957943850287122169894) (lf 9371846792941266337816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 9371909854331165917228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826975031351) (lf 1130531058946473992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957885309074) (lf 95668450983982) (lf 127553416003606) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 810733699934355484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 7084369478396991160372) (lf 1007691) (lf 1007691)) (node (lf 3457285) (lf 1044925283906158628) (lf 3457285) (lf 3457285))) (node (node (lf 990895282651873428) (lf 116553870311491) (lf 9002902911963730853926) (lf 990895282651873428)) (node (lf 2056363) (lf 8264916051025648255006) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 8265096208204882935862) (lf 1892515) (lf 1892515)) (node (lf 3293515) (lf 1130517868833275972) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 864774695835664408) (lf 114358336749576) (lf 1105927)) (node (lf 7181033515) (lf 6420241640352802766872) (lf 129755660517446) (lf 7181033515)) (node (lf 963880284776317062) (lf 98967589650476) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139654017663206) (lf 1144052852273938508) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11879440525) (lf 1008895937332641822) (lf 8781442893991406600212) (lf 11879440525)) (node (lf 8781505959783715651750) (lf 9371900836136794882072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309199059) (lf 100067235512366) (lf 16309199059) (lf 16309199059)) (node (lf 16510779624) (lf 1130517865075179532) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615985504407) (lf 954862082686738484) (lf 8781442902787499622436) (lf 100615985504407)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956932425629850) (lf 9371846808334429126708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 1130517866820010022) (lf 3391773) (lf 3391773))) (node (node (lf 6509813789) (lf 14362632278) (lf 11811618864) (lf 6509813789)) (node (lf 12953559197) (lf 98966650126366) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 954868679756578880) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 1062958374113345606) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 1144003925751349272) (lf 90169349013516) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 7895990173451506008088) (lf 8781713156148537688168) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 105564659515436) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577312605488510992432) (lf 9298122900026426048596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 6125057705276382412822) (lf 12013707411)) (node (lf 106114751783085) (lf 711654508132024348) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 109962840309806) (lf 121510330671253) (lf 121510330671253)) (node (lf 9335178535360133824700) (lf 1130511268139532302) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551489900678) (lf 1008906378532118582) (lf 127554355527716) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 10469605404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 9298167918430513791028) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 936845489918836784) (lf 3457325) (lf 3457325))) (node (node (lf 1400995) (lf 17047249022) (lf 8560226095687728234544) (lf 1400995)) (node (lf 8523341879) (lf 864777994974527518) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 9371900858127027437632) (lf 16577798375) (lf 16577798375)) (node (lf 3178857) (lf 16846340214) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 6494001586253917896712) (lf 1597575)) (node (lf 1035927981531652258) (lf 1144052852273938499) (lf 1071965570347876408) (lf 1035927981531652258)) (node (lf 12953575601) (lf 10604118046) (lf 12953575601) (lf 12953575601)) (node (lf 16040943819) (lf 8265096218100487585864) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 85769423708188) (lf 6125057700878335901710) (lf 1155085)) (node (lf 8707709976289488486540) (lf 9371765728147973521432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 117659287601196) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980549845) (lf 792718755695558664) (lf 16980549845) (lf 16980549845))) (node (node (lf 86321931657349) (lf 94568939651116) (lf 891795194289520662) (lf 86321931657349)) (node (lf 29140480991253) (lf 6715398554930970476572) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 954858786031042606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1843393) (lf 16845553686) (lf 1843393) (lf 1843393))) (node (node (lf 221195) (lf 1135012667535679552) (lf 936839987327336486) (lf 221195)) (node (lf 1548467) (lf 1008892085954936860) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 963870381587398710) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 2056248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 78582687194285503361908741) (lf 1597475) (lf 9076590792574226530312) (lf 78582687194285503361908741)) (node (lf 7046832165) (lf 6420178589958019465240) (lf 7674737355146901635140) (lf 7046832165)) (node (lf 97926681115941660810297348) (lf 1144001175227334686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138554371817644) (lf 963886874261880908) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 25840603750411) (lf 864780749256523806) (lf 127552879132686) (lf 25840603750411)) (node (lf 97318524510375) (lf 83570400526360) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1144008871808729132) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 698139315498287116) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1008901980485607470) (lf 6494001601647080685604) (lf 1237015)) (node (lf 846776247694688404) (lf 8264952078723155656732) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 9371765743541136310324) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 1071946881670430756) (lf 3326217) (lf 3326217))) (node (node (lf 2080563215) (lf 10939662412) (lf 8781587019075087368230) (lf 2080563215)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 963870383332311094) (lf 1990819) (lf 1990819)) (node (lf 3490125) (lf 1044942876092203076) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764852231) (lf 107212584878104) (lf 130851011411976) (lf 4764852231)) (node (lf 15772000427) (lf 94568200896536) (lf 127557308317776) (lf 15772000427)) (node (lf 1646665) (lf 9297969755648862617644) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 139652204838996) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14027202703) (lf 89620801781790) (lf 1062930883168108564) (lf 14027202703)) (node (lf 8781505959233624260750) (lf 1008889886931681304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 819750797209681966) (lf 16309182611) (lf 16309182611)) (node (lf 2072827) (lf 1062934733606715404) (lf 2072827) (lf 2072827))) (node (node (lf 118209782161559) (lf 98963563241524) (lf 1044925280483213348) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 98963563315252) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1130531060959739942) (lf 3359007) (lf 3359007))) (node (node (lf 4362313753) (lf 15033172035) (lf 1107982273275691056) (lf 4362313753)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1135012667535753280) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 1044949473161969744) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004103) (lf 783715955829489692) (lf 7674638245168773726220) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 9371729699350954491928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 864785693971841068) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 1144030862041284692) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 819749694678155308) (lf 7305649325995941199894) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 8264852999531353325596) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 9298059828740921819182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902398014) (lf 1130531059349127182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910025) (lf 1144014371850010678) (lf 135250937036836) (lf 1677910025)) (node (lf 4362543159) (lf 85769423781916) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 7379562420672666271798) (lf 8523620447) (lf 8523620447)) (node (lf 3391797) (lf 1044931880975925296) (lf 3391797) (lf 3391797))) (node (node (lf 6778363941) (lf 1144030862041055299) (lf 129754184122416) (lf 6778363941)) (node (lf 12953575607) (lf 864777997390446622) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 9371909865326282195008) (lf 16040911047) (lf 16040911047)) (node (lf 3178861) (lf 1071986461069115419) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155659) (lf 3309935) (lf 8781316786604770230280) (lf 155659)) (node (lf 810742502000967812) (lf 123158389456992) (lf 8781695110963702595632) (lf 810742502000967812)) (node (lf 12819292319) (lf 8265042151815214858270) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 9372081002112122585152) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 864776894858919964) (lf 1062926485121597452) (lf 900803497552822404)) (node (lf 130303739125901) (lf 8264952076524132401176) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 8265042159511796252716) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577880243) (lf 9372081014206750490710) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 94563100622883) (lf 9076536757075279380502) (lf 46732801155093)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 95665028431918) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718399) (lf 1130493676355878932) (lf 17114718399) (lf 17114718399))) (node (node (lf 31337759285257) (lf 12886237248) (lf 7231916401692590342182) (lf 31337759285257)) (node (lf 3825639449) (lf 10469900316) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 864791191529979958) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 1130533260654116912) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8560036922513145774088) (lf 1597587)) (node (lf 3825524773) (lf 6641530511643681980440) (lf 1071971067906097208) (lf 3825524773)) (node (lf 614467) (lf 954849989938020382) (lf 614467) (lf 614467)) (node (lf 68727060930637) (lf 9298167929425630068808) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474035109892) (lf 1144000075715338268) (lf 7674593210272011567118) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 7896071238244798824472) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 7896161321232462676012) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 1130511267736879112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136316053) (lf 1144008874291871788) (lf 1071939182068695062) (lf 117110136316053)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 9371909855430677545006) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 882795697320525860) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 13423370312) (lf 1098969576328593446) (lf 1286173)) (node (lf 1564843) (lf 9372080982320913285148) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 116560447045686) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 130852286480440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 878288798956634136) (lf 1062924286098341896) (lf 10000375941)) (node (lf 7046897713) (lf 711652309108768792) (lf 8707800059272789360708) (lf 7046897713)) (node (lf 8412670170696942895236) (lf 95669054717996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856897071) (lf 117655261069388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671480971) (lf 10940039198) (lf 90169885884436) (lf 10671480971)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060552) (lf 98967723868206) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577650871) (lf 1130500272888872972) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832446984211) (lf 864790095440904244) (lf 8707610890496253411364) (lf 47832446984211)) (node (lf 1098981675319459988) (lf 7379517370382741323804) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 8265006135112823734324) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 91269867438118) (lf 3293453) (lf 3293453))) (node (node (lf 855771350710796430) (lf 138551552344140) (lf 135251071254566) (lf 855771350710796430)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 1135007169977909302) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 1130534361507938372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355786375) (lf 954846689523949592) (lf 666609714423037964) (lf 13355786375)) (node (lf 1417261) (lf 9297933715856727310360) (lf 8781713142954398154832) (lf 1417261)) (node (lf 44535120453641) (lf 100067101294636) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913457) (lf 15033303136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96766553849992) (lf 1135014319085289502) (lf 114359142055956) (lf 96766553849992)) (node (lf 4362477615) (lf 9372080980121890029592) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879364) (lf 105564793733166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 738675560569667598) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171532423) (lf 100066497495094) (lf 8560172045895129923620) (lf 118208171532423)) (node (lf 105015642742935) (lf 9371810766343270563868) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 12080513076) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1130538757541249062) (lf 3309861) (lf 3309861))) (node (node (lf 1297089473536032792) (lf 16912449571) (lf 8781532981377116962864) (lf 1297089473536032792)) (node (lf 1564735) (lf 7822239229252087496734) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 12885819456) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 15570526312) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8781325793804024987656) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 891820483057057848) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 1008893184392658974) (lf 17114325151) (lf 17114325151)) (node (lf 15638241481) (lf 1135017065582264392) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 10469531676) (lf 114358605185036) (lf 5033287691)) (node (lf 130304812916909) (lf 7084369463003828371480) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747592) (lf 11543347244) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727329300565) (lf 1144052852273938544) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 91269531746326) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 117659421818926) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114833089) (lf 16845537300) (lf 17114833089) (lf 17114833089))) (node (node (lf 84122707067016) (lf 954870336271843392) (lf 8560081975002093977638) (lf 84122707067016)) (node (lf 499755) (lf 954848890426392604) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 7822320307239519846454) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 138001863180344) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 7231916385199915925512) (lf 1409359877)) (node (lf 3288653833) (lf 702645109854011416) (lf 16375513144) (lf 3288653833)) (node (lf 1663171) (lf 963857189192777758) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 9372081006510169096264) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 783713201077731358) (lf 96766553096206) (lf 95118293049483)) (node (lf 61026049810471) (lf 109961363914776) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 8265105209906579554348) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 10402988040) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 864786796906020910) (lf 8781541974282720559126) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 9371729701549977747484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778315) (lf 1135002771931398190) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 11007123492) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 1335372) (lf 108862791794726) (lf 121506572181645)) (node (lf 1466523) (lf 774706002426953758) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 138550679928886) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 891820486613844036) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 810737553325326360) (lf 7674737322161552801800) (lf 13221666949)) (node (lf 1400875) (lf 711652311524687896) (lf 114362497499206) (lf 1400875)) (node (lf 118210990497927) (lf 9297942734051098345516) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503521126143666995246) (lf 1135030259721961548) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745353871) (lf 954870333990141982) (lf 91269397528596) (lf 11745353871)) (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097864) (lf 7084369475098456277038) (lf 15034097864) (lf 15034097864)) (node (lf 2023669) (lf 891797947766325260) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 12080930868) (lf 96768029491236) (lf 100615582834835)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 109963242962996) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 891803996086911014) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140077751713934) (lf 14228414548) (lf 882802288551723056) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 9371729702649489375262) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 8265042170506912530496) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 16845946950) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 89620399128600) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 59926672416781) (lf 783709903146827800) (lf 130857722298476) (lf 59926672416781)) (node (lf 57729259970569) (lf 9297978762848117375020) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722499121) (lf 17046683760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114361021595784) (lf 1144021518340046878) (lf 130851816718356) (lf 114361021595784)) (node (lf 7583703085) (lf 6715326497336932417564) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319301) (lf 864786793483468846) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852565098911132447113276) (lf 85221681070094) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 8781541981979301953572) (lf 7895918115861830975622)) (node (lf 1107989974220161174) (lf 900805694897848348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 8265105214304626065460) (lf 16980386013) (lf 16980386013)) (node (lf 3375405) (lf 1130511270421233712) (lf 3375405) (lf 3375405))) (node (node (lf 417827) (lf 17046683683) (lf 8781541988576371720240) (lf 417827)) (node (lf 8523358271) (lf 9297978755151535980574) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 8265096213702441074752) (lf 7986798663) (lf 7986798663)) (node (lf 3228003) (lf 16846258284) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 90169080578056) (lf 1138823)) (node (lf 100617059360903) (lf 138551552344176) (lf 1062957271447273528) (lf 100617059360903)) (node (lf 4362575929) (lf 116558836432926) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 13422690376) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 1008895937198424092) (lf 129751768203276) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 8264961083723387158552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 1135001672419475500) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443662517) (lf 738675560167014408) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626131) (lf 963864889196724268) (lf 8707655918795945803798) (lf 99516339626131)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 139649654702126) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072801) (lf 792718756635082774) (lf 2072801) (lf 2072801))) (node (node (lf 237595) (lf 105564055928896) (lf 9076590809066900946982) (lf 237595)) (node (lf 417835) (lf 963856089681149980) (lf 417835) (lf 417835)) (node (lf 6510321745) (lf 9298059833138968330294) (lf 6510321745) (lf 6510321745)) (node (lf 3473729) (lf 138002668585016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 8560081958509419560968) (lf 4630618117)) (node (lf 7046750217) (lf 702645112269930520) (lf 1071986461069115448) (lf 7046750217)) (node (lf 55531042086981) (lf 9298167906335885885470) (lf 55531042086981) (lf 55531042086981)) (node (lf 138554371817700) (lf 917580) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 95118293049477) (lf 878300893987373086) (lf 108861181181966) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 10201169944) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 1008900882047959084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 65427854778423) (lf 1062934733338279944) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230218758660702340) (lf 11678277678) (lf 129752439291926) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 7379517383576880857140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 1062939679260966939) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873420) (lf 116561319460940) (lf 9076689888258703278118) (lf 990895282651873420)) (node (lf 2056347) (lf 774706004842872862) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 954863184077553718) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 13153894427) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 8560226073697495678984) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 6715389545532692463640) (lf 130855172161606) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 7822230229749414133804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 117661971955796) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026924173) (lf 1008893184392585246) (lf 891794094777892884) (lf 14026924173)) (node (lf 8781442908838841073806) (lf 963853890657894424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 7822239238048180518958) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 10403020812) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 1008905283517022260) (lf 9076590807967389319204) (lf 118208171548823)) (node (lf 65424633258023) (lf 7379562406379015110684) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 12080218164) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 11141341222) (lf 3440925) (lf 3440925))) (node (node (lf 4362330137) (lf 14362001475) (lf 1044931877552980016) (lf 4362330137)) (node (lf 16980123837) (lf 7896017198347805163550) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 963875879145537600) (lf 15638241445) (lf 15638241445)) (node (lf 3473755) (lf 1130533262130511942) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4899151881) (lf 734173611149213724) (lf 91268860657676) (lf 4899151881)) (node (lf 90673421184014633310388236) (lf 8264925054926368129048) (lf 9076870068527682142312) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 7822284272944942678060) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577312605488510795824) (lf 9298167936022699835476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 6493992586751244533782) (lf 14161191059)) (node (lf 11879702701) (lf 86871887822876) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 7822320302841473335342) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 1130512367651176462) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 100066497790006) (lf 129753378816036) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 954848888547278876) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 9371954894725486215220) (lf 16980353181) (lf 16980353181)) (node (lf 3506477) (lf 1130517867491098672) (lf 3506477) (lf 3506477))) (node (node (lf 1466531) (lf 1008922871206674499) (lf 8707800048277673082928) (lf 1466531)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 8265105220901695832128) (lf 15638257863) (lf 15638257863)) (node (lf 3211625) (lf 1062977065811017832) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 747672308692598792) (lf 1204363)) (node (lf 1035923583015338118) (lf 1144052856904466556) (lf 1098987168514752568) (lf 1035923583015338118)) (node (lf 12953559217) (lf 138549069316126) (lf 12953559217) (lf 12953559217)) (node (lf 16040943787) (lf 954873079682203720) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 107212853608476) (lf 6493992582353198022670) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 7379562404179991855128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 123156845821996) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980549813) (lf 1130500272620437512) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339658901) (lf 94565516730412) (lf 936831191234314262) (lf 99516339658901)) (node (lf 64324987412517) (lf 7084333436405832597532) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 9371900848231422787630) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139654889996480) (lf 747687708499165220) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1286299) (lf 1135014321366990912) (lf 11140530214) (lf 1286299)) (node (lf 1548459) (lf 9298167905236374257692) (lf 1548459) (lf 1548459)) (node (lf 123709958095056) (lf 1008906378532192310) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178821) (lf 127553751547960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 734172511369134104) (lf 882780298319167496) (lf 9463472261)) (node (lf 3825508361) (lf 6641539518842936737816) (lf 108864805060676) (lf 3825508361)) (node (lf 117111478853765) (lf 9372080983420424912926) (lf 117111478853765) (lf 117111478853765)) (node (lf 138554371768492) (lf 1008922871206674508) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 25840603750407) (lf 864777994370547742) (lf 130851414065166) (lf 25840603750407)) (node (lf 105015240155303) (lf 1134990677303197720) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 9372080991117006307372) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783959) (lf 738675560435449868) (lf 17114783959) (lf 17114783959))) (node (node (lf 30238650343447) (lf 95668451278894) (lf 747687701855387684) (lf 30238650343447)) (node (lf 1098981675319574692) (lf 810733702350274588) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 864790089602433076) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 1130537657895387172) (lf 3178765) (lf 3178765))) (node (node (lf 4228112399) (lf 7516815427) (lf 127554489745446) (lf 4228112399)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 9371909859828724056118) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 1130531062973005892) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 10939990040) (lf 134149546344456) (lf 4765048839)) (node (lf 11745452171) (lf 7822194189957278826520) (lf 129756331606096) (lf 11745452171)) (node (lf 44535120453701) (lf 9371756731943835041836) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 123159664394326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879424137) (lf 86868935335966) (lf 1071938082557067284) (lf 11879424137)) (node (lf 1450033) (lf 9298167903037351002136) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 9297978763947629002798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 1130533258238197772) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 1062939679261130788) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 7896071240443822080028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321693) (lf 1135006070465986612) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 1062940781927301158) (lf 3408159) (lf 3408159))) (node (node (lf 6509797401) (lf 15033983072) (lf 7305793455477668479024) (lf 6509797401)) (node (lf 12684992669) (lf 9371756724247253647390) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 1144019866924712000) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 1130531063778312272) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10268778629) (lf 878297595318222876) (lf 96766418878476) (lf 10268778629)) (node (lf 97318390292645) (lf 7084360455804573614104) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 9298023798844391161900) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986913395) (lf 9372081013107238862932) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 864785690750451747) (lf 90170020102166) (lf 1220629)) (node (lf 1466419) (lf 711654510547943452) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 11677564974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544365527102) (lf 1062934733740933134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825410071) (lf 900827140743299136) (lf 8707908128071660404772) (lf 3825410071)) (node (lf 35737953558553) (lf 1134992876326453276) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 864791189114060854) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 1130531061630828592) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338053) (lf 117658683834454) (lf 130853695766576) (lf 29140078338053)) (node (lf 12953575599) (lf 9298023791147809767454) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 1008911877164236864) (lf 16040911015) (lf 16040911015)) (node (lf 3244397) (lf 1130534364192292972) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 675614714654539784) (lf 286739)) (node (lf 1026919682631049378) (lf 1135030262339436640) (lf 8781713125362212110384) (lf 1026919682631049378)) (node (lf 17114325175) (lf 10603823134) (lf 17114325175) (lf 17114325175)) (node (lf 7584161865) (lf 13422395464) (lf 7584161865) (lf 7584161865))) (node (node (lf 1138699) (lf 878307490923020316) (lf 107761535320076) (lf 1138699)) (node (lf 103915728511141) (lf 810731503327019032) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 900814490990870572) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224480056519836713138) (lf 1135030259722092640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 94568939356204) (lf 6494001593950499291158) (lf 46732801187861)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1135002771931103278) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9408965512754617893054) (lf 85222083723284) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410057) (lf 12885450816) (lf 7305703377987562766374) (lf 3825410057)) (node (lf 4362543129) (lf 138548935098396) (lf 4362543129) (lf 4362543129)) (node (lf 17114603743) (lf 9298023804341949300790) (lf 17114603743) (lf 17114603743)) (node (lf 3391803) (lf 1071953478740197424) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 8707610875103090622472) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 6715317487938654404632) (lf 15570108472) (lf 2617548809)) (node (lf 680003) (lf 9298113863140357341214) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 9371954905720602493000) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 774708756708950046) (lf 91268994875406) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 8265096202707324796972) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664330421) (lf 1130512367248523272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 1144008871808360492) (lf 107762206408726) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 8264925057125391384604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761931) (lf 1008901981559586862) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 891802896575283236) (lf 3227907) (lf 3227907))) (node (node (lf 1946329101) (lf 1008916278633300040) (lf 1107976775717552166) (lf 1946329101)) (node (lf 1564827) (lf 6420241643651337650206) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 117659958689846) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 138004682096696) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 1071931485487300616) (lf 11074117765)) (node (lf 7046832137) (lf 86871619387416) (lf 127556503011396) (lf 7046832137)) (node (lf 1026937276495052932) (lf 7895990184446622285868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574767) (lf 1135024762163740748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 10603749406) (lf 8707601874500905631764) (lf 11745222795)) (node (lf 131403384971431) (lf 10201464856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052884082760) (lf 8264952088618760306734) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140204310323415) (lf 85221546852364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832447049751) (lf 864790088998453300) (lf 8781397866791225835556) (lf 47832447049751)) (node (lf 1499191) (lf 819740899189112860) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 864790092018352180) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 137999849816102) (lf 3162383) (lf 3162383))) (node (node (lf 999886538786652302) (lf 139648916504652) (lf 8707908129171172032550) (lf 999886538786652302)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 1144014369366868022) (lf 7852630117) (lf 7852630117)) (node (lf 3359063) (lf 1130517868967493702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 963859940656201752) (lf 6051207673089068548108) (lf 10134610055)) (node (lf 24741897609229) (lf 9371720692151699734552) (lf 129757942218856) (lf 24741897609229)) (node (lf 57729259986953) (lf 7822239236948668891180) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 138553498501216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114358739894408) (lf 1144001175226703902) (lf 8781587009179482718228) (lf 114358739894408)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 12544200348022960848916) (lf 7822284274044454305838) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347516) (lf 747682759824424974) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782210711) (lf 100060658950198) (lf 108862657576996) (lf 118209782210711)) (node (lf 135801968320663) (lf 900805692481929244) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 138550545711156) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 96767425577008) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 16912769148) (lf 108863462883376) (lf 303139)) (node (lf 4362592311) (lf 7896026205547059920926) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 138551351017536) (lf 7047274567) (lf 7047274567)) (node (lf 3539297) (lf 16846225512) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 6493992579054663139336) (lf 1204357)) (node (lf 1368103) (lf 1144037459110920259) (lf 936856480001851448) (lf 1368103)) (node (lf 9371810785588483047582) (lf 86868935409694) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108541542600) (lf 1144024264971223112) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 13087506460) (lf 8560226075896518934540) (lf 9597722763)) (node (lf 130304007577741) (lf 819738700165857304) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 963864884029259820) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329169461) (lf 698134917183275016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657363) (lf 11543273516) (lf 792716001547780118) (lf 86321931657363)) (node (lf 16308920467) (lf 7895981168451274506268) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 123156980039726) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089185) (lf 1044920335634071572) (lf 2089185) (lf 2089185))) (node (node (lf 10268885140) (lf 1008911880586788928) (lf 8707655927592038826022) (lf 10268885140)) (node (lf 516147) (lf 9298113862040845713436) (lf 516147) (lf 516147)) (node (lf 17114587295) (lf 7896107283534492270646) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 108862053597240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7305703361494888349704) (lf 4630585349)) (node (lf 7046832167) (lf 85772107743256) (lf 16509747256) (lf 7046832167)) (node (lf 1728707) (lf 9298122870339612098590) (lf 1728707) (lf 1728707)) (node (lf 110016382146554406048989228) (lf 14227767372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537246853) (lf 878297595452440606) (lf 8781442890692871716878) (lf 10537246853)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 963864885774172204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826975260759) (lf 16845438984) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6641530511650192507012) (lf 864786790463569966) (lf 114359276273686) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 7084360458003596869660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778267) (lf 1144009971320356910) (lf 778267) (lf 778267)) (node (lf 3416479) (lf 11006861348) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 622659) (lf 8707755006783841157158) (lf 846763051944411276)) (node (lf 2056371) (lf 94568603549726) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 139650191573046) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 1130512371275055172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 819744752580083736) (lf 108860778528776) (lf 13221798021)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 8560226107782356140102) (lf 3154485291)) (node (lf 127008023044231) (lf 9371729710346070769708) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485231) (lf 1144037459110920268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 963859941058854942) (lf 792714902036152340) (lf 783713206178758790)) (node (lf 131404458745999) (lf 8265096191712208519192) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 7379517380278345973806) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 1130512367516958732) (lf 2023657) (lf 2023657))) (node (node (lf 118207768879251) (lf 12080144436) (lf 8560081973902582349860) (lf 118207768879251)) (node (lf 65424767508519) (lf 8264961085922410414108) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 8265042163909842763828) (lf 2056395) (lf 2056395)) (node (lf 3326229) (lf 1130512369261789222) (lf 3326229) (lf 3326229))) (node (node (lf 2080612377) (lf 14227767363) (lf 891809487940681776) (lf 2080612377)) (node (lf 12953559221) (lf 7379508364282998194206) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 900825486107148352) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 1044943975603830854) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 83570400452632) (lf 738667308461096972) (lf 13355901063)) (node (lf 59926403915789) (lf 95667712540696) (lf 135255768875116) (lf 59926403915789)) (node (lf 57729796874249) (lf 9371765739143089799212) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454063665) (lf 139654889193596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82814444134824463330082835) (lf 783720904101576748) (lf 8781695095570539806740) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 7084261378811794538524) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 9371810776238875213870) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980484317) (lf 882790748645785614) (lf 16980484317) (lf 16980484317))) (node (node (lf 7896026205551489900690) (lf 954863182198366262) (lf 9002902910864219226148) (lf 7896026205551489900690)) (node (lf 1107986125593821334) (lf 9298059818845317169180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 963869283820683316) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 891809493645049904) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 17046986878) (lf 9076689893756261417008) (lf 1351843)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 954868681635692608) (lf 6912794663) (lf 6912794663)) (node (lf 3260771) (lf 16846274670) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8707601867903835865096) (lf 1204359)) (node (lf 127005875364007) (lf 139648916504688) (lf 13288128568) (lf 127005875364007)) (node (lf 4362543153) (lf 117658348077086) (lf 4362543153) (lf 4362543153)) (node (lf 15906726091) (lf 138551887888456) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 1008913529384468508) (lf 6051207674188580175886) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 819738702581776408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 1144008871808434220) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576181) (lf 747682759421771784) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670547) (lf 1008900885470511148) (lf 8781442895090918227990) (lf 117108525670547)) (node (lf 31339638579221) (lf 9371720694350722990108) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 7896161322331974303790) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072769) (lf 85222217941014) (lf 2072769) (lf 2072769))) (node (node (lf 253979) (lf 105560633008192) (lf 882796790993584166) (lf 253979)) (node (lf 94905178124558540946620442) (lf 9298122869240100470812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 9371846809433940754486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 458779) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 8707655911099364409352) (lf 4630683653)) (node (lf 3825606693) (lf 9371648634557661675544) (lf 1099008059235991608) (lf 3825606693)) (node (lf 46734412128261) (lf 9371954882630858309662) (lf 46734412128261) (lf 46734412128261)) (node (lf 1135037413930598572) (lf 16912449612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907278172292) (lf 819744752982736926) (lf 114358739402766) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 954846689524023320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 9298167914032467279916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783987) (lf 1130533257969762312) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957683957892) (lf 13087653934) (lf 130851950936086) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 7822230220953321111580) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 100067638165556) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1062939682415673380) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 117658683621452) (lf 114360350015526) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 9297933719155262193694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 9298113876334496874550) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 13154607172) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 89620398833688) (lf 127552476479496) (lf 1543626759)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 8781695123058330501190) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 8264952087519248678956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877742) (lf 123159530176596) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11879440521) (lf 1008913529518686238) (lf 936830091722686484) (lf 11879440521)) (node (lf 8781505959783715651726) (lf 9298122867041077215256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 1040507) (lf 16845471756) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834823) (lf 1008905279020490804) (lf 891802890870915108) (lf 100615582834823)) (node (lf 65424633159703) (lf 864776895462899740) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 954862082686812212) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 16845684774) (lf 3490077) (lf 3490077))) (node (node (lf 6509813785) (lf 14362894422) (lf 1062946276330897456) (lf 6509813785)) (node (lf 12685058221) (lf 8264952079822667284510) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1008911876090331200) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 1130534361642156102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205143286557491204) (lf 878288799225069596) (lf 792710503989641228) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 783709905562746904) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 7896071249239915102252) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577312605488242360368) (lf 9371954912317672259668) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 810742495423397932) (lf 738672806019235862) (lf 12013723795)) (node (lf 12953460911) (lf 7822131141761518780444) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 8265042160611307880494) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902529118) (lf 16845488142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 130852890460196) (lf 1253401)) (node (lf 3825655861) (lf 963856087936237596) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1135006070466281524) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 11812429872) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 116555749425219) (lf 8781587024572645507120) (lf 1351717)) (node (lf 8523341871) (lf 7896071241543333707806) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 963875880890449984) (lf 15638257831) (lf 15638257831)) (node (lf 3309929) (lf 1130533264412213352) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 7231871349203642138632) (lf 1335435)) (node (lf 1035927981061849222) (lf 5829873772398985314328) (lf 13959299128) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 139648580960286) (lf 106115624304816) (lf 106115624304816)) (node (lf 9224444023324234301610) (lf 9371900862525073948744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217674757) (lf 1134996726765027356) (lf 738668407972724750) (lf 42334217674757)) (node (lf 8707709976289488437388) (lf 864774696439644184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 11543642156) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547861) (lf 85221278416904) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 107213927350316) (lf 10066788374) (lf 117108525703317)) (node (lf 31339638464533) (lf 7379481341585722294300) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 8265105211006091182126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 792723704772952100) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 1144019869408149568) (lf 1044926379994841126) (lf 1302683)) (node (lf 1548443) (lf 9371954881531346681884) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 100063074943030) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 138004279394360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 878287699444989976) (lf 891787497708126216) (lf 10000343173)) (node (lf 7046897701) (lf 6715326495137909162008) (lf 8781541999571487998020) (lf 7046897701)) (node (lf 1026937276696404162) (lf 6715398563727063498796) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 116555749425228) (lf 1957999) (lf 1957999))) (node (node (lf 1215988393071165446) (lf 878307491057238046) (lf 6051207677487115059220) (lf 1215988393071165446)) (node (lf 97318524477583) (lf 1143997876692156440) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 7084360467899201519662) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783927) (lf 747682759690207244) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830836387863) (lf 1135002774548742190) (lf 7305658340891777351716) (lf 47830836387863)) (node (lf 1098981675319574676) (lf 9297969746852769595420) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 105565196386356) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 792724804284579878) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572064459407374) (lf 13087146060) (lf 129753513033766) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 783713201681711134) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 1008906379606097974) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1062957274601717828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 135249057988616) (lf 9597689991)) (node (lf 15772016811) (lf 7895981166252251250712) (lf 130855843250256) (lf 15772016811)) (node (lf 57729259987013) (lf 7084369473998944649260) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946257) (lf 14362214486) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026907785) (lf 107212987826206) (lf 107762072190996) (lf 14026907785)) (node (lf 3288719405) (lf 9371954879332323426328) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 9371765740242601426990) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 1071941932861472780) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 1144013272338382900) (lf 1071946878650089508) (lf 118208171532435)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 1144013269854945332) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1130533259983028262) (lf 3490079) (lf 3490079))) (node (node (lf 6510092317) (lf 1335408) (lf 7674728336952530599984) (lf 6510092317)) (node (lf 16980091053) (lf 7084369466302363254814) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 116561118134336) (lf 16443547813) (lf 16443547813)) (node (lf 3440993) (lf 1062963871671484496) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490004101) (lf 810737553593761820) (lf 882782497342423052) (lf 13490004101)) (node (lf 97318390292621) (lf 810731500911099928) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 1008923971792142422) (lf 16443662547) (lf 16443662547))) (node (node (lf 29138736029715) (lf 864785697394393132) (lf 8560027923010472411158) (lf 29138736029715)) (node (lf 3691421747) (lf 9297870667660967264284) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 954858784151928878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457101795695841518534718) (lf 1071941932995690510) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31337759301641) (lf 105564055633984) (lf 8781695104366632828964) (lf 31337759301641)) (node (lf 3825655833) (lf 1144000075715411996) (lf 3825655833) (lf 3825655833)) (node (lf 8523604055) (lf 105565330604086) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 1062946276330831899) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044026257412) (lf 1135024764781297750) (lf 134152230699056) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 9298167925027583557696) (lf 16577781959) (lf 16577781959)) (node (lf 3309933) (lf 78074452492296) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 82472499068936) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1135030259721961539) (lf 9003074054247129382960) (lf 1026915284114751620)) (node (lf 12819226783) (lf 954849988058906654) (lf 12819226783) (lf 12819226783)) (node (lf 13282160193960349040712) (lf 1008916274136842312) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 107212853313564) (lf 108861046964236) (lf 1006739467)) (node (lf 97318390243469) (lf 9297969744653746339864) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9298059827641410191404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007157) (lf 1144037459111051360) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122309) (lf 94563100811308) (lf 747680005273993238) (lf 46732801122309)) (node (lf 16308936883) (lf 7379472334386467536924) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 1144009971320061998) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2089213) (lf 137998641856532) (lf 2089213) (lf 2089213))) (node (node (lf 84122774184073) (lf 13087801408) (lf 7674638259462424887334) (lf 84122774184073)) (node (lf 11511056563710617616408) (lf 139648446742556) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101321375) (lf 9371810780636921724982) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 1130534360165761072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3506557) (lf 8781397851398063046664) (lf 1089541)) (node (lf 7046750245) (lf 7084252369413516525592) (lf 15838576696) (lf 7046750245)) (node (lf 1614019) (lf 9371900839435329765406) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 1135017065582559304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537246859) (lf 774706001822973982) (lf 792711603501269006) (lf 10537246859)) (node (lf 61026184060943) (lf 864774698855563288) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 954857686519414828) (lf 44535388872717) (lf 44535388872717)) (node (lf 134705544077493) (lf 1130517864806744072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 810743601377476654) (lf 108861718052886) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 783712104586002460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761883) (lf 9298167915131978907694) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 1130512369127571492) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 107763280150566) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 6715389548831227346974) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 123157516910646) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 138005084799032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 774702703288090648) (lf 7674728314962298044424) (lf 13221601413)) (node (lf 7046897673) (lf 7895918115857467949080) (lf 129755526299716) (lf 7046897673)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 1144031961552699468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671480967) (lf 13087522846) (lf 747678905762365460) (lf 10671480967)) (node (lf 131403384971407) (lf 138548666662936) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756680) (lf 810743597954924590) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140204310192311) (lf 882790748511567884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984199) (lf 878307492533633076) (lf 792723698129174564) (lf 47832446984199)) (node (lf 31339772796967) (lf 100066027552796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 9298023803242437673012) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 882796796832153638) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 139646433067075) (lf 8781713119864653971494) (lf 999903581552459926)) (node (lf 4094009373) (lf 783713204097630238) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 9372080996614564446262) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 13288128539) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 1008895936929988632) (lf 675616913677795340) (lf 11208351879)) (node (lf 26941055082509) (lf 6715398552731947221016) (lf 130857453863016) (lf 26941055082509)) (node (lf 57729796874309) (lf 7896026213243641315372) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722695761) (lf 139653010145376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114361021612172) (lf 1144003926154002462) (lf 127553281785876) (lf 114361021612172)) (node (lf 62126769446959) (lf 6420178592157042720796) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 7896071250339426730030) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675216444) (lf 1130494775464869902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145159) (lf 12215148598) (lf 8560181053094384680996) (lf 118209782145159)) (node (lf 855784546461073558) (lf 109961632350236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369885) (lf 139650057355316) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 138000520904752) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 16912449603) (lf 8560181059691454447664) (lf 319523)) (node (lf 4362592303) (lf 8264961087021922041886) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 139650862661696) (lf 7986864231) (lf 7986864231)) (node (lf 3162467) (lf 15838576667) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 738665109437841416) (lf 1335429)) (node (lf 3691372583) (lf 138549404860528) (lf 13153894456) (lf 3691372583)) (node (lf 1581121) (lf 1134993975838081054) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 117661166649416) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 954852741669879836) (lf 8707800028486463782924) (lf 11476770955)) (node (lf 130304812884133) (lf 100065759117336) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 1008900880974053420) (lf 7181279307) (lf 7181279307)) (node (lf 13724904574675183108148) (lf 1130480481410842632) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 13087637548) (lf 96767089967126) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 8264916049926136627228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 11677859886) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089153) (lf 1062934734143586324) (lf 2089153) (lf 2089153))) (node (node (lf 10268885128) (lf 1008911876090257472) (lf 8781442903887011250214) (lf 10268885128)) (node (lf 516139) (lf 9371900838335818137628) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 8265042165009354391606) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 138001997414456) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 7674638242969750470664) (lf 1409392645)) (node (lf 3825524745) (lf 7895909108658213191704) (lf 1062977062656868408) (lf 3825524745)) (node (lf 1613893) (lf 9371909846634584522782) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 14362001484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 1071934784022183950) (lf 11610988677)) (node (lf 91276186993368266130636814) (lf 900803495874592792) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826975162455) (lf 1044920334828765192) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822122132367603810436) (lf 900815593925050414) (lf 8781587010278994346006) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 7379508363183486566428) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 9372080992216517935150) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 16845668388) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 1597516) (lf 8781541983078813581350) (lf 990878240020267148)) (node (lf 1400987) (lf 7822194193255813709854) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 7896161326730020814902) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 936856485035114564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 864780748853870616) (lf 9076689871766028861448) (lf 7231862348606289805445)) (node (lf 3020251147) (lf 9371657641756916432920) (lf 127556637229126) (lf 3020251147)) (node (lf 1035945575462789314) (lf 810742496027377708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203773452463) (lf 139646433361996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722761) (lf 963877533244899358) (lf 96766955749396) (lf 9597722761)) (node (lf 7010555477762724118670) (lf 954846691403137048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 819750794793762862) (lf 14430150867) (lf 14430150867)) (node (lf 2007273) (lf 936833944040112140) (lf 2007273) (lf 2007273))) (node (node (lf 87421443301511) (lf 13087703092) (lf 8707655926492527198244) (lf 87421443301511)) (node (lf 65424767508503) (lf 9297978754052024352796) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 900818889037381684) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 936839992360697894) (lf 3375389) (lf 3375389))) (node (node (lf 4362330141) (lf 14228676692) (lf 936845484885475376) (lf 4362330141)) (node (lf 12953559213) (lf 810734799445983262) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 12885524544) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 1130531063107223622) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 1134996726496591896) (lf 7305649320498383061004) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 7822203197156533583896) (lf 135256305746036) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 864785691555921964) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577312605488510992464) (lf 963886876006727764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 783720897659125804) (lf 9003074038853966594068) (lf 10134659219)) (node (lf 7583834161) (lf 7379409283991684235292) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 900815588086579246) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980484285) (lf 882783600545136654) (lf 16980484285) (lf 16980484285))) (node (node (lf 7896026202252887867526) (lf 1008906383028650038) (lf 114360215797796) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 9371846795140289593372) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 1008905280094470196) (lf 16980353237) (lf 16980353237)) (node (lf 3440941) (lf 1130512369932877872) (lf 3440941) (lf 3440941))) (node (node (lf 1368227) (lf 17046683715) (lf 114361021104176) (lf 1368227)) (node (lf 4228309023) (lf 7379562407478526738462) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 9298113881832055013440) (lf 16040927463) (lf 16040927463)) (node (lf 3309923) (lf 16846323828) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 8781388844198808289288) (lf 1335431)) (node (lf 819750800901554310) (lf 1144052854756982908) (lf 1044943972181000248) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 123155906297886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726059) (lf 139651399532616) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 89620667564060) (lf 675618013189423118) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 9297978751853001097240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656485138570) (lf 116559775957036) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980549861) (lf 1130494775062216712) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283283) (lf 1008900880973979692) (lf 9076590800270807924758) (lf 117110136283283)) (node (lf 64325255864371) (lf 6641611578635998052380) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 8265096203806836424750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980385985) (lf 1130512368188047382) (lf 16980385985) (lf 16980385985))) (node (node (lf 221203) (lf 1135012670153392192) (lf 891803990382542886) (lf 221203)) (node (lf 1564861) (lf 9371909845535072895004) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 12214435894) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 1269816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 8781442887394336833544) (lf 4630814725)) (node (lf 3288637449) (lf 6346391613663047041048) (lf 1108016358136594488) (lf 3288637449)) (node (lf 97926681079912863791333380) (lf 1134993975838375966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307833233580) (lf 17046683724) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 878301993499017246) (lf 8781587005880947834894) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 963853888912982040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 9371954890327439704108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880279) (lf 1130534357481406472) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309060) (lf 1008901984982138926) (lf 8781695096670051434518) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 8264961099116549947444) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 1130533259848810532) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 123151745384515) (lf 8560226090190170095654) (lf 1302559)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8265105215404137693238) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 16845930564) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 83567984533528) (lf 129751499767816) (lf 2617368583)) (node (lf 11611234443) (lf 774702703892070424) (lf 9076870049835984470086) (lf 11611234443)) (node (lf 1035945575395639430) (lf 810742498443296812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663150) (lf 14227996756) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14026924169) (lf 86868935073822) (lf 9932570644) (lf 14026924169)) (node (lf 8781505959783715618958) (lf 9371909843336049639448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 1007723) (lf 1044920335097200652) (lf 1007723) (lf 1007723))) (node (node (lf 118207768879239) (lf 98966986162228) (lf 11006312484) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 105563585773596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 1008905279020564532) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 1044926383417786406) (lf 3522845) (lf 3522845))) (node (node (lf 6510092319) (lf 15033720928) (lf 1071953475719856176) (lf 6510092319)) (node (lf 12685058205) (lf 810734801861902366) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 105560633081920) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 16846028880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778631) (lf 774708756574732316) (lf 7305703363693911605260) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 9297942723055982067736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577312604388730732592) (lf 1135023662652325972) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 7231862349700968775702) (lf 14161207443)) (node (lf 12953460909) (lf 7895918118056491204636) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 900815590502498350) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902529086) (lf 1044920335231418382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 1135007169977540662) (lf 134151425392676) (lf 1677910037)) (node (lf 31339772813337) (lf 1008892084881031196) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 9372080995515052818484) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 16845766704) (lf 3457327) (lf 3457327))) (node (node (lf 3557138469) (lf 1135023662652096579) (lf 127555160834096) (lf 3557138469)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 9298122889031309770816) (lf 16577847527) (lf 16577847527)) (node (lf 3359083) (lf 1130534363923857512) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 7305658325498614562824) (lf 1597579)) (node (lf 8486322024707295297670) (lf 6346382606463792283672) (lf 1044949469739221048) (lf 8486322024707295297670)) (node (lf 565315) (lf 7896161313535881281566) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 963880278936961096) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 90169483231246) (lf 42334217805837)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 138550008840236) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547829) (lf 137997836550152) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 1135001675037114412) (lf 1044917583901818902) (lf 99516071190661)) (node (lf 64325255864357) (lf 783712102170083356) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 963865985285799982) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 90170355810340) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 109964249628744) (lf 1062940778772758566) (lf 1269907)) (node (lf 2056381) (lf 1134992876326748188) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1135007169977614390) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 129752774836280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 734173610880778264) (lf 9127264264) (lf 11074084997)) (node (lf 7046733833) (lf 7084261376612771282968) (lf 114362363281476) (lf 7046733833)) (node (lf 954873085387358340) (lf 7084333445201925619756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826572574827) (lf 1135023662652096588) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1215997189164187654) (lf 86866519416862) (lf 675621311724306452) (lf 1215997189164187654)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 7379508373079091216430) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 1130494775330652172) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718279) (lf 1144009973803499566) (lf 91270471270436) (lf 47830433718279)) (node (lf 1098977826827436180) (lf 9371756723147742019612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 7822284277342989189172) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 792724802137096230) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 138549404860492) (lf 130853024677926) (lf 105014031999119)) (node (lf 8389140541) (lf 95668115193886) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 9298167919530025418806) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 1130533261996294212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 8707908112678497615880) (lf 10134560903)) (node (lf 15771984011) (lf 8264916047727113371672) (lf 8707908152260916215888) (lf 15771984011)) (node (lf 40136939708425) (lf 7379517379178834346028) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 138552827412566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202701) (lf 1134996726899245086) (lf 108861583835156) (lf 14027202701)) (node (lf 35737416622125) (lf 1134990677303492632) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 7379562416274619760686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 1130534357749841932) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 7305793448880598712356) (lf 118209782145171)) (node (lf 135801968418983) (lf 864776897878818844) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 117659824472116) (lf 8389369941) (lf 8389369941)) (node (lf 3211553) (lf 1071947981182058534) (lf 3211553) (lf 3211553))) (node (node (lf 6510092313) (lf 917571) (lf 107763951239216) (lf 6510092313)) (node (lf 16980091037) (lf 819741998700740638) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 117660629778496) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 1130533262801600592) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187370117) (lf 819744752848519196) (lf 936825693676175372) (lf 110511187370117)) (node (lf 130304007577771) (lf 98966247473176) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 900814488574951468) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662515) (lf 9371954913417183887446) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 864785690951942188) (lf 8781388851895389683734) (lf 29139004497941)) (node (lf 3691405331) (lf 9371657643955939688476) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 963865983540887598) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783983) (lf 1130534357884059662) (lf 17114783983) (lf 17114783983))) (node (node (lf 1677893641) (lf 105558217089088) (lf 9003074047650059616292) (lf 1677893641)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 7822284278442500816950) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 1062946279485440048) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 1144031961552699459) (lf 135251742343216) (lf 99517413499013)) (node (lf 17114341567) (lf 900806791993557022) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 1135012667536048192) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 666607515399782408) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p34816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f460618024a79f0cc41da429d80c207bc15e821a852f0a5c1cd829ca79b1b0c36853cb88e64bca9e4c65b0c0d1e2629983950f121f529e3c063278b17e497953c38c2618ca9e0c5d727254a7e200929e8eab1d541ca87898fc61e223b2c78d0ec94efe0dc808701791d1e3d388150e8e02f29dec58926254eee213804108894ee60308082a5c307bc1b292e0843f07bc10f81c28f8320843e053b780de4b529afc0f30aa113c6278935e8873107c21c53b58bca11229a8c06b03de0d949a853b3812215429d8c06925ad144630a85508a17144428544538852018c22953af8b921384347474590321d123ffc8150ffd4eb613585c7095618b29d5c01b01991e0e416878307294e262e69388a75316cc32a53a7885217cc23c8452a59f07bc96753a58d860db227fc187010513ee27d853709fd4e8e361851c8887109c22153a1855a4e7e22480bf26f21e9a9cec571035d4e6e2d18654a733151c2a08516a72f10749cac39b059d4e4e2138047088118b6307862ca7230af4984538f8b5e16c4012450b8a1615429c6c5e908911fa60ac818e8d6b184c32886b50b751e8640d87e90b3d1ca639487a0a7171eac32587d710054e263098636a70f0a9432553858c2619529c1c25d07694e060d48134843b07bc10e537f88164cc62c681c68a3f10a423993308a3b147429f851ea6fb01bc971537b899e146a32cc4270cb10dbe02f808286db0db41d0836ea6f320543a35377801a00240b45375801205aa227c429089d0d0e0348452867f0d0c1cc833ea6e715a49b8c5830b354b3e03792cea6df054c2c5851aa6db04742b884f882e30efc1dc83bb18b105b60b8801502d94dae0f6804504054da61c1837506fe2a2a9b3c0ef025918ee2b4859a8c7318ec2d18638a6cb20943b8c80b0ee14d8e36584f8a6c3093415a535f89da15420e4c39d072e161c0e4421f8806101c10f535d88020d9a9adc0ef02d54d662d085a30ca54d4e2eb863aa51f0ad436a928e8edb4d4c3b6535781de04ca9aad1f323ea196c8f8532d872a4cb440e5353904220ba953c19d254e15429a3c115268d4d462ff821e896f0fec25b534f884e15a4222534d906e1e2e1ca87990f154d2e1ac934990621dfe40b877ea68f15c493b534586ca1b420d9c19b03651c0e38183fb0ca54d0e2c3859aa68307c412b8024a67f0fec20e533d802e16ea99dc5ed08931084224533985821c0c329480f9002203a99bc30307693e9e0f785fb0b751eee3d187ba9e233e9c18e8f10a66b138c999c8230f87205c3e152858da64a12998c04108854cbe2dd86dd0d021542996c82d0f054cae1f38416a6530efc37253278ab21b8a21bc41f086d1e8e40c87a295df2d4c57781d314511b9636986e4a17f05fc0bc8185217d1b8e36986e2a64b1b4c1e286e48cfb1b7433e5323883e170c2338436a643195412a83b48cfb19f42a8531f81de04ba3f3c4030fcd4c761e4862b0dd1071e0ce81c6896f095417882d4896312c429284b6a63715542ca53198db215bc34c86f0826f158c3119284826304c400681368e47012c21f4721800e1c8c39053178c32125a22bc06d08ad4c5693e87d88a2b0bc495a4457885214542fe8456a627102438253118ba210f2987c5d30c194c360f7821aa61707bc300821a89df13ac2778550a61307bc2fa821aa60f0c2c1da53058d421b42981c42908ea17cc22a530186060da2382c6db0e091e064008780842f07bc10b52ff884e07b402680249023175c222474b90361d2a394c72910213bf677f8efd0aa14bf62ef804d08814bee3eb87a0a5f311d497bc5f325e51d3607883b48e571cac3a640978342025a97ac2bb05720ed2228c42908a14bce2148452a5e3180416852e388524b8a977c39b05a94bb600d8172a5d7176431b52e9803605a2973c6130ca14b9636d821f0bf617fc38252e38c02114a970c5ff04394b7e0778168a5bb0f6c0d852db824e045401252d98222048401241b18ae206c296bc42908ad4b56214860108ad4b4e0f78601043d4b463cf873f902a1cfa963c19b258d1fee40a87fa8f3b206c3ce52cf8c0208723e2c82d0f894b363a887daa59720843b652c9a5021f6a3e5c7c5105a20723e4c7e30f951cbe39787c8a587066c96152c787a206ca962c7a10fae1d8a961c57307be06ca960c1f722994afe3098634a57b202433952bb8ef6205c41152b984aa0b42415c5ad0b66194240fc5a10b461942396c81f0c4a1cb44038676901320ac41688048e671ccc40452a1878e4a8295bd27d10394ad61e7841ca5670dc4958c3a905b14abe0f881f307694ab612a8298a5271b4c949475190421d42955d299082d4aa61df83bb190d4a9e07b81c68ef320843bc52a5899a1422941d2830ced4a8e3128274a543159c31286e8a53f0c0c94d529d877e0ef45b6529b84aa0f541da5299a5021e4294bc3d7023649da94ac1b3035e0f5c09952938ace1b9a948c12303211f9e0ce8151038d19662ed84428caf195c2d586588f2f20dc20b87378e6e1e5a38fc71f0fce167a947c6fb251b20cc3bbc80b0eed1dd64168774a51703bc0125289833a0722943c4cf09f14a1633986e92507201c940c821103d1d664168758a4ff20d43aec7e30eb949f6416882aa4f70f3420e5279905620b43c747358e6a1d520d8c19b023a06c293bc19b036149d630e83af0aa1) (ReplayFast.packedGroup 6 0x455a10fc59d043e20548b190648b3b1d140308815043e458c0418041007600f43f6916f20d6167284ac03327e11d168b18745102a087c832d06b21291d1610f9163102a1d1483590f28b93172421c4745902a087c8b1874520d643c23a2d163043e20543a293ff22ca01648b780db262e1e943d3879d26f24194835caab1c1e050409e8d89281a3002832d065010e02fc15690ff0fa216f42e890f700664f823a2c74521324284118909c8e8b458c40a94010e8a43f49fb81b9227e015498b87a726f20304151914a8e8b036ca00881522c643e402a9165263a45049fa906b0bca021c3a2531d843e2054a0090f901b645945558055262e1e9c9bc931d017a021c838531d902a04f470750f981b6500440a916321f243c48328059262e021c3d39379017a4fe49f1823127e920568b793fb102943d61908d4a90430f4493b45c187fa070a10fd09f277e20848b185c1043e4fac87d45c18b82036c98e9156a1e743d4878822921e54efe2e080db277d43f687890fd045a43caa06c4030385502e18280f8904345bc4108814a2b3342c0a28cd09043170401d8820843f01842fa821ea17b12ec606481b861203e23a3c81b22b244ec11691468e8b1d1c224459da0ca43e487b90bd010e00cc253805901461cec39f87a30f3e16722e0d09f0e8a4ffc8b785c1102a458c8b290fb1c1e140ca04c6cd22f1501e2a0859aa80b018440c4745a2de17048b190fb00aa1d12793c7bd0f3d1d168b0917120e23c9c019874527e1205640a80630fd6458423391708b83427c2e094038ba2010422053eb8372300285ed0bd20c94efe9f59156a2d7073c6e451018b0e071285ec1a521793c9e83893bf21f517068b7940127f601048b1818d0cb2202c03080e710323c9c60093f922d601642f281b90892440487f87a30b8219843f886069017202c8ab465989e61962a00c06308a14ffe03187eaa7fb16340e553fb808220869d6916f27f6018c41053fba2de11444104f2783860aec20182169e4b3c947938550a567100495953f9837243f29fac1b921e14f8e0dc90f4a2070d2c1a69102a7c3129c21b459d886e16742245163a7ea017c9f0800d02de05ac2019163007a00ec944858727c5458e02f91630fd64f84020881522dd458e9fa805f27c200340b7816b080645bc020803b22c600f455592890a6a161c0d78e1103b62d9a9fbd167227a08b48a453f580f64f828b1c05f08a2458c8b3846722bd4f869f09156a2fb19b4332917ca7e3129c991516388c2116c8b153ef8bae11029f3c40106d14f8602f845101064f849f393eb27de1c649f853f38bde1834386881ea7e3372420a914aa7df38448a584150452372489f85f5261a08741fd8151083a30041e881d116cd4fb61219170a7d745c49f4c24322954f9e02f84510106061c9f080db27c620b45b390c3034a41c28b5d16722d6198470953e3a18641c40d293e316cd4f9638c8dc8a7c706bc0d68535072e0f449448e111b92075c60053e1a2de208440a93ad8ba2110298ed14b045244fa972c0a700494a8e5558dc903be3842950c82f25021e623b0c4030e83161c94441e3810e069401780a303c61d843a05295955637240ec81df07022d9c7088d4b24eb15b41eb81b2905b15b40d74821a2ca11848b8481b903645341149140903708c4121913890330afc40bc5fb261920568b2845b22c1202e89f823122e120061a2816c8fef2a9452481cf14611fbe51981dd154d1fb630084548fd717cc22a47e380ba4bca09bc6d3026d1f860cd9294843f067410f47d783de4b923eac6df24e91f4e1e492a28fa317bc30647cf8cbe4eb23e6c6d326391bae36986ea83fb07940fe41a78326069a0dec195037908460f382108def1b5437b46fd8daa1bf237cc6d50df11bd636a86f48f331b4c95046e78da61b9a374c6d30dd11bee36a86fa8eaf1e643ab47698fc61da23dcc7e30fc11e363f187b88e731e3439c47318fae1cc2393c7d70e4d1eae3eb87aa8e871f5c3a14039901600e23dbc80b0f6d1d9e40587668ef7205c3bd474990421d22392c8210e4903b641080ec8f6b20843da4611905a18423c2c82d0f091df6416877c8ec320043b04493902a124a129c81504a51ef640a87bc8e7b206c39e471d90321c72308c7f70c21167e3f7859e8f631fb42cf47af8fd6167a299c7d10a651e1e3e985328f0b1f3429947698faa14ca3a4c7cf0a65124e3d784928e631ec424943958f0e0e52392c7850729094e3b4825281db1d2407640398e6200e2003c725000d1c7638e80068e4f1c9c00353df8b6618d29cec19b27394f762fc844ea71b01649c6533b8ada4d0a1a1c42906854c5e02d933a885710ac98b4723884e1c8a28ac3fb0a2920462138810a623109c98853db8bea4c3a07cc19f01f11a1636e868484c307c4130421983de086224bc42b092d06b60cd81ac835f066c0d741b5833606d2105c1ed041508260f68208840b07b4102420783da081a21fc427087d111621384448c3b1b7c30e445588521152187c1f3061d136e21684da840707b410141c5833a07120e5c19d0395070e0ce81c28de31b64378529387964a4a220c427088110f6213843ca5c301ac970539180ce4e42969c06f25a54bf621392fca7b3016402d9098a7af0ea41d18368843700942d7821aa7ab133c28b53d3829200923a2c7450f35)) (q (ReplayFast.packedGroup 6 0xf6c5a94dcb8b0a166a67cc4d301f133ce112918a99df095420082930152009465fc21301920b3a5a9c56d282d269ea288b5303ae2da24bdc97b03ae269a195c3cf05ee0cac1ff841c8e2f02c40d6946f05310cae65f8dcb06561c64712432b8e2e38ac17b83cf03a215645b781b1016238740d680fb023635441e2868d0dce208c3bd841d07460fe41498d9503ea0bf41954ccda8da0a4a38bc7171c4a0744a318b6e8dc74a0c3714cbf9b961c64a3282f70a2a0f3c20e871507460fe47038ccd19ea33e40e88559163a06c40588cf319de06b4149862301f6046c0fa8cbf05fa0f1434694610dd1381e38a858107ee191437d882f2502381c0e8946b28be187c05884dea8bf0f3c38a8e07083a0e8ca39945f28e151ce1e7841d07460e84993868728d251c605881ad09be51be149811928db1764104546b8c8a2db45b284bf0c460b945f74e07879e10741d08e231c0e158c31186e90dc60f2c1e2868716d23534a34c11b0679519e2678518a8cb372c38c83cf28ca389c71082f703a210745b583a307f206c405882990526364470d81ad0c3e07d407d811b1a9e0bf41e2868d28c24c92a32ce2103a22daca31c0b125855186411877b0655517e71181d116da046ca2ec0b10359516e0588b68a8b303ec19f545782460cf2a2ac067004950463228beea57b1694a084dcb94822aaa54dc8270f721652520c17503a6075452087191c2129065208a9b0ada372a5f7d2bd0df52bbe1fc841c95372a6ca0b8a4095370f3c1ed8a4195de2a6c0ec81cf14812a6e54d81cd17dd514e2c387e6a8a307440e78dcaa89f4d94138439585fa083c1ca8777056150ee36a86b105fa50eaa15c407285551362fe844ea8974aec194544987520a52a23c3a30529511604c81a6a5274adc9495443825249daa20c62b173d50fe3158c9ca87b1f0c271543ba69a1bf2a1cc3fb05a950de2b68820a86b1ac437c54338a7e13d2a18c2fd0f0550be1e0855d013e50b608281a6a857032c3a05429a56e1be2a13c0cb05a9509640f87d0a84717d410c5421807e020a3e4c7c91069507e2fe8452a83b1e34413541ba17206e48985419892e1542a0bc0b103655056149941384b218ca86ec1a521b950462d98632a81f0124101540d8ba60812a04c56d258d4ffe10282030b42002498653fb8ada06ca9fcc06d08a14fde0c3935aa7eb174c9f8c03f040d4fae23c93fe8357010c09a819b03561542945c06525154fa60798024a7c703c418753ab80ca4eac0b953e180d24f122e4c4e10b9102fe03380bea647010c9918135255e4b929e8c7830ed609d29d4c5ad27514efe0228206a74f177410244438bbe110a9c0c58b25114de600482088cff19fc187532380864e0298ec0490bba0cdc10452d58f8e1412968c047087d144e28992d6a2c7177c0268444a2830fe493d461b812210aa130c61b04c1110e0268442a1ff174423d93928cb3012c32c478789661edc3c350fd80da4bda87cc5cb086d11d62f98474a1ef0c0c1b5447588ea0d0a84ec73b0149426e3e18532a13317741044f2d860610041b54f298a6a146a40bc5a125e51ea61ea92ac8f03053407c459d807e01842ce474b8ba6081a39ec53f0b351bbe35084fa8b3b17d42e98593843a4c34104929f040d16462ef820889bf0f3c20e838787460a6218ad34d0ded0a0e2ef8206843f0a1c10341bb807e080a084c063274d030607793d126b502fe16588168003000484f408f8506185c04740a38cda19848a8408986060ce202bc5ff2619015612e85ba800706e42818c148003028c8b7805700c2087c22c859d0bea455c986821d08020004001914b082a426c2fa930d058a0874200829f1e5e3cac02c86cd22f217ac22487a726f21ef402a84c721f619ac1ae9173076a173430986ef0c65000e22c873c8003015c030859d0bea08741a2930d08020a7c10f847f22c2455c7978f2d1e563ca4051805922de11642c885930e7a452c20a808121360b1484c87a50f4e1ea43a593790f02015406080bf21f606dc0ea81bb03a20004001808b01120d749ad8387076a430c1db8109062a137c3c4509ba29645bc8ba82d50cca0e6c20e8de2a133016422485eb28111cf603085f5261a0a7c02c82db0e7a4e343d39379017e021c06d90708b3b45c405180570b3a087a39ed14b103245d22cec05908b2179422487a726f201842ce85ff25c24c3487d829f00a916768b784590bca11243d187f12142111c0309157090645cc02085d727d220648ba866101021b44562859d09e713cc22244c38b5618ca047c08f04c1015602a84c28147087c051916508f245c2051c603043e028c217873d0905425624c87848e7b015c03092d480af1cf484c8057213608a484e506b8d4213d239ed13f00ae43dc835821f08b2452c02c85ed262e1e9c9bc87ad0eca0a8c39e822927c60302793c5ef27091cf639e80c090173c9c84a48018b8e021c019826b014a4b4421b473d836e200410844c38372030205ec4a52645028e8b2847322c1015e84f913f101643dc10f845922de4c5c3d387bd26f21e9439e805721f2036c83880870066129c05180bd03a2130a87cc47f22c143de10f880b08f24592879c405076943c61cd81b2a14316fc3338606a0d7020410f50658bf24b5a40ac56909ed1e6e3cd87a3262d1fb620587458b1a4a222ced0c30302) (q (ReplayFast.packedGroup 6 0xa64a78c19f034253d2a71d4e3073a0ebc14c819f034253c4134826b1d7653d610381ed0b4e0092a78c39d075e0a64a7854f3833e0684482890900493ebe7d784a9094a3b1a7d7cecf09563ebaa78c19f0342242ca77c90f004953aea73847f29d353a411082371d2953a678d822b1d25539ea738239045a3c6aa73cf3104423d5aa71c39d075e0a640cf81a11db2538c01281ed1e6a099c48554e3873a0ebc14c94e71eb6538c1108f34a9cf067c0d081ef004a169ca738ed929d2081c79a54e9884e3ef42d385fb04ce24242538fdd04723fcc11b860d09023acaa73d4e704d22424a7594e929db08e476b54e98a7a09a4484839d29d153ae1348427073a14f425582391f7253a648e862312421b3c37854e78b4e109ca73826b121212ac1038f22a9cf081c75d48f1833e068447888ed004953961348ebaa9c7169c10354e18bae175427a46ef8ae202540468551073e06ca095c12b0ddd537e9618043145153760ae81630049536e2bc86d50326156c3a44b07866e2c1a351c25b05a91a5634a86a30b755366201858b02ca071aa6bc5770af237e2a6ac48d090a17cc96b54d3880605440e154d18b16054c0e254cf8b16054c0e3524d880605840e142798a8e150428d427384f20e2c1395053a482414c22f924c90d321a4a66c1d71085532e41f81d710cd0d2604c80b701cd0cae600834903a60cac55554bb8da652eaa64c55f0d1a1bac99994c4a98f185424b54c5899a139aa5ec2e10c8a48121a4c3491b910cae1a48c01065652f2514c573145152f66e481d71c214aee1dd82df29790cb695d832ca98716cc3544b078bba082a297c573160d1266297849909c9530634384e685af132c07442d385ae0e8c16954b5823a4e728b5c3d729691f362ab8a9b0f990cae1a48c0122d60caaa5fc2dd297b093413a432b869237241958b66a97729043744e0b8d8e382aa5cc11d09ed0cae1958c0107d2386c38992a91a9632047028e131c2a0bb43138563296f1ba441494998e6e51a61bf8416a7a32904a3b4e2182ae063a70dc56d252d353e41886f8960f046c514c3df24ed0d261958c0114522c1c38c8348990b0fec1684349a96e0f440ca81b11a9e1074577870f0e2a0f8c1fd8d91190a388470d8e271c52526467b857b0aaa0f2412682dd1c1218e43e6862b103a475493e878306921be26a7cc8505b606c49e88099258606b408d94bb1a9e09341e081f71c36389c704862b0d1a09c49b29484a7a352e493b8573032a52ec1f993d10792389a9e8d4bb049a49dc2b981ad05b652f46a78e271c1202b4369862b27a20beca3483390d3e081aa5ed4bb049a0b6c0d881f704de1dc44128e1b1c4e38243469484a973046c7108d4f29760f0412694b8a9770bd467b54b985b606c40fb826f0ee2209470d85550e2a51dc71354b79c4207445b554b18bfe0862a57c10d09ae03e2557c58107ee1ac455754a980ce085aa47c2e1049a189c04f8274a8fb093410782b0a58351f44114e198c8a3542705c15906d535461fb85810df5320e17592c0960f28a4600832b0e322c1c6418b6703a23842641c3d1294233c2583c70f0e2a2c1c1e881b119060b841268e0b1c4a38aca478e0d0ab20f243e688250ee209d4138809903ee06b408d8d509c170b841f985812952382c2ac855f1c31320e6418c89190e156417294a8960f1c3c38a94b1160e0b84a5783c9078e2db2a5ac11b035952a61f985810c8a52a46418c8718fe188ca55c4bf17dd52a63228e0b0c4a0f24a554e0b9c46382c31394a8a967176410354af8c8a0fcca578b691c4652b62b394aca95f19141f994ae960f320c0e88b06a9632dbc0e88e24a95f07445b68559295b1894a55d4910dd152a625f927ea9130feca444757878e50bc346875710525212a53c5630dd1529612693d0a91f32243138e0ca4ff0b84a084aaf828a1bf493f81bc945330041958a290e2a1c64387948f1c420754557548f955607546418e231c4a0bac1e4862507ee1604a518cf5049a191437d882f10664b2c3bb948ea9470f44a50c3fb05ea1072a4fc7830ed609c2a4ec69b0675526e03582168edf0f0417e837503ee0c943b782789453300438c8a28955b17641024a29a93628a40e88aaca93707340ea8b68a9331b543698e2aa92f083c15743198632069aa4ac4b30a561652a49c0fb03595246126881d104a1dd43b8948f8e660ac413882270ce152362ee85d90de1522e25f8594a9130bd493d5487849a0b8413a54858c56158c37554838ac61f32a40c3df03611dbe3bd876ea8ff03ec272547d8f86139aa3dc21326b951e61f586f8a8ef0f1434686e686570cac60054758f9214224bdc645026d0cae195897b1b9151ce1ed80b1035a043408c94170a7201dc01293410e2e035404b4d4d815e3532a32c37f28b70bbc20b4d8f8c8a1bea6a6c0a9004933be181833c934f1264271497b839e25ec1959465134d29063b4882692f70cac5208b5312f5269695586e692f70f6c0eb83e9039e25eca2d8aad03664b0c0d692dd0aa6388c07d811b0232043470c8d4d0d1a0dfc1df86e710521cdc411877b134a512c196841705fa07d416d8d8f19de0b8c67a547185fa51be346944aa8d7105c94c86e8a8cb2d4c5b35461a83a12b2a2fc35926934d2437c5451824613e2a25c3c528961b9a70ec5db0881381e2b6927696a7) (ReplayFast.packedGroup 6 0x226c17282ef10f6221416791410439202e2a78b071eea009c1d7839d0b9a120430685ab0bde17d40f2803f01ae0a4c7728635075e0e941688c4305d60ba438a8cea8a9f153c40580bf01cd202e497880b1fb23dd41218f9090172c1c2a781ef004e067c0d0880b0bb200fc10481e5004a08748a089358336067444688c7039e261a405cf75160e153c497880b03de3af41d7839d0526322c49a84a71d4124d67dc82391e45202e1318ec5133e07bc75e89351016119c76b82671e61202e0f78ebd126a202c750d4ed1d75202e13384a71e623ce44058eb8933f3b3c133916e926b3b2c763492f8a9e2c1c0f7819f034224bc03e8081004a24d4498898703b21cea49ac39d074a1072498c19b111924be2a785f501fa009a42cc103299117b636185168a9f267c1d788591eea009c1d282cf0a9e3b9479394e68a9f24bc1d283af059e0e7442c82930336153c4768879013e24c22a7cf750bda21645838ebd1d421164a73854f0a8a14f42a592f712693af60cf81a1084e01040124ea19eea24bc1d785ed073a21641498b070a9e151429e854b29ce3a8423c8935926a3d2a750d4e70a9e151429e854b25ee3a8449ac2211e4924be42c8ebd1ee917b642c8f751d7a0e941d7899f059e24d41ce885905263b645838f751dba24bc76984a71dc217b4133807d18fd17b678d93d91dc617b404382a3273d3b860cf81a113560092497c3a5075e0b3c76e819f034201040f280250b6e24bc32a8ee4925f53ac4974edd833e068422d8ed30082079401285b70caa3b944994ed39e463bb47a382670546310a75ecebd04423aea49ac935133f0e741d788590526009c7ba83a51efe267c1684ecb84ce3c8a49ac39d075e216414980271eea0e9416789351dca267e9c494e690b33b640d0819f25fe07b4583803f004a3b2c7ba8ed30342067c0f6803f004a4bfc42c8f4704523e2242cc19b033a129c22d88871182267c04081cd10b13b2e214839d03360e940ce8ecb1f52129c44388c1039e10744c04ed99e9e3dd41148f909d8b00fca784eb98cca1312759c2411f453a867a78f471e36129c1338c7e960f3aac5838f749d1b09047c64b0784823e5a481cc77160a07445d448f1846e090478f4843873a0eaca0694f10d36012419e483d80922c1a400c2411f351ff62f786508ff308a474e47e3875e0e940d0819d019a4bc41a147d580b24e7a3b1c2391d251d0e3098fa68e77066c0ce883d1086073c429471d884e10a424444fd9e3a089c79e44e183fe0a4a237c8d1039e26320f2c19f03424e3a07ec5cd0c19028622d832a804f3dd4478839d075e0a642378ed909c23ef427e8eb3007e3d7c3ea807d1fa2009c77d80d71fba129c22d8c7e804f3f4401f8f350b96079401e8f0f083e009c0cd808700b20694050807b0e761d0c50f871d0ec603f40fe47d588de23c427e8eb30faa01f49e247d588de23c427e8eb3007e3cd41d783a5044208e47ad8ff30bea4c3423c87e305a913f623782411f3d1386026804129c63cd2237c8f1073a0ebc14c846f0faa00f4270826b0ff212ac27e8f088ff30104a7282351f111f562378eaa8f9f021c05244fd83363f02270ce8d008200fc01e8f5f1d7608e476b86cf1d723aec763839d0a7a0eac2a58ee1068213f4270446f88de19e61208ec488df19e4478839d075e0a643ea87f908de1f3c1228ef71efe0b2c1158f568f9f09143e78fb9009a08dc79847cf88be1f3a237c46f048a3f32237c26b033606742fc92f308de132476e84ab16122eac0e88c8e8ff301c407547d5846e1f54120822b1e851f561208679033e068405f8f1f25fe4f6c22c8eeb1f121f3e25588008cf33a841208ec51f4614f42a788f10a8a152c3ea83af074a3da41688ea1046e091412094ef05aa009c0078011073a0a6413586790f9e1fe42558faf08ea3ea23fcc26b19151f3e0cd8f311f7201242558fc11e1919e633c8fb90b8e1f3c255845f0ffa4bec21b46798bd21084135860f0bea3c7c7c485d30b8e1f3c25585bb0ff2240c33c871ea9df013478f4ea191e253bc750842f29ca3dc611a8e9c9d4353bc746826b073a0ebc14c8f711d4153be1ce83af053223c41d28f6905aa010401f8f5f01ae3ebc64544e189c20c8c62954e5a9ca01340208e92a9cb3a8401f8f229ed33da4a7294ef1d2653a4122930d0bea3cc2a77d4e51ed253a411b8239261a17d475754e59ed2539475d823904423b5c9848ebca9cb23c41ce83af05323da47af804129ca3dc479154e5808208e41108c8b09563ee49848f469f8306945844f698342067c97f88f1007e0e741d782991ed23a341158ebd261a17d41228ed69ed309ac7b48f718956322a7b4cea104563d1c98685f51dbb09147dc48f1873a0ebc14c94f11ee20e741d78299033e0e940d08f691ebe53cc47882d505a207bc01294e51f823b7432f891c9f8312ac7e054e5884e3b6479a8fbd094e3f7406b94e3846e3aca478cf5f11e206840ce80cd033e068477281ef29dd3f06213891d0cbe3f027afcf5f29ca3b627afc26704d63cd2772cee5054e0a8c7af4ee58a9e151429e854b1dca0a9477e4f7f834206740664f69873a0ebc14c8f7f1ed23b027b8c39d075e0a64a718f7f1d8253d47b4cf1d04da067c0d094f3095212ac7b88f69084e00940f785a91e7a110423e94f7844a3a62a7ac39d075e)))) (q (q (ReplayFast.packedGroup 6 0xce28acc58d0fcd43e6089812500493fce14184fa9fc70f9c1f48bc49fbb53740e34fd987aa0ea419782928faf05bc0e347458fae019c3a24fd18b424e6a7e6c5fb1f8301ac9864fbd86f2369a7dcc20f06f2460202ac3a907360ebc02a4fb587520e6c19d4faf8b52169c1d4839b04b60cf419d80491f53043c0124fa7838e4a9c0b74db7952636dc09e8be69f470c1c34247298e5217227cfc33b067a280e02482069403280450185ba9f3718946474f978ac6159c5bb4f918d764ef27c6c30500493e261ea929b255e0c1c2dd4f8584b60b6202ad2af00aa0ed27bfc3e907ca2f9a7bcc0450e953dc61f38f709eeb019c10e4f7187ca335a7b6c30707693da679183409ebf1fc43d1938c9eb7011c2224f57803605ba7a9c061042d3d3e0ff8296901f163420587048f631a3c40787b09e8f193c2dd4eab8ae23aaa79ec40307693ce63b892ba9e6b101c16c421f808a087a770c3d71dc13cc631194a69e57048c27d4f258b761ae410a83689e470ea414d4f1d865e0a6a360c6890f411ae635c86c10b753c6e3c687729e270f5c93b4e0b87ea49fa3f1ce9528e51bbe06c87e28a4b066c37744998a4a12626c7c3f51b1d20062bb92a48bc7178c4004859880a382a36bc3c510b1184626794b8832f1b5c30840ed832e03b2129c1e904a5124e21184928e63108c3984e9d8b023a7274cc3f11d313c3e01b90f89e13157ca3b45c9806a1722289c5f90a253bee02f93f69def0f24a424ee387b6505a770c57128853b161fe87409d834aac992464b8cbe17a4153860f0c950cc61e881b081e30cc407844f38bb613ca141c04d05053af623f94029d670ff4a674eafa5fa4f041494eaba4ee06cc04692da9d3b0fdc37c4e998afa50d274ac0b122d514b635e836a86a749f437d86f70a5a0d4c3c14e9387d619141738bee9d1b14d429f8a278d4251424c8c15108060d9a497d289065523c616882d5011a515246ac3d528920cea33fc40b27f903c6078867e89e7012c27948018b7e4f2221cc0370b9610e23fcc05f01de061c0b74075833e068403a476380124bca39dc58f0e351ce603280cc8d6b073c6ea467980324cf227ec1dd03ae28721d5c1d1144d01d60f68045004901467f484fd0052014401481e50e763a6475788d50ec501460288247048a3d92028c8011ef100a62e688f103da23540138019075617c435a88f111aa079439d80291d663e12014c1e511e2235439d80270ff201bc03a8051005101d67468f6c80a311649ed40298bd2079447888d50e7619e4014802700a211243d68739125e01d233cc6791d8124be47888d503ca1cec4978f97048205f478943ab875624be0f288f111aa009c03280e287570eac47888d503ca1cec2fa87f88757173447888d5004e0024104801903ca1cec0f683af074a0eac2a5836b0ff2019c10c82d50c2616ec34986848ff324bc3fc8f3c925f08ac1178f6491ab011446a48f183ca23c474c8e9303ca3dc2478c92f11e23c72497c23b046e3d92421d4e91e7a53dc78e44fd9fd213f44978ee30012210a497cf2b125e08ec7cb492f83ca3aaa44ac04d1dc513f67f481e51322225427e892e912b3a7444a8eae9323176477182890092081431c839d07561a6c19e48438512210c31c493192623a4c74a82231d391ca639493ae926b07540e68b80926324c411d822f1e3524c67a182251e3d24be7cd823f1e3d13f612384fc912b08f41238e9289fb3abc11d8f3083cb06740f2832b09fa21a40f780611d7a4b8c4cf48698bea03f227ecf5309fa3e5c16d82231e1107967cb84fd1dda151429e81e51dee3bec240859b010201e443441e589fa018422c81e50a8a14f4070889483cb01841ce94a100fa079498644fd89fa01dc1d2839d083a3b8246ac5d90522081a27ec3a5073a10742a2853d004e00ec27e808308b2037444ac59b033624c444288d489fb009c01d892f03ca3b140cf81a1112a00940f78f0d09f922561d2839d083a24d2442c885039e075c44a4885910a07444c84f0d8102183246ac19b033a22f443a81dd11a93c267ba8eed1e553bee79882231ead3bde77b823d04623c6a77bcf1f044e3d0a772c2ad22b22efa762c2911d8921a622c807d1dca24bc31b82f710d224c2776c03f1dc53bae2e68636925f067c0d0892e9dcb067c0d085b50b6e009227ed4e709fa3de2771c28929653b860cd819d1dbb3b645ab8af303a628b276cced917e6073454f4ed983b2073c5224ed780120332769c1d117e13b3e5b881cf18093b2e03380cc9d8f159c1e586e89d77230c4c181d713ad24c60cf81a1033a0cac03e80811262009275cc0870bd201649d04931833606744448931109e073445c493183b2532a434c19d1262261c0ec88689d4301bc9854e918ee21e4a3fcc2411e851cee013873b1d22019c74a87f91d312c1e2e687d08e7702dc071454f8d76145a013c027160e153c405873a90f721ec0e888ac933f3ed47f1845d1f9124be2d385a90049202e2eb804108fa110239dc80b1eea3a84583873b007e267c7ba82391e551cee4cf8f750342067c01284290a9e2c1c01383af073a0e940ce80d71d763ae42648081052624bc20e873b039a07640ed8bf69d77090c0ce832b1f1a11747c44eb98b6a169c31b4ea183da07bca73499f90163f8a497c3af033e066c1d281a10bb200fc10481e5004a) (ReplayFast.packedGroup 6 0x404c119913ea06745c482a822523753da61ea804700963da280cd0332302462c1239018a06757cc8198231205157ce119822f23a557c60a98518abdf0194033950aabdb12ec3e655eb8ab2155c6ec55e987ae066c7c6d2af1f1a0ed2af3c06301d1579615382a3237d578e15691faabc3075442755df9776577616e8ba8abb741ec136914aabb315642ab85551c7d575e17195d585d22e920c1d1d12062060c86755d38aee14127abc0131ead57462b88ee2ab9f00540048134aaaf15fc0a281bc8d231a44aab55cda90e1db46c755cb87ce160436a82ed077209346c7882f106e4b2caca87372aa20c4c20b476f8c4e1dbaae4c2dd2b9154d6a9a8832872b0fc417583c10daa0e52a36c299009251b2a3ec2eb0c8a51f2ae4c24d0561571e312949eab8b06e41ab54ad8c8a0f1ca5655c3a5b20642ae0c38315b156fe5d881cd14bd56f6313809f04e556ee6c795b9a56e3cc2adbd2b70dd1530e2ea94c30c6556d617e9594ab6707dc6a1553b82aa084c1b652f5a6d6503c0d6435f86be4bd26dbd53b1b6d4afe2e692be8c2315c430855b18ae206caa16c57109ed1a0e059811903590d861b080f50d060c3a2b0c3c30ac250b2ad7c2171ea601ac0c455ad8326065457c55ab86f22d323cbc7971d3156a61df83731e12569e94c932aab4b4a3415955a38d42515aad0d5050f31567e0a2878aab3b20743cc4fdd8b163f72abfc0ff2afd32ce2c5937a8dcb07dc65942658782099418f83130dc9566e361816a872b1914126839486530ee4194559980920a4aacbc3bf0dd14cbe2fe932eab2b09341e087248dd70f1437555939452537c0995541a5961c9418d82709f37207c9e14e4b9f36392c65a86271d093e6eaa086231f355506aa08cb2aa7754ec561559187ba0ed2ac7c6132b1b1764319558b8d7a1c12a18c3ed286156261b98da6a6970bf419344d989b21a1237ec3f10dfa1ac40a0934aab0f13dc27c869d0881561620385b10b6e1944a9b55838b6216dc32855818d1a157c081944a8dfb15f437e557f82062e22abec3c51e6155ee1fe841caaf3399c68686451cc555de0a0878aaaeb0c241b5557387ca0fac6e055718afe39faa53c405294d55be2f985ba89a3083405b82ce858f134c268830e84c30b1c130543b87da19142be943a8f170fc4358934b1d311b963c588290dc94e86a69815127422642ab6c5d9056d55ae10982ceaad30c241da556784aa4ab414a80452acb174c104556385724f5a15bc03f04110ace15b838f056555863618159274a3a8428e555f8ba60a5aaaec5f51ee951be2b3810528dd556e267936e8b2301342c85559aab234dc1bf8d80aab30dd41bc8d42aaaf1a742dd5555885a109c27a5553808a010c19c5551877609c27a3c64d1e8d553e0b0867eaa9b17ec328554b877609d2aa4c009025d54661ec95190de1551e19e8049067555161eb93beaa87548401f83389e1f116478753bf82364efc8b5541d89625074a4154c9a99236041be8aa48bef16bc2fb8f85004955063158e48a8b31a1ca2c553f8b9a54b407e553d8ba6173c19f553b828204ec614553980d60b4aa9bc1f103de0b42a9ac7330ce154ce9b286e4aa6316243825075a3aa451c1369074aa430ce4a908206aa5f4d9413b4f258bb218d237ec6b10df91a4e181869f0d263c929c1c6df270554b62d58634aa5705840ad8024aa53549c03582ce9edb1b747b6552785aa0b3ca92c5fb043909860498260aa47135c2a853bfaa424efc19c55218672177419e551f88060da2a8ec57d1cb5546e9b286ea9e7b0c0c79e424b86760ed40fa824b04e1546619d85d91f3d545e01e812e89671e342595513aa261ba21a9c3f50eea0d4a137c24d04dd0ad61fa8645056954561fe9288aa27148c37d551187fa49eaa87c23d23154e869d0836aa9f70fcc1fa8c34a273542c02b836aa01b17bca7d4cf3a01a45346799032a01b4034119823f227154362b992c3051a1bc2a3dc05d00c20b3a8cec15528f540368068227203140762fd86529f470904122822b23391ade114901c89ab135435b86931f45412e22e904aaa170c0c1b35509838e0194944550787aa049405981acaa0b2074a81d27d1d3154067b38e9f04863ac27b3ce9b1ece091c7bd54ff80be05a2a7ecf671e8208bc74d54fb8be21c1218ac347062953e6107837d230153de1d48292a74317fc9d054f5905e3a6218ac3ed069a0aa418a54f386061af41b454f180be05baa77c06100ad53b616a82cf0bf653ae030821c8cb747ec8fb865b23f13e262048f88a9cf15f46c754e58ac612a437454e3a9624b4c10b806b0a3951de181939b253e1b74a3b54cb855e0e4c1ab54c9870a0de454953fda7fa36faa59c3bf0dcd529e3638704a90b0ef41dd8b0ea8ef0c0c94f84010dbe3c92a39c6a128ab048c19f54518bee1b22791c3d51e460ce2989c64f26253e26327864d1f11512630f8274a88717bc2dd54359a2e083c6d84745881616343a2541787460a6aa01c20d016e0aba9fec20f1a4d4fde02384f6a7b3055c225851ca7a710c425853c983e63e329dec37912dd4ebe255920ca743019c986539f8dbe09641da539b87aa080434f833a86a70d4c158538f829e4f4a99ec625049a09c2992c14919f14c2e267936ca5ff067c182929aa5f71a7c36852f183fe047c19f52e3a14e52a48c0527f83ea)) (q (ReplayFast.packedGroup 6 0x72c141880b0531072e7a4822d1ed5000e3b28cd500ba018402f95af01c2006478c8ef3074e150c0e586df0dba15240f683511eb23b9c2e985bb0be214840018f6286a33bcc1d383b1059e1b7c36e8543075a15240f683511df23ba42e985bb0be217bc1b885211e021fdc77f43518dbe1b740f681b906a20a8c1568f7b1f0e174ca214351874e0ec41678543039628e437e8f7b02f60d4237ec2291f3a0d4636d83a70a86072c5e586df0dba0eb42a481ed0ba616ec2f883710a422ee45e18ee506a21bf2779c3a707620b3c2a181cb1de63d3478b8f6f054606e451c817b1f1d56be03b8cd49f3b3d641148f9c99ab1d9422c8cd5084e169c2d796650c1a3f9266ac3b10a9a56bc66a80dd01ae025aad7c03f08b2020c1d883a7075a15240f680252cea335406e80d72d02577c07c814b2a4e56bc7bb8f9904523d5266ac459007e020c3b2853b0a9233542c88a27088559d63b2845901c23a7e97e8cd59f6e3f2c22d8fd68ecb11643b296751d3e59f4b3f80e125fa3352b3fc4592cea3a7c01f8063010610a41d8854d03da59fc06e80d7012e0094b40830528015a061d8839f040608242ec8298acff11643b2967d19aa11643b2967d03da177cb168816acfb55bc97e8fbaaceb59d4ab787651f7607b42ef967bac5a59e67ac822f1f3959d63b28459048e08ccb3a937d1e9159d60f685df2c5a3d1274fc1ed0eca3a8c2ef962d1d2e55bc75882311d3d1d96b2c846b0eca119cb3a8eacacef3a5c1168e9aaceb07b4b168fd701c2205e7bb822d1ea91d96b2c846b08b2205c0318eac84231d9410856599fca55be0f685d32add02f633d9658805b00b405e562d8dbe1b74214962cace71b7c36c86690c663ad2ab7c6df0dba10a4ab745bf8b8616fcb378fbeace312ac21b566f8dbe1b641448f24acdb3f942328eac8fef0d5428187f6acd73ab47e5845f1f6d33567db84671fad1fde1528cd487570eac3fb9669acd2074c0e68b5cacd32fdc0ec8af8accf1afc28b56659f9611747db566388ee0d0ab30c6df0dba07b421385df0b75597e02c93b4acbb09a4838442b88561542b2dc3d10359596619087289f131b6c7c456578b0e0ff40e3565587aa4a6c9cf865489ff017c01e84fea77b4ef44c65653850e0a0ab28c2871ef11c7e8b98223237907f62f4871e806f00dc0fe564f905e4a04763564d86064e6a372c6e51add420625284ab243a0374840564b87a256c2b24c5470a7213d2b23cca70c5638f2b22c58328cd5706ae08d6eac87590c80a904304464092b21d643047608bc8a15643a2b608948cf5641848208ec8a7563f80c24c32aa4c0152a913f761fe8fdc9d830ee417686251d8153862b492868a23538431986df0a2155de17e9576a8af0c0ca2b56278d36589ab1ec2ed082d58ee1b98416ac7307dc8b7534d8daa09349a68d8ea5833c2434692c0aaaf019c984555587ee06f29bcc219042e16849bc55378406081400485a1043954361ee950ca97315c4a5c46efa7c21bbaa8ec3ef2aad4c962bc951c9f2f044499244d98ab23e5a186c30d09b1144e0368512a9770ebc028861f073a0a62a48c2e5292123c6a9b88f0a7d30efca5d471787b61c5a060c065018141ae1f88cca82571a84aaa812b20d64fa427d55e5ac7202d208bc6a10876045c27c55e387d60f9c1f28cdc917b075445e50bba092119c82a50a5abc6429485d82a52155578eaf295e3231158e600d812eac6f077c41f55e183ae57829d1c15927453fce09186a11fe651ca442c58f110957f69a886d090e721ccafe404f83fe013a81dc013001202d210dc1ef04350c160878304910b221445e81dd10e91ade35b9195045640ea35bc2410d6d58d68159183045e472a617c5790af615dc61756338bb61112b18c06b26b558be20683b4ac5b18042dd562ba5c2145a12fc25f0c39485e81d845d20794846908845f242d3d7e7af85e2a6934d248fb9031048e47427b4cf69087d585eb0a90492c2e415222ac5a108a958a62a3853909f1589e1ec86f0ac4b0e841cb833aac47046c0c8562181e604bab0dc1ed2c3554062b986f09ecf54047b3533f879a4cfab0fc46b247d3cf60ce8f3caa03540412082451f39587687c9276a0333e8c80c5615ac2a491422f924eac3707c414a5619ac2a4124b0bc45d20995856232846b2475584e2ab85551ba1584630f8050860b135c182560fa9062ca2b06c26904ce423ab05d2fd087a1c8c2ed833ea6934d24120824320a94d2681f82452449173e2e785d30675408e811843e86b70fc49a4835aac13447491683552335581e2ad85570aaa2dca7b4c04d1ed126ce2ab855513651a561ec86950de158167da829aa0470f5c092804703593e8e7d19023045a090c80d50239f46408c1149040ac0704bca9047818bb24fc2182c3050f010cde97e8336ac0315642ad855716f50cde27b833709e9045e08b8024abff0f5419e55fd91720744440487383ae077443955fb8ab2156c2aa8b8ca75f4ebc9104fa980863ea2afcd24b24b2119482855f7880a1c12769d5f71da62d52afbc1d703ba2bc227ec2e319e50eae27e83ab09fa28fc0ed8aec89fb077c27e43ab83aa0eaaafac5d708793d6e2eb8f5aabbf00f47d48082abaf575caef550b8296542a027c11f009d57ce1de83bb077e2c4a879c6db060643ca819d0332be6089c11f9020abe7) (q (ReplayFast.packedGroup 6 0x4e2c98b421f806a00b4b3092fd2ca6087c23f85ef1d1e3adc25484c4843f00b425c91632ca64bf42c884270762153429d854903da087c24580d500f2025c08b429da60a164210fc02d22c616442ef84270dbe15341d985430a7607b49979304814b19ac32e8f7b0bde3e1a01ac02d09724bf401a96610bbe07b430480712cf6122a01ac03500a74bf401640358a8600b421381ed0bbe14ec36f854d076601c425c860309164cbc2c8930522c500b602984b9014a01c4016956f006a12349be41cb84563d6201ac02d2ade0294b3c80a50466091c7a2402d814a00d40e58fcf005a3f4cb3782bc805b00d47d681cb1f9e014c05280030dbe1b6c016879d048a08cc3f98f6f1e9a0afc2f18fd48397181c052c053006a072cab78fad043e17940528fd2843f00d40e5956f043e3dbc029866b086d087e0e580352ade3a949fa82631f5a174c02980030dbe1b6c0f6966f043e3f4c76685c7094a18fc3cf87fb0b86197414e45c38dbe1b743168fd50bde26f42dd41cb806a072c7e54521845a3a5a0e5cead1fca072c03181ed2c5a17749678601279a4b5a0e5cf5504623e62052c4a51c65014e01a80530396187c29085c30c963f3c0528eb08c9755bc37e8ea48b87148401a85c31f9e181e01a86070c1200d47c781ed0dba1b7c2e985bb00221d2c011801f0cf200d4120822f1ede3d34179821a8c0f4c3c7c785f5045e3d322e1c5212cb116fe0388f668a43014c2908ead048e3e62290c0351f9602960018543074e02920e5c035039610de2f28fd2857b09147b7429d8ffa3f520e5d56f1fca072cb3780e10d81072e0f681cb2c5a17649be84770539072e0018543074e072c7a08233014a10da0e5c0030a860e9c11682451d2e029623b8e9e80a700d40f68fc52ade3f6c0298fdf0bb259bcb1681ca80a7014c7d880351f8a55bc7ed85c300063e4c0528fe10bc61fcc3ce863f1da20a1c1218f72814b3e4c01a8fc52ade14847ed4053806a3f14ab78fdb0006029476882bd1fbe3ec42e180528a43090c12382311ee63a9ca028f50857b1b7c36c8f24814b00d47e2956f1fb63e4c12382431d4e036c7b940538dbe1b6c31f879d0fe63e4c11882431ea23dcc2f182bf1fc100d602980351fad014e36f86db014a1ff405280530b7e129425386db0bca3fd476d82bd103e087a15ec2bd0dbe0ec41d386db0ca2195c2fd82ce857b02fc15e85211e8209140678e968a4308cc11680cf1d350af6761822d1d7d029615e805300061b7c36e81ed0bca3fec25285211fee174c0528f870cd626f43fb8e08814b174c2f28ffb094a171c00186d9043e3b7c019863f0f3e1cfc3038eb7014a3bfc9c88f61045e3e92052c0871c6638d431280a48c0f174c10f8edf0a9a150c29d854927ea098c06a87cf1df9148602982bd0bca3fec25286671c650af601a8053088e0af400185210bca3fd433084831c25179636f86d92b1916fe01a84470006120c70242bd8dbe1b740f685d3057a16ec4d784a5094e1b7c36c863313c23b6c332821f1f050af62e980030dbe1b642fa86330a420af410f8edb094e182470242bd87620e9c16882bc8a431294262c65d1c650af67ae85211f05014e36f86d9057a3eec2e980530c663efa029c2bd1f7600d47d886df0db6014c32e85be80a7192c7e185e9006a13147d880031c66179425488031d921eac22480530c0d192e26282bd1f76174c01a8fb10dbe1b740f685ef0b76192c76484a91379192e15e8fbb0ba602fc7a4821f1ed608ac303c0cf1d45179615e8fbb0ba600d47d881ed1c6612a4764821f1ed617942f085ef0bea3f0c7a4860f270d179636f86dd13c216ea262c2bd1f76174c01a8fb100063bc430387a70f7a17942628f6b043e3b22303c0590dbe1b6c224938d0bc219447e145e58dbe1b6c3ff864b0b7f1ff47e142bd806a3ec400185e5057a3bc4b2f87ab0fea16fc7b5966f21423efa262c4a909890af615e8f6b0b7f090c7c542bd8bca180c01a844700061b6c06a8ea3090e014c11993b51e921eac05f82bd0fea3f0c6788e170c8a16fc303463f806659c214eceb5048a3e0a01ac003006a18fc7cc8ff1048e08c41218ead1eaa3ddc2ff966f280a0a747f58fed1ebe3bd2095c22f1eb100d601a812b1fca3fb436f86db1f3208c4aa68f54857f0afc80e44379d6a59bc74d40358c7e3e6401a966f04863dda01ac6ab02561b44001863f1fd6178c3f887a3271a3bd43f9879d1f6e170c98e8f0b006a10dc25580d31da91b067d082471d6918fe7f2812b8dbe1b7429d81ed0ba63354029892f0eca18242dd8679003e0044ab2812b0c7e1b3c7f7463f8db61b7c3288fed03da1b742dd89e10bd2108400186d9139218fc22489e9139e20e43d2868b0d81272636c86db1392286c3118fea925f174c3e88cd5125e036498785f51dca3ba67c3822b1ec13b9600186db1dca3b9e70b86451c253b9649780030656032c678492f8006150c1d3892e9d3f035c4974cd58ba61d9475686fda7ea0ec41cf86fc8fef18242dd47658dbe1b6431940038fee1d94b3085f500063ab47cc822f1ea91d9600187652cd51fde3fb80030eca59b47e747f78eca000c75684651f951bf606e80e10531000e3b2845900063a7a290c66506a30a9468741cb9ee608b47a8400399aa017402f80610eca0ec41cf95af01ba0384779800308ba) (ReplayFast.packedGroup 6 0x1b0417b871511c6237432283cf15de22dc05b88870f4e10a4216890f0d62233c1168517065614d404087f51dc6038c07d887501320f2c0d348ad879e0bdcabd487b8d820bdc1e7887b2af622b243dc6c10f46276c2da85a7036e21ec705c0b128c618cc7054e8f91d6363c4564e0b8d820bdc26f48878d821e8c4ed85530ab6155c771888699ab18cc14b4a1b87fa1b04509c2f7256927a61fc90f693c315e46c749bd8d82145401180190022007c10d494787f60bc495c490fa4120a8c8e4476581620a4a360c7650d821e8c4de89da8ecb1c543b248b39166453c8ad8241202922ce4599043046e4752459d641046a40d23b2c765116616d42d38635128e008c00c8011003e038417a82070436590a459c7a3128e132c1e88aef0eca251c2d785a7003200444598207043a1cfa459c5b50b4e18d42d78019002212043a5821d2c851d1e36784f48e7f1d1c39f88b30446543a38ec3f526991b0638a86c1010227843b2871d128e12e43d189db0c06243c509880725020a744f44a1385d619da4e1ca9b053926f642f81db1119268e2bc89f093370f4457749478b6a169c31b89470e2a1d9492d498b84da099c8f949818c4e382a460c8c1097e23724a3c7a30a42276a490c23d1f3124060018f2e91973d541118f988207157c2668103258122f689d91470456403a459d181044e474a429c229236d170e06585c28faf56dc6a847658eca284c490862713851eb61fd9396842308443d647a78b6a16bc3d386508f7b0f4420e47a78f46276c2a6c853081616343d38023003215343de880f0d7a1f5a442c0cb0fd91ef642985b50b5e1ef43f648538f4e1c3c44294cd10a522160ef88bc8f4f08b43d3832b084e10a40408485097215343878707110a26044cd89bd0322253cb1180fb1202233c46588b3099a4b023d3c22d0fda268c2da85af0852109c04087a69203155c2bd81d70b2a1f344c587db12024a0474a8f09128d26064c081d71181266e47181d71335226e46e81d11135273e23290469393077444648c78f6e1f7a029c1d7118d00d60298034937b15642ab89c2935f1aac4d2c40302a243da4cfc6a11e55253e08e894e8fef10a421687f68fff1ffc9089040929f109c216942c925f0f7c0da491da05e40ac252903492130f3467748398816533a40bcf310c4620943db84b090070f6419e452d8606101429647ffa42e1194235920a8ffb0efc4d247fb878a4aac78447f78b1657c23fac08103211fce18183f906cd1fc620294f28f9f15e4a3c47bd819619523d5d3150b291e9e06584890caa1e96366880e8f471c4c38689e10f4608b426489a28f4727a43d18b53267626bc4f888c7121e0fdc1e4948310521c6439b898728ca074c4a78e1b10bd1e8e21484270d8212140408719111a261c0ec885e8f3f160c28b47658eca26f4315891c8ecb188c31289088e7f08e411091ba8dfb160c28c46c1845a268a35bc3fd270119e68f4914904da41da316c407299d181e29a9276845b169c22c85af0c1a08b22c9c229236908b630386790006004400c85af0b4e10a4213899f0b2618b4922822d234d18b60088019084e18b433c80030b4e16bc214899f0b26181c22e91bb04524892325d41b030e439a316c0110cf2000c00c85a70b5e109c214899f0b26181c927822d2355181e3038429084e18b4325923b23ca493c0708467249519e622c85af0b4e10a433c86b70c1a493a35bc4290cf24594213923b0c0e119c92580e10472479233cc607084e19e4316864b8c9603848fb845d23bd18b622c85af0c5919e622c85af0b4e1834213867922e208d491246a584ce424a33cc45d04724582325c64b247e117492c464b88c2116c922460788b216bc2d38429084e181c30696148c7f477c22f91e48c5b169c30646078b4e16bc22c84270852586430690548a9b16242a645e5810212222f1c6cb0a2d170e20392888b7f11ac825454f85ea45022a6c429085a153a290c9af097e2782262c6b72c6911ee114903e888f184c30b82d4886f16842d5863686a306b41d542bfa0aa404c11c9030857b1a94a2b429d879218942ac86e8843f0f4475541cb897e3812029c23900a504ae25d84c11c65045e08b812b224e06e4859412b88c2506a08bd12d037242d2052d2cd0b29014e01a823d239d00d690f823523e100b61729410800700b40018fd6805b00b48b18f99005a014c23d847d2cc202942ff8117048e00d208bc02d2cc217fc0958eb0814b00b4029847b053900d61188e96800700d4001802d2cc202942ff8117112a205a052c0a5006a180c14e802c822f3d741188fa0814b458c0164035806a00b4029847f1fc900d6001802d2cc200d444a8eb51f421b041178ff50bea3d7201ac02d2cc200d42fa8f66806b00b4b3085df006a029474d96730cca3ac42f78eb6814b00d4a7e866d0cca3ba401681cb2cc100d6a7e802d2cc200d408b80a4839717bc0e54117845609047a240a587620e9c74d8e971d6217bc16883511d6d00d630185bf2ced000e01685df03da00d410f80a5022e0af40018ea4857b3a6c758962d0a41000e22380a5006a045c75886670972000c2458e12822f00b4141861f07620e7c10f82990b22109c29d854903da02a497e8079022e458a052c02d043e00d4b3085e10006180cab785ef0bea029475e8ea51d363adc74b860f054a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44940889716a60aaa1b3c2ef112e0ba45a9891885572464a4189b885430dd41bf895e83cb05649d241c19dea0704425887d03ca07644a141e59dea070443e884b03b61c644a941c185420d9c010800f1dea04b40f281f103e63e641da82ab038207641d680ff0b6e16c40ed81cd08e2263445c942b132624ac329864521b511c638c83fd11a10eb60ec899d0e32076c50541c18556070445042ab87fe221a0e0c2fd0382223cac0889d0e2a1c4c1558880838355dc44883e305fa16c42d4800f099e070494384fb29c214d444984410af20eb4238890f10910eb628b85190d5604e4a2f41c1899e16c400b80210d961b3c42481c1121e13dc29a83ad0a3622041fe81688383005c010851d0a2e07040b4484983de07b481943ad8ad20aae0ef889285430d9c010800f1dea04b40f281ef03da20ec1d6884f07ca0a8495786d91e0e3c847a2886f0646159c11087fc85430eb442783e510760f0c0c982fd06ce00840078ef5025a221c43886d510fe101c4248861027206fc435878f0efa1e0c1ab85b70b620aa415082ab214e4ce4857486ba6560b9c43548619092083c0f781ed218e44ec082832310c2468c36591a519661ac4432487f909e21fc41d488788161c341d5487f839e20fa42ac1dd10cd0eb641d8367075a0ff441f871903a2219a1d6c021001e3bd409681e50b5216e495785490db214ec2a1888710de0eb4288885510d6188c7d0436786ea3bd41be884a83cb066c77a83670042005c0ce8169001e066c09681e5109a21fc4a0838301fe3c120f2c19d03ca212c457837d02763c520f2c1ef03da24c40f28021001e066c09681f106ea3d0c78f8f05044207dc7748f6501b60a6a1b3c3a5033a0d9a77ac00f004207cc0f6833b06721a84097436783de005c01081f306cd3bce0cd86d907be4aba778c95b0c4a255a774c8f3108a03fc43b436786ce566c1b44ee790d618944374ee58be64ec23a1cac5097e2aca16ac2d50e860b3a76fc99f25fa51ca769c01300123b4a76dc4070196070a76ac2df26553b4e2c389f1018e07124d3c9a70f093b4606180109d8b0f442b693fb1d8a49da766d2892a1226f2764c4d702ba146a762d6571d623b122dac2550b693b0e12a842905e616d616792ad0b6a0a4a75fc43109590a3e2c387410022071a140c281051e0ed275bc5850cad0d2e1a7834b23253ad688b834d22093ac6046804300213ab69448eab872e06ca753c56b0b0e0f7c93b93fb29be1d040e3808d00213a9612a92b9072e0a5233ec06908a113be33e84ef0d513a8e26685770a0d0eb61d686d9073e000c19c86a89d3f160c9ea4e9b8b06133cb334e97808e3d6c22285db0de13a3e30a8e0b8122125a008c0112515087e008821e9c1300447ee4d558022587234ac0110d29353600893c899e30044ae14c9180223e3262cc0112bd1313e0088fa8966b0044aef4b0f802243e2348c0110d21286e008952a93e300449c7469380221a4a4edc0111e8d27560088f8880ab004402a49c9802251da4dec0111d5523c600888f08e8700443a146b980221ae24d9c01129b9268e00892d8930f004496d496b80224c8a4a7c0111a991f8e00887e281830044060494780224d022ddc0110b750096008802483fb10840fe4921a5e616ac24b490f80c64f2a481c4cd1203157c96048e3808210fa02bc05706d6085a44dc89b0006248479748cba56e3a7245bd41f0a31226e7f2889b116e1b3436788e311962402475c0031f423cdc1118f5c91c7000c1d6839f06760ec41d386d90bea036ca75886905360dac27f888711823faa46ecc53166a027c6aa48c19182233c627862318ad233e31586251ab123066ad8c590c4e35d245bcead00063cbc11d8f98913724047bb82351f31223601e805f01de05bc9b98132910f000c4438f211e760c8478148879e220c7c1918f0690f717d4a75401f803e56fc58748759cc2342c3228e5c90bf3b9c67847f781e64a9c1cb92768f4f0044200825506064a7c97f81a12976554c01295ef2ad5014e0298903161e073c5d847a383ee09ca360c011015a4b9235ad0bf1ffe05dc80245e585d20bbc64845b5802217643a14075802201d401341cb801a4dd2095c12b039638222d7c4bb0396384a2a6c54d0b5e422c25290848b5f12a4255923e8a9b496c84984a7248d14867698c0b0d6a2dda216cb0f0c4e2e62029c05303a2075c582405395ca07745d4401f803e2b940ed8a36803f07440ea8a1e80330ee4a3240118f46276c00c80530021006600f87f713aa10b400f854d134600442d7801913e251e474c86ab12d6534c0a880cb261a0db2216c54d0b6a10b441a87b9134626cc29085948b6b00443d189c913b5169e06594d2885b253c00f442984aa0bcc16a4427880e509a116c4c104371eac6c740238b16170a00fc7a3003e276a008c011130d007e008885f03be261a008c7a313b6153400f87a313b6268c008401f8d821e9c4de894680231e8c4ed84271436226c43d86c105ee00443d38019003e033401182e52159008e32289f08023008c00c8011003e086c3d189db045a074444684278d8216d42d38e0a845b21ec05b822d0852237421387d924fa3a3a214c6c105ee0f3c01180190d6e1704577816e884f221c3d189db11821652116c429084e286c46e88eb1b1e20bc3a8842d0d9a08b42f2832a885b) (ReplayFast.packedGroup 6 0x16a4430484589924d0a41fc1f303da527241dc2fd2b3d1ff641d8881109d003e1cb87150db207bc0f981ed0e7e1b3c389870706761ff42d885a903da07bc39f860d08de220420182a1001e0e94040883b109d0e960f781ed046f22f411082372035003e1d28397075a003a3fec57328c6247a238c8730e050ca61b982fd06510a861508471128516e62db85a928c618ca1b3d5351aa10d560f781f31321007644481d910b6005e44481cf1186103c00e80170b0616c40f694cf02a65344b12818f0d96147428d85372cc64d0a00bc70d002d0aaeb08961a802f0d541558017070a21ba00bc36707d6103c00e82ab1dea0f541cb888903b220fc422888710ca005c763857d0d5650a21b3c35505560e1443842ab93da22244f2840f003a0ef41f581cf06ce16e4155882e86cf22241aa89e5039e0d9c207801d077a50ac155882f13a224cca7389dc8557159c0f981ed25021b9c763868706760f5415589b912090d9e207801d03de07cc0f688cd0afa23643fe836906ce589445486872526363a3fec379116916e62d885b90d561b2437c94530afa23321aac8890b6e16c42dc8897039e0d544fe8a1711be514ca1586c912ea24f43298a0f0d62191491b43559112225c0e7840f003a0ef447383eb0ffa0d54a2988a511b20bbc955879886ab2224207801d112e073c47383eb06aa1ff62b383bd03e207cc0f683d506760ce434380fb0dce1ff441382db0e6a5114149435587d60ef420788f7082e0d54a1582ef11b123de3c7879124fa4a0476388f71d32244c3cc89fa91cf159c207801d077a07cc0f688e728a650acaf1893f142a0b9c99587fd0f221a1c940833b0f320f5449148979112076442d483f83b2073c41f88778b0e071a422c84503b221da443cee7110e0764312889691ef26d447b48558c7615a4a19483b9102215441d491f8b6e16a41ef86370de1245617e958091e71564a5948ed855a0a9c8c3484983de07c4203899c908715e437d41c18daa09343228352804315cc497400f8b6e16c4ac286530042003c09681f103e607b41da840303822504494897312f21914424435586aa23b449582ed12750d561aa88fd05ce24621aac2df05c2264a1a5c84306963ad4886434b86aa0d2c8c04843a3b20d2c88b470390861c0c1cb81ef03e607b419d86cf0e7d21268a890d1063a475a381c84307f60fe41ff83fd0e2a2454381891f142e256c46f8975127a15e41e0819505fa1c7450747038e2a210c1fd83ff07fa16dc2d885a90e0618d447988a511b2239c45482e1109123ce421891507f60ffc2bd8927124623cc4768919078a363c4179281120b3cc448249278b6e16a438a86350b62210c381891507f60ffc4b7895d124e3bc4a5e895692df065442183fb07f20ffc1f1896f07921b4c4bc8a15127e0bf414e89bf849a4cb24b7c5b70b5218d42d888430e060fec1fc896f12e626d4a5e892892df15ec0ca884307f624cc17e83c90e3a277248ac71510fe210c1fd83f907fe0ff42db85b10b5216e448a8a0b11a225bc49b8953140a06542c082fd078a1c7450047558eaa50ba4b3c5810e39210e421839f083922764dc891f1232188c482484b899218ea421c715108610741e8884b113a16c42d487191e1a259a44ec1ef03da1cfa425c843083a0f4442581ed03de1cfc2db85b10b5216e4306871901023b9c44e8625112e076c500489d913a076c50249b99372283c31389be937318ac31289b8936b25d431289729087212c0f781f103e607b44da8843076926d61e883cd03de07cc0f6873f10fe1c3c3668369136a063c09c89c511e621dc47b8915124607441ba82fd114a1e2c7598912938b07bc0f689cb0c4a255c4e28972939707bc0f6895b12ea27160fb8375117926d60078021025a259c4508ee69097212c4d5c5b70b5207bc0f686352c85267606582ce9097014495783d1079a212a4b3c877122a076c42249638d9a0da24a5d15b23aa099c841484b909624c62db85a903de07b431a915b233e08848ea484b83de07b439f85b70b6216a431a86cf1e1a003c010812d21d207b40c0884b063a0c848bf490f917a242e81482252301224e86c90ef063e4312439c1f103e60f3cb0d9611076911be439846f1125220648581df03b62202485c89303b22632450c8a1207e060480048a1830a05fc86b46b5a17e1ad40bd9006912306140bc911c90ff1c6400e487d888213da00bc1ef002e00840f9816b2a3e05ba00ec01d10fe260c0e9887c911f209441487710e6e552c1c7841690fb1c4c386887d12b622bc5a983bf267623cc447895690fb1c341dc89dd13ca2d4c485887d111f12e417689ab13da230c09b942b0c8a24ca43fc87f0039221e4cb81d9113921fe44481d91305007600e885a90fb4cec461486b8b6e16a41ed88618c66586a424c6450c4a48121b3c1ef03e64f9a00ec01d0e32260a00ec01d0e26279200ec367003a230a1d6c5b10b5207bc0f6873f228e46043068225010240a200ec9dd2856514c38695e30b0e06741df85b7003a0bbc1d685690c76132424b889b0aa2133c4a58849082e1e3c3c8927d25023cc44b189c51d3226d2424c37312cd0eb6a1594532bc60efc1d6841728ca514c238c37912810eb63c8928113963c244a5436786ce0dfc4a54367839e0fa41b383ad077e105c3c892811e6226aa1d6c3bf082e)) (q (ReplayFast.packedGroup 6 0x234644b85f3045e485244bc5f30bea22bc4618609113617c481e901f209e088c1a69011042201249eb956506663cf41954889912e2222461c8af0c1206444508aaa917b0e8495848af8d9e18242f885f50bde17cc45e88af118623441b68211041e0354195880f0b8244040e1871b080e0be466f8cf52a1a077458e48d18d9e18242f885f309fe017c468833f27ea594413d81ff07aa0cf406a8cef074203d46a680970a824e64944817291a3182427f86cf0be6237c468921b21a64554475c3231a952346111916d21ea4302461c5f30bde17d436788bd115e18248cb91b1235e230c27f90c921ea0cfc77691ad0cba03848d448c38be617c42fa91b3232e44241b6834f042122f68d58229242922be36786090be217d42f991cd230a47b4111834d2292084446f93f506da0c0c1ea84ff0679225e44b91cd045e461244bc22b0482465a444d02d207a08a480f487f81960b4a348c805100e49f49409512842318246c4405b80b6084498b400f801e1a42439c00f12ad21ae007893c90c3003c48f484f801e249a426c00f10d520fe0078eb08fc7003c769428f801e0a3a3d3c00f1d991c0e0078ec48d83003c3d346b9801e1b02008c00f0021087e007821e8d2b003c7044693801e225a2fbc00f0d2916ee0078cf08b6f003c62745b1801e2cd22d4c00f161d11c60078a1a88df003c4f8441b801e17da20cc00f0d250eb600789da874b003c4e44355801e26f2155c00f0d710a8600789b283e7003c4d141f1801e261a0f7c00f129d07b600787e28183003c0604025801e16ea00ec00f0049005e1408206801f003c00e8017109a22f41aa401783de005c15085b70b6207cc1b48401080a194a00ec01d0555005e150800f003a07bc0f881f303da0b441b4801706aa2134155c7030e2a0f3c43041ed803a07bc0f6873f0d9e003cb12887f0556005c1aa83a5109a100c20c43a5803a0e5c439870286ab00748e842ab803a07bc0f6873f0d9e589443f800f07f6101c20c42a1803a07bc0f686cd0e7d005e00e82ab1186098c381400f801e0a841d2835507b20f5c4448017072e103c00e81ef03da1cfc0f986cd06d207749de43a5801e213c00e83ac86ab0a841cb800f081e00740f781ed0e7e07cc46842a1801e213c00e81ef03da1cfc0f983ad13161b3c1bf83790676254c4a0835503ae22ba007c01d0b6e16a415089830e06586c007863285430e5c00e839f08e20a841ec899707aa23f40f781ed0e7e07cc36686cf06d20cfc4af83a5083626aa1d2c397003a0e7c23881ef03da1cfc2d481f10102061c3e8834b05a2230a150c397003a0e7c23881ef03da1cfc2d481f103e611bc36683690542257c41f83a507c2020413187d105560b448c0820f125520fe00e81ef03da1cfc2d885a90c1a020441f446f872e00741cf847103e207b43b288fd07be07bc39f81f30d9a0da4150846f126123464b182a09187213c49582dd055522f6155884f05d6264a45cc1ad035e0e5c44ec535038d213e17482aa907f00741d2883f05412136426895f06fa213a433c6bb101d1ff61fa928e8833106445c45b98ada4dc220cc97308322342237c997083718ac4be4419917257840e98866803b007417b841b08321c542dc846f255d16e62d485b70c6a07bc44e88ea88df2274028401d93061ff44c5801d0b6e16c40f781ed0b7211bc3f6888501aa195440786cd206516e600e85b91d76216e44282f88ffb216c0ef89d70e1a0076ac188c3130600742dc885b03a622f200ec98311861ff4389801c9187260c461888903ba262c4eb48c39316275c2dc958303ae22f6461897905f116e62dc88bc93171c4c43f8e1b003925e60f781f101963cd215ac24d056925d63b888252b2d22f60f881ed016222f24b9d5e12c6d22e645c95e1131925be1e494830c56513a4aec625250921361bc83851099242e2ac8a9b1e1122f61ed829a874b07bc0f688bd074a242a348c69112ad256e141804909f5255e2b88987250d250e967962a927f07fc6a6436386c60d741da46078c0e071a49ec03d09fe0094079851a8f3716cc31b45c98f36172249dc62b283924de1ef9500926707140e185351d5524be006800902dd24a62f7930e924f067c4a794ba924703ec0d34035806a45ba48fc40104aa0b3c10986d907ba247c4a7819f2ad1247e1ee86d908020954a5d93071d852466040818e9153262c83c471787ea22a22d7ce950e2d0e9616d83a48503000c140412b8b5e04aa2dfc4670b7d244e1bb957691030b84440483f87b220fa482c58b1d9123de7798ea68b970fe498042bd87b20af201bc5cb006d239e2c0955480ab0e8c02a46ef80d21bba2cec0030b39237e2e982b688ef11dc9e348d987825502132c26d04c90c561568314919b54247d345f78bfe17da1a9c6d506a522d60ca95ca91530b84a56469388021a4a452d5f51ed1225e1eb8d54910f0fb4a3e488187924cf243ccee1204501561d880548d0b0c2c342486ba6623b443f6486589a613da424c30902964d72155c2db10ca003c440886505b6218416d886b079e0f54155886b109221fc23742ab90f224ac0ee801d126d003e1ee82ab001d22064408864801f07c40f9800e91032204171898291030f3c16d88738e2a2182007c00f10e31b64ac8486f88120ed23b2c3db0ec9219616d870311fa0bbc48c48618b6e) (q (ReplayFast.packedGroup 6 0x25b44cd82f71e6225f6b2386e892c71a3c4f9853312a92506063894092bf534c1c889418186007249ec42511922404458491b83ae2662451c19503ae26242998944913f157c4a045338da6107c21284230abe1a342994883883e1094211855512792026237937e80bb017442e47a78722100c2b881c32512056c2a086b90506147a1c8c0c7249905de2bb84250842574c1a7872f0722353a02ec88b12f21e9c0bb805d1305087e1d4809680bb04f4462813907a205041fe85c1038e017429a821f258e25b43eec0d115dd0176034805d02f2108482647a782ee25e43d381d5084210942bb85070e5e1f7441887c725021ed420f842303be202496180990e2a25fc2ab84af097e2652404c41f0846202446488e1117615c42ac95d1258e22fc453809910db18ac25a4809901226244cc95d111fe520c4bf48098aee21b42ca8809139921b62ab855913812026239858d0ae24b1c1e893472ba21ae4063924d101212fc48d4809938e3a644b247a78f4e077c44147a78f4e202438788a2901320244af47a78ab21c5444f451f83e24e72239c3d107fa1e9a22ac3df0ae63a5c010804b09e611142eb893682ef25e44be841f02ee3ecc4be817709ba140421084731f8e115428f8ea888e725f40bb842108e6147e2aa841f084a10840bc817f10da3a8a239cfc708e63aa222ac06308aa147a0bbc5550afa1b5420f842512c622643df8176913b0ff444e88209307077c4c2497d92f225f44f7417782ee13924bec1df0fed25e634789d892e74dfc9618a29107e1fb24b1c42508461b542be8784869f1094210834e92bf1b542be889892372844a41891a90af26c419888569013064c445468f8d1e202244cc42508422262347c68f1359256644d855092af113c22885a1001211024a9d4831219253e06a818e9283107c2128f090d7f1a3499a4519a6de146435f83428d1f1a3c4ef434f869e4b5249ed09b09c922a620f842311511a3e389868e92630d4c3b5468f93ce1a3c20f84230c46158c1df8f31104a1edc25684bd13411a3e34784c926861c344ef89311012109421185530ada15ac4f7857d135a222c4f3862303264fa2498c809108a15b44e9891f10ba0764445491f810223ae0a9818e91530efc2b1862328c23cc2347c68f11892166181885891330d3c3e38506912b520c31588250f6e12d2436c7c70f821392430c2f310c11a3e389868e902721444c4948111051a3e38c868f03a62612406c56d0b351a3e38c868f1309202638c898490071b4c20f84250846158c3c287b3103a12d4a41862312351fde38789848fd702040c5468f8e1a1a3c0e789e70da6065421284230fd621b444c80811c3625643fb855f27a11fde39581908fd7073c4f38195084a108c4458b53121a18949f487b18ac626b2395c9f5023a2262363c6c70a391a3e2c089ee8bc3188c7634533a87a14ca2e4c58b28cd17161e6933688870c0c401434f884610943a4434b8cea20246a8433380d21faa190c56b0de10a0e35c90f1012d0846b0688a883cf043435c410b8b0e11c40e340bd877658f202dc19b0fee1542017c80f080a54c40e540058c1217c42fa85ef0bc21b3c199842106960d3c49e8005233648b486b922903ce19ec2e4920f005e0cfc4759156805f164444a84430622489c26e85c50c1e1ec2002c6cf127a18242f885f50bde016c8df91c3219619ec05e8321234e247cb288591050622542219073050a46f426e802f19de1714307868f04222034409837d03fa1cac002810a923f0cfc6a5405b8be217bc2f08223126224ac8bc891f069a035484f82ad00b524c611786cf127a17c44a0905d200202f41a69049126208424a0c6cf0c1217d42f788df27ea09ec14280d519de0cf410883a1041e0de416c82f719bd24f62f885f5238248ac9378223045e0d348bb893d20b524c62c88931050524f610888df27ea24c61428cee924f036c457c25b012d0d3e1a586cf0c1217c42fa834f2312466c8e182352382432c89f80bd25fa469a1a7c34b0d9e18242f885f50bde0d3c45791d9044608bc8a9903911be4fd41ea833d19de0e84108841d2572083c1bc8cde915f08a4916434f86961b3c304834f23a208ac11090d7207e455c91588df0cf60c4439492fd241d0d3e1a586cf044608bc114834d042240c48a588df27ea0c0caff434b8c1217c42fa88af069e0d2c493822f04520d34108836d09fe40c2493c34f115e249c8e8822b207d249e30485f10bea13fc1b6960904210d2e1a788af0be248b430485f10bea08bc114903909fe0db41a58210869f17c42fa91c3115e18242f885f52336249c27f836d04220d3c8854927a04209048c448af8c1217c42fa85a1115e280c493892b09fe0db410896090446440a495c92b207e08948ab492b844608bc80949278b4222bc50183330bea249c810913f0476466a493c6090be217d42f984ff0a3a470c7078503221522be2fa85ef115e0bdc17991bf0c1217bc493820f19be0de491449278c1217bc2fa85f106560844201930111a2247e914822322e923f600e812d026602acad848af8c1222bc19548d180925592461c3db036522be17985f10bde203c304885e912f157c444c37528e10cce304889b0be217d42f785f3115e2224461889711a2465c7a591af047644f402495650e960cbc199827b076a0cac407840710bd) (ReplayFast.packedGroup 6 0x211e4bc85770af227fa420c3fd05ea3b6ca5080cb0b4e053c1cd9526900701744bc81dd03a2156c0c98425084622ec47488db0daa15e4a6d8769105e209c6c788ab0a2a1c54453879911c11fde02e897903ba1fda3e3c6a112111ece96b845700d219fa3c4c94125111cae04f94868d2b18c437841b587b602c40da468f88e2070a2e4c0771c4114ce35c92c289df0dcc3fd44e9881621321a7d33309d106c60d894b507320e5c05680a7069d112e08d830522d61ae40ab8077031510ee2c58ee1099e15c40cd844b250e49dc27b81af0d3a0e5c1cf843b09de071c04882a08897162c2678115024e107c29282a1003a112c2e4441f8b16133c2b8819b038a4a2475682a1074e4eca0bbc24d0ff9017602e888b02ee25e444189d30d2a107a257c3db28b9107e20f885d0ab215e436a8425084612bc299819503ae1e1440e868f076e0f6c1e886e911fe18ac4bf468f895e14cc2ac8423084a15e436a81950f0a20740d680b112a6241c14e89ba8a67156434781ad013202c4299468f87ae1a3c458889f119112be0a994cf29a222e41d0839710d9107e2bc86d501f612bc20f804b0f661e2444f87c7032a217408d810d0e5622c23d9c571022a04743d9441f81f6107c3c485710c22045409387b390a2075c42087b18b1625040e287b31d59107e20f8fb30f8d1e264c4886303ae046408688c90e572504a6844af81f615642bc86d5084a108c25781950f0a1f1c3ec881d10ae1654a4184bf0e5627d430887888e5713cc025872b26161e26ae888468e5711148b189110bae0bdc05882968d2b274c39581d5095f156420f84230d2a596c04c80b1015a12ba34ac559083e108c3c48099008602c4257c0a70d2a12ba3c4d2c7118a15c429a83fd0d6e542406185a90f611cae0ea89d30f12227c0ef88bb128a162c1eb842112fe1cac0d981ad0a720494401472b8ab20264058872b11fd1e263c481df13111e2636a855903aa274c2bc84250846077c77088bb128a536401195d1078a258449688ff07e20ddc17e824d1f2a1e22441c88311331c544f3489592820712441c88312f226140ef885c910705dc4bc888b00ba274c44a8899023a03ec2bc86d5032a220c4e648999452279a44ac5790daa107c40988e11452520407d88c908aa3ecc441481382a6533ca6883a1072e204c45c886da4ee02b429b80f91281204e08c810d1281200e4a087cb25120a841d180968f8f1094211855f2136107c212855f09c91efe2c586b707fa4b0c514883f038d1ece05382a08d1f15c42ac95d1035e0264299417782ee27bc3fb89e70d1e27644d689df097e22a23d8c94d113e273225ad48305be569a210c4d702ba044ca0541778e0e27ba02ec88b00ba1a3c0bb833129024b740d894b507320e5c05680a7069e10843d889c10aae281a210c0990d1e107c21284230842281c4db88d3122e1b4c0ca857f0c561e143d984b48843026421284230aee10840ca891b0da6075c3c287b3114514160a581550d71108640188e0869f3e5c4a081b988de070a0bbc05d03720d3c51494df021a1f1c2828421119225cc4af89f912da1b540bb4421945203ec20f8425084213943df87c52ba62314514810d29be25cc4af89ef0d6225a2282ca29021a03eca6f868f083e109421089f311a613944b9895f0f7e28344b887c50afa1ac428247c78d1e204c4f9855d136d0d3e347834f0aa6148c29395d9252e258c503434f8d1e107c2128421069e03ec08c810d0f8e238450389f71282257c27287ed12ee1efc50c87c50d62574a3e3c34f021a046407d841f084a1b4c3e384e50f7e1f14401811b0d1e21b444f895490db046c086811901f610847518139127a1f2e4a089328f8f1a3c4f988c91282257c3f6896d13f205de3588176869f1a3c2128421069e27cc4fb88c9136215dc40181ad11720f6c09c89110a0e1f2ca41434f8d1e1f1c50389b711a6225405680a710da0d3c4c748958d1e107c212916b035a25541ed868d122e138c9998ef690db1a3c20f8423013202b405380b108de245c76d862b127212d478d92ba8f8f279c2bb84250842200c8b581ad07b621b43e38507027222e444f88b090db107c21287c12502138c3468949290623d2401c099016226b4486872b883e108c44a4533883e108c257c8a7112a22fa1a7c46f113906e602e834f095e279c2998813083e10949618a2908aa03ec0f384e503721efa257c80300ba14cc409834f02ea107c21189f710ae4b0c51484550132079c0dc87b3095e12fc39541b98afe0654212842108461f143c281b90a0d200e02e85331006204e2aa85571361200e02e8533069e05d440187bf13ce107c2128a2901f613940eb8812900714cc1a7857f032a109421084230f8a1e1428388032586246a401c8031452246a401c1e7037211544f341b9883e10840dc4533869e15fc0ca868f083e10942108423140e27cc4db92c3145211542ae81e701f613943df87c50f0a141c0dccfab037201a4777434f8afe0654347841f084a108c3698533252e45ac74a855301321e141a788990f6620743558139028a200c45181d7122e21b44db48a3883e108c47f886d12fd200e4f48965290623e2299c6e10da615fc0ca841f084a108c4b195d911461e1444c83d10f7e20740a2895109ca14cc07d8949035a0264058880292a305d44a88857078a)))) (q (q (ReplayFast.packedGroup 6 0x3a2a677c4bf1705337e9e2851c99770f44058876528da596a659c3f50daa56d2627c58b189d31ae38a9600989f1efc23995d897ff0f3c59ac2f715dd2c7661d9483176d2c3e2bc8c1c95d330dca418bb2953339a4a418c9c91db0f2c54c42a3854623b485482a521452a661e28ae894372984a418ade9433188c3138a62942f188c3138bb4942b188c3138c6a942312ec25f8e28854f49748f782a72169283e0ea8bca854747d48dc82a3216d1bc660684c117fd176602586f08157251c055442586f2109200bc5d9002d26ce33589b292ab0f544aa42b585c20ad22e2c3f90b89042e201810a93330ee44cc498d87d22632132c6d304c90c5636a8314911f0eec447488d830e2232016c3f500591b061ea86c0941b02dc3fe4a0b87ce0fac1f48bca940f077c0eb8a44940b36a47348d6311b2395a500cde3097e373a4ffc6232b2d27f621a84330e4d096612b8259092d27de2bd8bf293eb155c2aa8ab493bf0b7c5304755849a1d5221dc62713bd107e3138e9280b710ec0eb81df148a10ec0ef8a6d0876077c559843b03be27d402d89ad0b162b1c4fb841f018e030c1aa851f072e02b44fdc2a1038d27de21094d913ee27e6547837314fd27de25a8a8f14fe2afc52c868d05fa0f6c05894932895016e2c586d900b527d621d89ed83be077451648739d2628ca3d8c3bb1da914962c584cf083e149406380d30a3d12d61df84b48bc70f241708136887727c44f687b1153e10eca6c842113e910ee2c5819b099e15c421d889b0aa2107c06180c71242178c439441f8ae2162c20f80ad1d5927d66f28ddd1afa236469e49f39bca37744858d3c8843162c21089f3015a029c4a082a1038927ce2c5842113ca1f2c15089410d3d1ec63d889f1953e27be0ea8bf28f631b642c589ed00b715cc96194df014e1ec4150805b09ae3a3c49b86cb0a3527b654f89e783b62d5a3aac3c703260bf43aa49e587ae04940d649df85c219ca4eec1d517e1276e65c8623197527663228de28d3f4a241d189251d59097e26a869f0049082e24a825e8043082c02480450041275eab094e293474e7c18489a293a74bf4757829493a305340ab80b327322522329c9470525175630985ef0ca50d062ea83408ddb1bb431794188d8f3a84a7181590d8d273e2e6955e8b2747bc2c9921c8cab4e1432a49cd8b12529a4e5c257012d1bc69f786590de1260e020803d09ed19564c186549393017c0319466938f0a644ce8632938b4df4a0f836c9383197c92e49bd950a07545eb49bb8bf2599a4dcd03123a208bc8c449ab832213cc244492b925626ac11d822f227d24ae495919a936f43f428b44c38b42130a3e8d3590fa126d69aa89b324be198c93149b38cbe19a4930474d833e1d324d8d415052d21f634e887c935b15642ab8aba935724ac81049a384b2007424a80aa88f711ec81049a1928a122a4cec2990bb20a4a0b3c21302ce4e92055c01d0156025a4ccc3c507862d824cbc3cb026d26566bf8d7b086235e2452c43d0bb622924c9c61d0bed263e267851700da4dea4c6c3eb07ca2fb24c5c55b0aaa2d624c4c51b0a2e055c9e2451982a6162c28c498780824fba4c2c19f2a451a5e02581348d2b0f7434b86949307096414c486f8db60954437497fa6fa46d24bcc6a90da125de97e85d1206525c62d0844492db0a6414b8049128d25a63058444861f16842d285a3061e4c824b2c06525bd24ce9d489330ca9186630c8963812a125a4adc95b0c21258629b8f2892b73874985495587523c724a9c6cb067916fe82985bf139e48e24a8c3eb07ea41aa4a6c163054225264a38096927b24f454c837315112516304860b004924f61bd83811a7124464888d669273164484c84f492670c3c9cf492d8c8a38ca492c539012d246e9be93e12571245e1bc820f232923fe0ac8f2c8167055c47f40ab815602ca48acdd91ba23c2469d49119b5a396446c8e6c921b15542ab8c0692131a34603490789764c6a47fc14d003923e60a6810d031923d614982970b9a504a477d5b913c123a63878ac891c3278456248db8c7a219a46cc3771229234e961871a91932784462c4bf0f551e6e17286452b4a2782078c0f127c624dc2d2879a917f0054004813284a7094c3c147f78fee0b3a059c0b300391a0634080f709b5181e0a4810d0c0d22ee2d293de91730bf4a3748b189e61232441c3eb110522aead48da48d070f6c34148a9a6ca1f4a453c6450ff9228e451830e8e63278495b8f088b3f1cc42cf47278e4e167a13dc27b050a0ed2451c5ad0b661954407489f8c461894646486d8abe565a02ec3e910d9001e02e80068f5f01743d7459f80ba167a3d0c05d0f411c9e02e87268e43017439046eb8abe1a343754899a5a21c8c416488b87ae211a293d2810da6565c994852711b1220e1f38d2290db0f945f2430ba55a0a4c2da830b0501218e18193a090bb52a410b806b0b81215e4f496310b9521463cc92990179213604f92ba908f15b49fd927700860232401d5a71e610236201810b011a1d021aec35d0fef03d4035816e8f67080c9d3895a85e30bc499f45fd877e0b9c09b44258efa1dd41f282e3041e532a211c5fd0f65017602e897903ba261444c87f7100601744bc81db10ba1b4c1fe805d12f2156c0c984250846533c42089df108e1da441a88270f3222b44928d8f11dd) (q (ReplayFast.packedGroup 6 0x10caf2426f85ba09ba1aac3910f4e030c1aa851f03e20e6405686b908e233e23a9c74f0ea627bc3c24933801a24ca10dc1df04353c061748bb293fb034496149f387b602c478049f1ac1e2c0210dc21b03b627c478689f312e62d5a4f9c05b13e63c346ef85770aae28044fe859493e33c344f84f15897e2a6a4f9cf0d13e6086c4f3950707aa075405881ad09d22fca4f9cf0d13ce016cae894631402377c2bb89f29e1b1c3c10d4f01a6fe1fb449780c10359086e0ef821a941f15cc36c83d7141d3bf62038eee9deb032c2e183911db614d42a0815b05061a4a773c30308060674438825707aa4e7c7804a0f8d36283cb134d398d36546258ec0fb08852a661dc82e903ee55441c98324941f3cf430b92eb1f6927f63ed92811dcd27be3e1849882674d5caba813288871a6c22149bd8d6251d22e5c9e90b9601ac0b5430b80d64c2210dcef504360c2c6f340ed81da27f2185c05b06163c2c73085771cd61c5425f8ca10f9a39b2185c55700b630bc77e84bf0b2a1f6c94089bd0a2a0c2a4decc2f0aae3bf425f85950fb64a0450781d5137a0c2e38a830a937b518c69c430b83aa2c7210dcef50aae016c2bc821b061626f425f8ddf0b2a1f6493e8ed4937b36a46fa8e990d62244c0a088311a8a1cbc77092a51bd91e8ea8187d88617086c2bc8ef50aae27bc1c88a011bc616543ec87db24fa4a044f08ce301963b6c185815b0a663b9a21dc2eb0f45086e2bc8ef50aae016c0ea8a99043626f425f8f0b087616543ec927d1d32318c3e687151b5510ee02d8ef51532075410d83d129423c2c4de84bf10ea3c34417883325021ccc64c948308763c4638a8d209e1b27846854f0b87fa2e9617b87bc937b36a472e8e990d62244c0a088310e5e200472b8ee11ac5086e2bc855700b626f425f821b0b2a1f6493e89e11d322ee428a8ba70f9a1c545f5421b80b626f41e8821b29422f0a10dc4bf0af2155c10d49bd9b5230ac74c86b11226050441889bd0e5e3b844008c229533075477a85790aae016c7818ba507223c1c6608a99097e16543ec927d13c2310c3e68f058e2a344254cc3d11cba327438a8aef05b6343c2bc8557049a395c54c8e69099a208c41287cd079218ac08187c30ee209d46b18099094e2794181947f2a412e9678183d10af2155c60c84bf0b2a1f6493e89e11de212fc5d287cd1e093c1e17a80cb1dd13c1638a8bc89e070f4459a4f018d364e6caa382ab08e243da77ec1d518713bd677a81db170d3bd677a89e703b63bf277fd27d1dd93bf62bb8557170612fc2ca87d90fb649f494089e11642145458594831ded3be674c8cd09def1c545c24ef580b6076c5bf4ef385ea0ff412a8eee9de30bd45774ee988064a240e185351dd13bbe06595291db53bb674c8b469dd30e443d3815b0d721f84071803d035d3b4ea6f8ed29dcf3794a418c709dab3a646be4ed3a6ae28a2768c5771cc13b361f583e918213b260fb82eb0c4a453a762c29d19153b0e964829c8b6b0bcc21481ef07ba20ac2da4ebb8c4e37fa630c5791bcd016e630858b0b86016a630cebb18c2291275dc1d718c22a7c02d83fb18c20bd43de8d509d6b286417581f7229d3ac60eb8a9e9d5f2ecc3158c3699b3327c3118c9c999f100499b476587b602c417992ad0c660f6c12a80b113390e96200819b07b6095405882f3074a1d9418581ad00060124064874d11f931860ef81d518c1049e093811519930314064801c861710040cd83db04aa02c4179830b0851331e5819483169d31865f9805b07f60bd43de8c6099830f44b2593470d7131860ed81d515e5313e25f87cc8bc7039c074803b0169016e02d870f0bc528165028a4303a228aa502c1db03aa2bc2488c6270f7f12fc3c68773290d1ade1f68a048bc7016c2f189110d6e29ac0ed81d5163e2ef43df84210b1653646828cc108e6333c46c8cfc9223178c02d8abd03b607545be8c110f7e10842c594d91ca235742398da111b2390235bc5e31566076c488805b0d6e0ff42c581c702ba250405b94d92a120fd42bc85e316e2313c35c892d2cb61bec01e8833106a1ddc3dc8cc9198e0b6c1599361041e3182664c2f7198f03ac25c8594940b083cae449119222178c55949118bc6075460245e380b6178c4888a7903b607545958bcb0f7e10842c594d91a5e33242398cdd11b2346a488c5e300b624445028a6d0b1612fc2bc81db164211cc21087bf1a2234244858cc2940b28142f18a6c940b07542f18bbe922329d40ed81d5164e2f1c2c587bf29b211cc2108d2b19b2346446c8cc68bc7244456489110bc63abca318a05097e278432288330e6610ec52c4eaf940a244425f8579158e3aa6311802c940b2b14488c05b0bc63aa4502858b08e653643df8421122128162bc858b08e653643df8557084223245024ea99d523aba3c6c5570f721e34a4a4eaf83aa307269ccc3907a20bdc05895d12cb62bbc5f68d3909be3f649cd86330b560864755c2e529f13aa62bc85571192075460c45e380b6178c38a805a8bc7178c56485791d4f2b145638a2d1c130f2cadd45e38e2a38240ed88ad170e2e0c5c28b0b097e19142f14e21878a56ea704c1d503b635e657d8aff15fa12fc3118579005935560fb896e9aa307445164d4f8976165269ccc3b184e2f6c46c8bec8deb15e43d586f499eb189ca204cf18c56) (ReplayFast.packedGroup 6 0x193c32689d50a7a17da458d4b5023a14140c6441182c63a9c20888b11e86398a7adc37f0ff53d0e3118e64916322c47334efd8b4e3bf2458ce631e8622144588c169eb34edc2444f4b87d2073c00c8b389e8722c41778f4b077e158c7a18f711f7a51aa7a8c37917cd3d2e1778d2718660f9c3f6937f22b202dc09c8f4b1b7e10943c78f5091630fa40db82ef1cca0efc2b1946b039e22c4aac8e952b5522c61df82ef17021af479888250e663b8c1ed81ed016214d40d68f450c7a04dc33884b9097a180c19588b10da13d562b1946a9ea34cac00c83bd1ae23a545cd4f45880a562a7a1d159182d104675384110e3532d61bc946a8823398c2088885182e3a9c72583e91e8a3d0c65a8c69077e158cacb82ef06f24aaa7a1c3e91e853d3606f916e9e870eec7a187911f7a02f27a5c3791b7d3d2603b801c9e8b0fa40b18ea71c96073c73285632b2e20a439b80191ac22e044bac3032a89104e0409622882310447b88ea71c96104c6238d2719ae0eec2b1959710521cdc1bc8f46882710440b18ea71c96104c7328c9b05ce0efc2b1959710521cdc99588250ee2521c04c809f06f234dc8b58b4c88270b9c1dc84130ac6565c41487372b124caa209c3b905ce3dc465a8dbf049a0dcc7a38791259607dcaa8441182c645647538e4b0822068c2b28053039e027c5e28c3312ea4aea208cea71c9618e40b186bd05f20bbc8ea841308220dfc7a285632b2e207441287711e962c946628f4902360f5c181807b2a413d2e1778c9b23aa3e047be8405049a22043c182fb06d20dac0aa9309047a48027a4cb252c4633127a3c0bd082e0b9c6234f45973635c48b585050a593d0e9408f311cc916d676d8407019605240a785b49e833b7c04092909e7b305c79dc1cf17013ce6202930121ee3f343824f378a0a063a795c1cf182d3a9e3838e668c4312f49e94251821e047c00e4197891e19043108251032d07ae63b809f16b907a60f481eb0f052a3e1e587d682c7058c38c8ac29483539424e8a408def18ac37b9482929b5414a41431d92de0c74480472b8c56520c04f86f79e7220920b1cab3153e2b143958ac31e5650ac79e8a6d1e563cdc78383e705ce2d4c3898a8f15923a9c0b180b7145a0ef456385e1103a20a493e87750e6e1bdc159834d2655058e880816302ba07bc1738b53145a2b1c1de897b097212f49b880e5155614e403e894c9d4f1c4c5a98ea69e6f2d4ca6c87131d4f2b24560857d1d4d3cae5a98ed914591cae5628a9f15662b0c3958f3b0dc218e479e8a5928563cac1df8f31104a1dc4311942b0ada195c53683e7096a3c1c7fc8f369e7b1c345614f2b94da0efc79888250ee2188c79592ba9e771c4c5634f358eea1fb405b93609e57027c5164a1d9e56521a395c72b1565286632287d68e572b1454f872b143a2912395cf3515861cac50c8a4514b2158c4ff881d24fa3a7435583eb0ada20a439b80bd14da3cec1bc8a8e9e773cec00c8a7e9e7710047908213260128663868ac88e57277c5628a9f0dc228642b183e7077e27fc41288290ee21cdc995872b0dc228642b68f3b14891cae3958a1d839e28b2395ca370e56287279dc19514b23cdea438881013209940d983d714fd3cd6563871315853cbe31383bb2b99277e79789df154d3cbe17382e114a922d631388b49e573a443d849fb8b1627ea794ca8f0d622b02512ca250d6228ba792c1ef052d2a6607d8a989e3b3c742274f2187ae3c4c08988718d7206ca3fbc7f710e13c7e8b1829a864318c41904343a5e60d0caf34f1d8cfa3c6e2fc937d05a53c6624685f309093c1e3228ac899f30fd467c4c598b9a18cc2d580fc868326c41d4834090df066c1ed886e940b158c4ff49dd9a06341414e8c4092a73c1c78c81290436016c50285fb13ba09861eb86db081616344f9937f2a121fb47ab892f1a9a31642d4826112a6203a783c1290e0e3c6409486db0436016c6ce840b0b1a17ec9bf87ed2a1224bc0b784e901ee077c3878f070ae2233430c9363101d3c6609485fb1b3a3bc40948d9d0bf625cc0ef821b00b60d543878f079ba6376469d81031ba13bc69bf83910fda056c35c89e593ca25026cec21b140a27760ef89dc940b1c3c09449138c4a0a749b2843a8bf704a410d81df03b61c3c5aa44718d7a203c3f885fb0606067420286db2ca904a610d8e370436016c2bc8a051b3a11c40ef81db1ba635ec5aa8913137a28a469d84cd02523742238c21b1b3a28142bc81df03b607546eb8b5517e24b0ca6f840328c60d540538a0118de584c238859503863b6c3ec80b719c21dd415a4ec586aa3b4c76d4d9d8e2a28162bc821b00b6077c0ed81d5140a374caf58bf116aa37646ce8d7b1d32244c0a086b1106234ec3978ee1254a37426cecdd70af20d546e88a010206165469d87d91dea49f44f08ce0940b086c2bc805b140a3c1c7788d9d1c5e38d47858ec51d32365a786d2b7053936767218d9d1d32244c0a086b1106235643978ee1254a38f2783c21b1c6a3c3410d8a051de23c0c7838ec513c233ea762c82f25023b1278bc05b1c5d3c3610d8e329de3076c5b84a0583aa086c2bc805b140a30247788bdf1d32244c0a086b110622f3c3978ee1254a301a778c3d1181e30347818bab053a207493e89e11de22ef267cc645292126f674c8141137927be12d801c8f4f))) (q (ReplayFast.packedGroup 6 0x102c0ce86db0e8a40cc13d80f506c2228a76bc0d90fd9216e42d802e9d7303543f649a3934608c6118823d04464712118d17b0462450a4d1d22f22b6089c8cf402f8e1e00ba47ec8fd134608c4123902493474714117905e847f268c11f823b047a417a11fd043047e48ba4d1d15b22f6091c80a402f8566230c01781c313460bcc31c8e4b244d268e159817505f202c41d5447981aa0384000402f8566230c01781c3134611e475c8623244d3ae660581d31ba9268e6fd81d3186123f691790430466467a431d0bb20a11c06025844088f337f40e98c32880b09344b74351976207dc5ea428980163b5a096c07d00f20072017c61f03863d0c145828909861c0407e85cd0c66184c15982f302ea00bc98480150012018445088bf2ba204b2017c02f056605d4431402f8d9a116415988c300a205d449580d508f201f403c835102624d5c771802f12c236dc883912320ce425c75c9118805f10141b6802f13451c060e18f4309860acc0ba88630e01230e1c183851a85218eae883aa8e030bcc0ba828b0e024c3445f83508e0305d4144827f05161b6c81980d501c259a443181ad11860e0c45f803d0a6e14d447e93570e9a1014380851b000236dc79d91069e8f0efc1c08f549e87070c31c4f3b844e447a797c0af1e9d3c7e06887ec9d7f3afc17782e31a493afe67482e51bf5070e38a81c28e9300240964551abea3c7a12cc2590aa1070e6f08ebf03861d2278dc155029607ba77ed31d04123b1603d819085630b9c1584ebf8e2a0aca2dbc06b031d124ea688305128103e623785370a6a071c0e283a1018e25042db80f88387518c0e140078926001a753c30329a605441c880c304a2550c0c44e91a51a1ada351d03b0d451c9e78d92f28d4702d40f993f68177031435140b9817602e4393486390c6350a69cd36b0376038a667c887251a386258ecb1d030a05ec8054b1da08a05e48914a1d878e523a506c2e129490af617582bc923b247473349d5841e34324afcfb505b11a3e201868e9263474ca069146923b191468641c38e2a070a45ac0150012580a0e1c1c31bc1218e0e98bd4909b3534128833c88af115c36847fd8b0255c20e1ce311cc6070c64d476f860634e20e1c40f05660eec1768707038655cc3b787fd109a07645a6837b082e0d243c78b910382008c592484d83b22e723fec40f2cd11dbe0e1870705da189c1dd840f05661dbc73387fd0046369c3e58e5a8ffb4b0c04c8da71a1a0dec2da47cb86f60d223cbc4bd1d7d070e20782b30e920bb4313840f056605d436c83df0ede100c1aa8a0f1d8a1154ac98a292586056c3a681c3011e27f406780d3123a05e4889476f881e0acc0e98c168e9307645c045b587762872010c3df0ae65234010449d8946127425092428a33100c43143078a32534216ac3a107520c1c16a456583e6062a24fc779093d14ce1288188893f1e443d8449b85e609542d744118fce534c2ba8a0c856738c420886f305661c6a24cc2f304aa3bf2055c0b112821f2c0a780aa888704640d7442da4f200621c9c3bf2b750c9605481ef016601dc0c742bd83ee4542159cde10822058c731832505661bcc2da8c1728c63cea159c32528c60acc79d8b8106fe0af47de8ee71ac10af61de856503261b545e28f5117aa558422182bd185203ec61094e70afa133441787510e92069c24e84a31d250ace177946307d610b45c083bd082e1e3c93e8c170932369c686877d0eea49f43228d8f041e0d4c2ba82b3072602dc1ab8139038912663f385751b1e3432216c2ef07d61b540ca8581039e2c943228e19105e20cc41b87c10eee1cdc7a584170d360e2c97882b1041e2d34ab08443057a0c0c5c880fb17124e6c2ae84cd088a1d2421684a30936127c83e920d01be472a216c49900590d261f58796864b398c1f5832505de10b41a494850a66105c7de86d90b4e2ec4313801900a221345ea4533a90a0bbc3c7879124fa14cc3b7862d264a396c6d386b128f11dbe965875117622be4313809f0aca10ec13981a717aa07d407d869b067d14ce96587510b4e2ec457c8627013e159421d81a7163a2f521a4c2ef258628a4297810d0a66026407d83492ab21ff43b7814f1db51dbe5d8876f17a910b62168f3a909b0f6434d8303199e3e7c8ce8fae885b0bbc1f592c30a5e02641a49559085a02f44ea8416885b1e449658c9b085a35823fecc690ffa3a4405e47fd98d234dc216c62708750d26514810d0a6601dc79b92c2864b0c9442683eb258628a429794df021a02641a4881312be556479793251d4e0ee47a14349978a2ec45ea83bb0c4e006474894be864b0be417781b70b02073c1929485164a014c21686451d260934ae684b906921ff2192c58107d64b0c514852f021a14cc04c80fb1d4e01dc1dc8f372ab222d47a382fd0f1e1e4493e87791c320c940fb8c46909b213468694851702369c64d864505ce24c2426c84d0fce534c2ba80b71eba3432426d48507d62f145d88af905ce1914313824d013e2134ae6876b0afa1dd461482b1041a0792498c24d12622136313884c9ebb0b9c32287fd049a326a7a1cf470f1e49f474c8e5a9e5f31a466b8be70776189c40993252b993a9e62a8f2f198922d66348cd7116a34da4eac3b918a923c64688190882310446f0420187ba095414a92ad08121b6c97f820111e2) (q (ReplayFast.packedGroup 6 0xff4387871524f60bdc5908d0b1a1e310c6688d112b42344a456c577189a270c69748879e2a1782208c3d9000e10443ffc70f129d1046534821b19c1001e3ff80070822359a407cc571ab2520c6ba4411901e22b400389331ac6314432289e105c2093441984110eee221c69a4933800e24ca407c00707b234f23ffc00707b21c3c69e44238e7e06ec80c412987fa1ef2003c0070ffe04a2157c42320ca203a130c251032104a600383d90e1e2a7c387812904c2279a094c70f0842279a003c3d9025214646778b490a6604e41fe927b05ee0b6c75980f90e2a3fcc5c395fb1cc236b41f68577032639ac65089eb1cda396431283c7049a083c3698799099a2074412882729221da43ba87c50f061dc432082af1d460bfc4408a1d290e022c02c8031000d2d261fa85790a6604e41fe927b0a320bdc75980f90e2a3fcc63286f91d4e20c4419872f0eee20046da8b488a670ff493d85c10186031c06a85329b6b395c4438c9698cb03e41fe927b05ee1c5428c8ed70d622d1c6318da90e2e36aa5a4cdb31692319438b8db49daf1c541fe927b05ee3acc07c8ea7974a397464c87171cbd33be6f3892929ae14647a09613140233bc3d58e4993c23a646c14d1787ea2d7c5828b5513230b844c84cef9252377a4d7c3a1277d04a61ec89af02522e1c677812907fa0f3438a841d05ee2e961fa8b8517062c2c32286250792524414e412999de04a456481290e2a2b1c1fe8ba511c220bc9408cf99566520c52c4cef82522a7a553ca5507ea2a9c4ef8990946715dc2ca4a2593c22e0a507c29d152926be1ec89af03b61c5454f49ff9d322a2a4d7c3d903b62b2454f83fd079a2b1c20e8ac505ee1c5c52c4967a9b2377a1ecc3d919860f644b389af03ba20e46a98b331ac6357c4b980ab097e15dc6b287cd18a126be4b383d903ba354c6b38b3307ce02ac6288d6305be26424d2c3bf026d02ae2578ee30d06043429c80aa932315e432286272955259e1ec81df14fd24ce0948a7e9263031caa743d987b224cc07c89308fff102c2c687fe926724cc0ee894f04c217ec510494f825229b2499c92900b524c60ee8b20918733bc5b847cf8af22e1a1ecc3d90b1a102c3e787ff8fda4dfca8480c304a23b1423747cf80b627b4130cef104c11bd62bb8ac087b31f3c1ec86f528c6230a3dfc9530ffd1bd61ec86f50a3207742bc946312523d044989607170620d43dc948b16e11bd6a3181dd1dce254c02d8a2b144a28cc2ab84bf0c8a1bd21ecc7bf0a5e0f64461493193c236a474c8b9287b30f64753852f03ba2c2c49483bb129d1ffe0ee8a348f7f1ffc0ee8953157a299451a8ae10776189c96180990f7d1ffe0ee85790d36254c02d87ff141e24dc961861f013224c41dd95cd25762b4c6d495030ed524c62bc8a5714c212fc74947ff8af228ac50f8a33097e107a3e7c7cf03ba24c407c8b8712661ffc49483bf01f2253e5bf88a3168d24c60ee81df12622b8c51a8559077e10845708ad7157a12fc2bb8a9b1e6124c60ef8ac7077e15e40ef8ab32b762b123e7c1dd126203e43e78b86918707745c347cf926207743e780f916151f3e49880f92be624a412682df01f207741f38b7f0f9e20cc3bb88a3168e0c0c46194d28f9f1f3c4d78eec926703e45c2493183be2b240ef8ac714b2077c4f683d71dc2016c12682df077615642bc8ab315822afca41862b12de133440e8823104a07d43e6927d0f861dc43e782751e52129ca3f808881f34a5c8b580ad014e03e2494c493023e124c0a9807b0315230ea0189908f931ac474c87c91001228e17183790691216e58a8e9916051ffe1ea819d08060c0c4d2939b273e0aaa309ca9b13fd164635e8f388a4f4d9c23cc043007a038a007c5891f221aec327898f001d0c662c081450d620d6a168c5670da60f0404f84792906207441387830e6a0c6202ac05505a111e6315809f2a5e520a202c3d125e90d8649891470c0606ec9ff9018865b546c13843179e121a34082832c86270f0c126879903ee1894a2742b38ee220943cc4265829655d2119c24d0c4a1b4c119831304ca2832119c6d3293e0c5ca9982708463149c3c8402f846200bc17b8c9a805f00bc1424231805e070c13186391c960a1417a8233046235c46ab8cc51ade35cc1e48cf9290508c617a81c304c6392c31c82db03ee3ccc8ad838306ea058c11886cf22fe0c5c159836129a605444a74361878210141b08c0b1a0239244b38e4c880b3a247428c3312ce349a1b0c96f0d1a520c1268d17104a349419887712b7a2c92159cdbf19ae10146cd4231846208fc4eb8478846708149ac957904650a160e1871a846750340dd93ff24e2418411991c682cb070c7324161801a00240b9402f805e3ae49bf81c302c20bdc44286391c961fb40b2940d2722590a0b2c8fd047e3f042d0820482c300bc76b8eb91e3e4dfc2c6840b0386216c17982b3201a3f041b087a5050a05940b086130b225354494461388161b349eb836907320a6a142c02f1d720acc3d2937f10b60bcc2c6840b201a3f040ce892b050a24ccab243618816067436d828b04fe17341da863306c2184c40742b3805e216c179937f1146058415993511032203a159c02f26fe3ae4159885b114605840b288c31dae102c0ce86db2066164413d8361101e41943ff84871c21228e1798eb926fe) (ReplayFast.packedGroup 6 0x30e46118be903260fd474c8c4d099a0f1c4178833106a1924323876925021c943bb8ec706020b74314808a813709341e485770da60a74454881d104a209c93e87750ee2363c4408aff11ca2fb461381f90326287404d83ed0d6e13343c186430c821da4180859e84ef15dc5d98bb7174e2ebc6c786b1099a20c4116872f06563194284424f879225720eac31103aa086ea44800683ab1c3c02c831129121c540ef8bb5186e30ec1fa8991181d01660ea81d7049e2a7c12781d70af606dc13b8ee1043601646398dd12906104c413832b0f72353a02cc21b04ee06dc12781d70af60164209832b0822375c2bd8a010f9903b66fa8c4f1ba5016610d827722d6026412781d7062223ec63789750896317463a8c79028a1334369857b032a12fc31185950f1a1e1c3ec87db104e124424787590f8a1ed479893272a3a2004283862109620e2434487290d660164076421b849e086c0eb8de484ef075c0e88b57049f1c3c0eb81d510f22a7c4638ee110f2086c0eb824f12ea112c13b8c731ba237bc6bf894d1bd109de463821b10f2093c225897503ae377c6a68d7c849f45ac04c811b1dc20f5c0eb857b032a380c63e8ddb1be21b4c4ba844b2906361c6fc881d104e0fbc0a284cd0eb21f143dc8d2d04ee06f47518509120e093c2f587d4918f075c0e88b5710f30c441e68a8b0436270c77083cd0af606540db83110236596c04c948912ea1fd40ef89af065621e41f988c70daa08b46d48d4d1cee329c6968e3c918f02644638e7b1cf222a465448c7813218e4463824d174a1b4c45482771c9d2e967458e5105c21304313843123c2037c92148c7875a325465c8907118e1882550c33f0d9e268a545d4a10d91270e188948903be086c0e88ba5170d14be4c88d8f1e1a2dea10dc70703ae075438a89c30a5e3b8454e8aa900b62a842b9821b151635360a287c893871c540eb89c2982313045b349db8fb21f6c93e9281113e520c5ef8c091d32304244fcbeb18763a64616464f80ee3534aa144d5995a227c65743ad93b6325212fc4d50d763e44327864d075a097ca9e86d091ff1b0c47f4e1d808e3872587d2cf1d620872032c0652a7127be2bd8b0e924f3b6c0a781490b8615042d380cb080e01ec237892713dd0cd619a93ce9daf376c74c8d7a998f331c5a24ed1956e2b54a418a5c9d6317fc28e4ea9a00a091488f4ea780060cea748c55b0aae28aa6dac5791da12cd69408b349b3b118c9274d79a0ba401c281904c8b9f173c7cf4d05807a4c7a67cc5bf09822b1262bca531d3229924ffc9ff15512cd667c8ac693df27bca93465b8cb623a6474865f0cc64992474d26b0cd2499a270c2f304aa0f5427042af80da0aba364c9af0f46001c36487151b3a1c3c62b88e90aee26b459a48e98e2a1f643ed927d250223a4a738e9914362ffc54a4c57935a15dc55e8ab929ce20d43dc8b358e861652503c5a903591b266ce8eb11b3a281c51f4613897e184a2d2c5a50b421b2251eca3d1d32293a553c577157a313c53249e798460a745d7476f953a2a9c55445738ae61dba0edc1db03aa074451741db948e076c57b49af93c2279c3d18007182a15ec0ea81d1135e2cd474a8b7e966b2b4c5179463156e2b5425f86230e1e00b456b49af982a07540e88ac116fe0f344d7916b24f6036cb1149e193ce1e8c00389e100b60f3468281d108961c3c38a8c57166a0bdc5c1805b13ae112c0e8857b097e35e47548b849af32d4410782e52311315e682870f0e2a016c22581d10aae315a696c24d04ed341660c805b0e2a34141e682f7083a0ffc2258d79097e34b41e582e5169204da696c7151835341638a805b08960f343878d0512460f1c1f683f52ac22fb2491cbb3176a2edc1e588ee878f064c2ab824d013e0f1c6968ae9186e209c3698735124609da696c991115230ea68fc771143909dea4183c90c5609da682cae515fe2bec1fa899093c3279c3d189e100b607441e6870f08962de45be86451c3220bc940871516f60a745848b3505ee2d14172820f13ae195c8c74cef92320caa62bcc571705319609c891898af2e145c3894f161527864f387a3000e016c1e68c0d0e1e30444f0882f25021c54607829d17562cd417b8bdf041e0b944eb9188989b0fd474888428e5b1cb414e4c4b80f63d225a4cb49183930f641f818e9153093417088a905392d263228c1884ef207441287830ee20bec93f82768437086c55142dd849a0b74a4b4a1994322fca4f5c5590ab62bf24f3c9e7000e30540eb8dde93cf001c4f381d713d628660ee8af2942312fc60249eb8896016a4f3c00717e6016c22589c383a22d5a4a7c62507922862456d5dd05ce0b7c5d947a383be330a015c435005613920efc1df000e1e8c74a8bbf03a22c823d1cbbf03a22c844a7870f13862efc2bd89e70ab2046c22589750fea0cac4f588ad0f463124af68d028f47156426084110b2a1e8c61e48ad9a5a341c50888ac93d731142088d1e93cf270c4a7870f1a5e2f240e88b290236596c74a844b12ea341404c8d2b1896348466d8627097e3a643c6883493871c544a7cbbf03ae338a499c7f502551ffe38a8c4a8fe71c54594408b8116167a208c559053a130454d41df8ffe001c0ef8a6903ae28e20efc1df19c5015e02b87f287b32c041768b26800f0f640038411198603e428c892919c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c00383c1020e39640a1869b1039050e1fa81431322520c73b4143abb238fc14e897c820f0b7c01587151bb900e60a78d0880570b7c15a814f102636d4015800718e21c546458c9f193a12fc485402b85be0ad40a78007102636d401584430072398404e8f09103a49f4248409d8e52391201cc8130e2a377a015c2df056a11540a78007063a09340158d7d07a20ff438a841d05b6365c6aa8daa805713342aa814f000e204c6da81a3036e05d42f586071d321f244178833028e050c3e092811966078478481990ebe278c71a872103f6041c21a809d005600e2303ce371cda313c73545eb8aaa204c6da87151bce3a6441a87b91402165218ec2b508aa053c66882df056a053c67183d107fa181c68987c9027222742e0811912810b7e15a831d192e11540a7800710260b7c6d78d151c720dcc2f584b51ce10b7e22a814f000e1acc35b8da305be0ee41b983491cf612d472046b7829e11540038a29258603ec04c849f1b451ace1dc8d1b19a618b61748348863b0ad4409831d1932053c621845518c6053c00383b91146328218ec2b508aa053c0038813063a110c2f58da505be56a472f45eb829e1154003881314524b0c07d8099093e3692221c14f1026342a18ec455029e001c266844305be09342f5862d1b2e36ac18e84b48c5b0b7c1dc83492b5239b22f5c14f000e0ee422a8a29258603ec04c849f1b5224446cb449f849a0b7c1dc8373093e1ec419487910d0e4b2ca248936888711540a78443000d11560a787e70722100c29a93a107320c2443844439a1e0ee41768d13069233420a7c5c31db6032c29a8541029e052435c82830886007221bcb631d322d021c4c4030bd50b7603d8940856b0ad416e838903ba1c3c6ee42d1849a0fb416842dd856a20e41c481dd05ba1c3c6ef42dd910a001c3f680b722b210dc3878c7119c635f4a1783ed0e9e1dd416e44378e1e001c08284cd12021c1c6ec4389856a221441c960708aa45641c4870f16ad0e26003838916162d1c5908373096a1c1c5c24389800e103c5848621086e1e5215ac2b503ba064c31680591cb238b46ee8389000e325c68483f5049a1c544c882d11cd11a6e93e8e991b45193e16f834986e60d22316d60700b20ad40ee862d1d66193c34d86b30d6e0e2438a87290eae3262394cd21195e0fd44c88e808d6f3acc71746b39d6632c472387570e2a3a0a34dceb30d2701646af464f9d6636d4266864f020a240434986b30d3612fc38a8e688d37041426689010d351ace36a8105099a24040c985950fb21f6c3c287510f82158427284a10d371c5471a46938c9e041426689010d131c54736464f9d6636d402c8007124e3b6c06585a705ea04e407484b90c9e1f2469a464f80b2316c6ae87cd0e2a35da316c64f1bce18b44b380590d12373c63889510daa35f43aa8ce28c5b18b46ef4689800e18b46a0464f8c9e016469e81050daa13342bb81930d12373c6388753285d1a262ca87db1b9e31c43a8942e8c9f15dc02c8ddb18fa3524a1787510fb6165425f8e00856b581c02c82b50712230c3e78b870b2a1f64324d27d049510de3dc88c30b290e261fe819d124e170c76d80cb05ea150c0a7814901c625ac0c842b587120ad41c484368c430f0458f8b55168a0b7c1b9932a87130164599862d0b4e2dfc3e79607118616543ec87e524fa1cdc1c48eed16a22d8c5d0837307ca02f22f5d4d302a2063c9d0807b061225022cfc3ed05b915ce17e89be8a1315dc6ef45079afa377c65994f48963318472484919b1e397222ac57716fd0ad6a6980b7170e092c419877716422e0c15a8b0a886f2d5c00383d98772578c5c381df0496526441b424b944a2c820efc2e307b1016602c855b0aaa155c0ef895314563b8455a41df8622077c00380590aa64a5c2aa855b04963fcc02c8553252e57ec38a898a8497075c12541df80b252240ef8553252e15542ad824b03ae3fcc4c5424b9fe62bd20efc553252e170c74696068117254c21b40598496016c4a9808b00b2163c0ef8a371496291c52183ab097e15dc2ca87cd0fb2293493e85730e0e28f20efc24b12a60c44364808b03be3bd421bc9ed153d077e125895301162a7c188824b0d923b6c02d8f570b8614d44a988850116163c4f6869300be01ac03684370e35075602d89530fb64a0476881df03a910de18886c90b8614d444289ed07ae06cc77080cb080e163c22a9627086e4b9c16c887f04ba037c7758cf909164a8a247ced51bbd092e2c7824b0622001c247888501161c6a247cedb029e170c29a85a70196221434d9627086e4b9ca8c821d11790e2642d8b0c8497092c8b580ad014e0e221e3c57708210e2608d83d70c9e588a13bcc37097e303a125c0590116286210dc16120764bb405a407f823e01fc0c8408b8622022ca4486c883bf1f643ed927d2502315c74c8a0f152d07565708ae314ca3b0c519409b9d4e092a045c311043607543708059062252240ef89af0a0215dc0458ee10236596c4ba80990e1e104c13b832b13b622a485e859481170c44a4489af03be07541e680590e1e3fcc0458303013630642bb829d11522074411882524fa1f0c3b88d8f11022bfc61381f5034a1334a60833a81371b8402c8ae512462eaa045cff30e1e0c44a4489af0aee077c0ea86e10da60f3402c82770792093404d88d715f6) (ReplayFast.packedGroup 6 0xf040fb84b284e7373c02ec1d706b2075c2218081031e0164015814f00ba09cc3038bd1029a055c35c94b5064e3094a4188290e6e141a193c059005609cc5e884912906208c3bd83268923181c248444380b200ac02e8bd10656172413984bb00ba053c02c8443015a029c0f380b3031603740dd96388887181c0a782730aae0eec01594b508863094315837f05d207dc1c7d46b071e25ba283c3bb02b214ac5f14443829e52d402e860704e6155c01580590862188429494b50fb61f9494087370a0e0dfc3d88bc908861aec66f8f908c4309cc218805d0c0e155c01581590c4214a648385291836192635f94828c430eec01580590fb61f9494087370a0e2fac295c2e90bd512b625d85570862241c29584ac8c0f053c51492c303ce01dc02e80a729be0e36059818e87130474308939d008e029c4ad80b30fd50c9e34683bb05d207dc1bf8327071a1fea139c1d7071101760eb814f04e61884383802b00b2181c6048bd3185a22c4a41805d17ca20a41b98737017a30aa303c14f0c4204749ce809900b200ac139838917a21c1c4588607186e2ba46d4862b06e63c044474607805609cc2bb83890e0e12fc303462d83ce28a2310c1d70c4200ac60a462184e61c1c31c83890aee00ac48680590c0e12fc13b8c2315d22f5c369868d0c56133440e88230f863f9c4d346078f9a306a2f5c3e52c7515563fa86f08a6318947284443877630ec5ec83eb0885141ea4188f312122f3a221c2e928d109ce0a7858f04e6520438d427383ae00ac139890d0886209c3dc8506888724341dd844284e7075c015814f121a09cc283cc19185e28442ca4273982630643f287370fbe1ccc3ed87c1259628a4961809901f624341dd82ed1422305426684e70d0e24dc30f82750cee09cc1c7823d017912ce1ba934a892300ac60d445596922efa14ec0590539110e02c8c1b053b0a7437389e70d1a2f5a1f8c3f707e633b21f6c6050e590f660158bf2871300ac602435980562eb21a4c05918a10d161bf8a98863b22b4aea42df805601645e842d1826a067c9af42b5aa761004132801c829f00ac0a7819983ae28620a7cb5703a228620a3c2fd06e61e2a0a1c11d0ae24db427b869d27250276637862318f500ae04e937f0fda030c237807b0056102c2c695090b7502760a38143013a00ac08381b103f636646dd8b4b0af2053c1684147833202740a38577028607ec15a8d9705a3001c1e28cd12b7636a215acc6d1b42337404f88a91b89066604e814300561b840d881fb16a2331c77f881c828f051c0a7c5a7028621040ee8d7c828f050c0a3802a828700ac083809d0286053c00381b116fe06642bc83c5056a323462295bb19590ad61f885790326001c1e282fd056a520c40e927d10ea1bea15accff0e3a390a0ccc1931962391c1688d22829f050c01581b107da07742214143813a050c00383c50ab2053c74c882f25021ba41f882fd0dc20664a418cd8833302743698007078a00ac0d892810332064c39286e113ba093464541998332520cabe8b1083332c2414e8b78829f050c04e802b03622e1c71b8ca1013e39ac4548d1282870b7c0a188411bcd050e1a2809d0dc200ac0d8840f077e050c003814f1d320d24417883703ba4a0439b819905c627c20ccc6211611053e1b981dd162a2df425a8b2a828700ac04e85590362016416f81dd07ca0efc3708b3f162a2df45d08cf506e60bb4a35409d805602740fd8143029e0d6418e82b503320e24248431d83ba0c721acc1fb020e319a18ec14300560d640fd81b108aa0f620a7c1fb1b59050e0fd809d18c602740a1814f03f607740cc82b5063a0e261fa89911b861c546c1431d99b61c5466542b59af61c546cf419983f621046be414f805607ec0d88b03029e06620fdc5a7071106665a787151681053e01581b1081e051c0038389056a2c620a3c1b10b4e2d1a0a1c09d005606c40cc829f0712371c5a8871503f50276015814f013a050c0a38715020e31d20a1c1dd005606c4585409d829e0c742bc835905fa0fc401583c10286064c0ee844309221c74659882f0df21aacaad809d0e2a37d2248c1071e22339a221c0231082377a0a1c14f005606c422181430e2a041c5ad4443829e0c741ac802b03620dcc22a84430f6219243c7445583620fb2221c1b1020e2c8a1f6c02316fd0d6600380230d250c760a7802b063a041c658431d8056053c18e835903310c760d88b97020f247c083414f805606c40a7829f000e0c741f6844303ba31c438a8c9e88872c4c38a8b05086b0ee4171834887db00ac0d8814f07da0a7c00382fd063a3a6441786d52b2a064c1e0864f1dee345a18ecca1005606c40a7831d06b30a7c00383c105fa0fb40ee86890ab6064c6ed8e01013e189c25f8a1d141a1dcc29884b2863b06c45c3414f83320b7c0a78b010ffe077461f414f83320b7c0a7831d0332077416f8f0519c50c761e087f30c5a2c6a16fc14f05fa3a64418877f0d620fc476d813906ea0d620a7c059000e053c4208b3303ba34f20ccc02b033234bc38a948119da07745954199829e2e1c4208198856b2d1c0c9850103ba141a0fdc1dd1b0d06660ee8de6828f32bc7598c7a82872d847598b94820f133c183403987720d22015c2b500564dfc0a487ed12820464762402b856a204c0158c971ca60ad4015803908aa)) (q (ReplayFast.packedGroup 6 0x278221dc5a70a3110ce2bd87fc882326b40b143c78f4633121cac3110d910d660ba8952869305d42fd43318db21bb2141c01b0505092e5b881dd1b9d02963f287370fb249f41258b6307722cac5a882e70bd5017624c8006800b001402e81d106b10176002805d014a0cc458540ed890a3b942464005800a074402e870f072a0d241e4805d014a0cc407687150102063c6358139000a0f1c67a94830fae207431e875924fa239c51280b716420fb61fd82f525de52821e3c05d014a0cc45b84395814a01741988b868693017405283311ded0b7e3028c8281db0b7c00281d100ba02941988b67014a01643d980ec8617035ca7640ed80ba0294198800501da01641858b8305d61304302872d17460d2c32283490fe50c2e59d8b3d165e0bac26083ec800b001416fc70f00b900ae185818e800b00ac60c800500ba0b7c02c827306930bd4193c1f706270bac8a5400580560174052833105be03b418989eb00b209cc19384590102063c0fb892b22ae404c7e08247000a45c2193c579065608b42088bc886272bfc5e58c3b053b0b8418940a5853a029464b429d814a3274052829d064e0e542bd834900ba0f44a5080ed078e327c1e295bb18850f1e649873118810e56052805d0e1e3282193c0a5053a0744585429d814a0d6213bc2772bb609acb2e4277a2e61a948fc4273a81e06ec0c8426f987a06420a7c24d1aa9029602e870f029e017407680a50c72528c02c84052ac2275c137827303ee45cc8ab862506ea36a2139c63903ee45cc8ab83751b5228546cf426f8c72230438f9226814b03b40a7802b04de079405282730af606540e8827707ee0c9c1ca852f189e2c7a139c02b01da09bc0a781e5014a0174a50839b05ea0fec0a781e501da00ac02c829d01021fd448c9349281e54a43048f7512550296afd82730af202946078bdf15e209c460341e58fd207949d1808126f90e565a7839516510a762bd81d106560a74193cb9f17160c9c6d4429d85d610448e88375169d09de5d18b8f064e2d42139cc3b15fe309c5f68271820a2222137c0ed00560164137857b04e6074459d8c4f166109be5ec8bd7179e2f6c2bc8c4e845b15e4116832a829f0174387829d04ee03b40a7863900ba0164137862b086509be21d805d01da09dca5183c70af6065414e83c1029e18e42ab80591d163a0473b8d2b0daa35342668da91336101416d81f704de241c2ca8e2701023cdc8b984a920e109be12687d90fb61e149658271094609ba21dc14f0c4e01740768277053a18e402c8433880a07dc8b943c7853a09dc076814f00ba00ac38781a30aae103c0ba8c2f294610eca418c4f103a30e461588d718462f1c93e84cd03c20fd437c88430c921d7c35686af0c8e10cc3d0429d80ba1c3c02c802b029e03b414e857b04ee0174a5187a307e6110c1e38d68888715ec0ca80591182155c1f983c71aea203c6b686d307921f3441284cd14821dc4a5f43c7989e26446bb427780b2053c076802b078e09dc2bd81d108862e2c6278b8c888707442bd81950886155c5cf87cd092213345c94491a906207436990950c91110e0e8857b189e2e1213bc0a50aee2bdc60f8757185902960528afb189e2bf2052c557088609dc0528c2488871d5c6278c22887730ec13b8c3713022f221e3c29d0af6074459e8c4f16750a765e9857717b2313c5eb40a5814a50ba0a7c05d029e03b4aec829d078e390c72283d10e1e391ca50894f19fd0f1e02c805d078e57641e8843b1c7a38fc3878e412942253c67e443b8af638d4481890b01f624ca1e3d5d91ab2356c1e8870f1aba52844a787a2853b03b40158059179e301c6078c09120615dc07d85551215053e076802b029e0a7421d81d116e60f1c3fa80fb12062dd21e3c57b078e2e0a21dc1d116f50c9e784868d10461dec19343c788220caa1c6cb95169e2e8c6a68b8c853b053c02c81d1166109ce0e88b3c829f017438782730782053c02e95fb00560164617838d06561fd404080fb031e052c09a8043181e0a7440e882724fa1ee46048595120612e46118c2701d6363c17a8bc0871b00ac1398c2f071a306a139c02b00b22f3a0a7c05d005601640a7827306561c3c1e3438d871a104421d43c7985e57ec1c683c7186e10ee6158c23020a240a1e3cc2f082213043d5889e871b2bec2088afc84e72f4c5ec8bd7078e2f320a7c7f50102573c0c780ef02e503b638a805d81da017463840ed829e03b41c4805d04e60e341ec802b00b210ec6a28ded1bfe1a34a418823104a209c3bd87b70f7212b419580810fd20c9c6c1443b829e03b41c4805d04e600ac02c843b1bba27dc208832b01021fa4a4188230ef634f434683271af910ee1c6805d1bc903b61c68639029e09cc02e805901da0474458939d01324dac21d8df71a82244c6fa443b87b210ec6a28d8306ea07dc8ad443b8aee313c8b981f71a8d03b61c6805d005610ec5fa8df70af603b221dc05d1bba15dc02e8273071a155c0158059099a10ec0ca84431a8a37fc32486d329061f3484a881c88870174139838d189e379221dcbf9189e2fea1ecc62b1d750e360a792c31452537c05381e700ee0e341ec814f14524b0c0f3805d00ee3cdc6be43d987b2053c961809929020164139805d08761c1c6f3443b9bbe353474c8d3f1bda20bc31392cb08750f6602e83d8864f) (q (ReplayFast.packedGroup 6 0x2aec175824e845b0d6452c41dd97fe3bca078c08b000a0d6452288850e76170c2a085351db6032c2038885033a001402d822d00b200b41aa828307be28a407881f12706019440f86372631022e002805b06b201740458a43148e292c51c857703ba1c5452683c52b761c3c52741dd800a0d640458a391496290c02e858f075628fcae883e707720c7451b86271322293c3838639149a3df411984b4811700141ac805d01160ff43de81dc858f0abc1e2893b102e2982157ca6315be260457141dd81161c3c0e8c00507fa1c540a881d106b212cc55e8ae1146a2b8c78383cb05ca04da0e8c005256a06fe1ac88e1166a20ba0a8c00503a1022e002805b037e1b6c3f6937f0b1a102c06180c7055e022c2b883550a3e07c449788cd01a6033c30d87a5091605420dfc1bf0e760014ae882ab06aa016c1ac92c31452026407d81dd14e2297424f8a9083bb4b0c04c83df000a57441558355072a0d642bb93190c3e07745708a7914ca24f42da42ab86b21dbc53441dd896629b44ef8e9300722a520dfc00500b60d640df82c707ea0b4416e87ef13221cec1558a5503ba287a16ecaa303ba28ba155c3dd000a0d6415581be85a328ac0ee8a9c855715dc163835909664c6430f82ab153d0b1e1ac87bf15510aae0ee88728537299452e8a55028e294a116c25510c21fda0e8c35914d906fe51081dd14d101761ca8007147500b6045800580ba001417b870f079e55eca50802d03a2115432b81bf0fea03ec60e805d000a0bdc38783cf2af61c54a50845513de10741f1802d0ab61bec4178c1b25021d441e58ec7034e187c04c84de837f163c22184cb24b9017602e81d1005905462a3853910fa58a2095c55b110d01762838bf3000a04ac2838a0100ba054404081bf045a1fb441c80c3018e142425d422d8e7606fe095850702a2020447585070e0e379c002812b0a0e07ec38382f319c631840168a010ab61eac2584151800a017450081bf02a21cec41c850905a106264ec8de682a3001450082f305b60f743838c6102a20c1ca6794d109ae0e8c1f180d101aa25041c680490536187c6f18ce31bce27645f741518e0e00b42ad815118c22804247859482a300141ee81bf0b1e132c50082f30fce100ca69815107224e8429a80d1018603540c4845107520c2434a801d0e46012414d862f05560db49c885bf1b9106fe2c780050996226c02e8311037e1cec3f68eb90186031c2dd41bf83f6041c0ce83dd0d320b7498c822d04fe0a3416380e5076a030c06381bf0ac904ae002812b09321562095c12b0ab2001402e87ed26fe20e438380c3018e052423781ef00f603ac2838509097212ee2dd82d19bca242c6ee412b805a0014095831100ba12ea095c02d097604ac04088eb0a0e3184500856e825700b40d1800511360b440958db50a0e15be0fd802d0ab615bc3ec85948adf49f467184b11bcd0b7603d93190ade1a649f784f509f614fc26987f911290b4618394d105a2135c16e4559897600b2247c7d924fa123a168c307299e53442c58107071a14dc2a384d7072e0e8c06382d103de5662247c48f1bcd141e0ee802c897707745f94443980a12ec600442593b2338a1c6c15303150c66237873885ab1bfc4c4422d8ade13e42ec84f48403038c14b807b0411029676f88a4805b001405280ab17060294002802d01570bdc74a87bd0746141a016c0ab040200b41888005014a0f3c17b957b0e1e08b418c857b05aa0f14add8b8686332bf457f88ed11dd02ae00280a517fe02ac5a242d584022e12055c005014a00b41e782f72af61c3c1168af1170e3864418877f01550aa632282fd032a50ec18c82a9155d08b616a8b20805b2ccc5b88005014a0f3c16a805d05ee1c3c20e83a115e6110c1008bff2b460e3431186570f4600b4040818f29364eac852402d982215ec3d1802d0ab208b45c3402d805a2e8a16ac0050a2a0292100c715014902ae17e83f306ea083cae2879a814b001405581ed28c602c474a83db035a4b7407d82011a7a029416a8ded1bfe240c6fa889708490b5600294631d2a3b8c69e8dcf097e15ec2a98de5153655f2052c0a517e60806055800501620f6c0d680fb25ba3a54a3181ed014a075c10082d5186e308c784868d1206208c615877b065210963f48da885ab0014a3180b11d2a126c96e83db035a03ec0f681d704020b540eb84250b9217ac3f48c148bd70b9c1f381d718362f842778c128b93075c2bb8551183510965e08bc91e121a34481882317861dec3f4832917710b566078bbd180e240c17395a918121fa45ef420183ae2f420ccc6db05e6102424892ff0402332430f863105aa014494d40ab96ae0664052c00501562d5c00280ab1706001405580a522b2126402e84250e0e2e145908579940a20a439b82e709822d1a212c7ed26fe04e405b9159000a02ac24c805d163e2d1417384c1084a1e3a052c005015602945c1424b940a006641487370031029600280ab0496155c00280ab0f9e230c24c805d03f602942ca455585ce00e22a8c5630c2514be2ae8796862f0f0c18b452ba5a21542158c3e7056114a62be89bc8a33157ca3843a589360e92283c2f71975138605589f28507004c14144c1877217aa13dc00304f512ce3a1816287e30fa41f844ad9d2a25d2248c0af09c112164fa816286930d2474844438a02) (ReplayFast.packedGroup 6 0xef468781fb114636a21c9c36d071f073c60c436d86da1c4c0fd942b071e2e4c59b8b95164615e45ba438fa85607ec389838f28560e4c59f8ba316fa15e459543938afa0e4c1dc839507ba2814add881d2a062c621eecb4f0aaa2ca21cacb450aaa2c7a1c9cb3d16620e4c58b438f97422cec6d48435164d0db6579871316662e145b883e904962e0a034c06920c9075e08284cd1e12207441387850e6a075c2b043599846073c5c543578c0a1b8a1a8d30b296a3874308434f90c60d3c92c846924890d3e236961e86930014ad98c76865300141a8431d800a384216ec10d029a062a168cccd09bd0b1e1f282af8d1a3b02154c005078a31a46528cb70d1a157c15442abaa3a13441ab42a9aa0a1b9a14dc0051ac1093e0028e548467001464d422d800a1c3c6f041e1800a369a0edc005182d068e00281a283af157c34684a109460d3c37541d58c4a188c63741d1800a39920dfc0051a19068e0fb8c6882a31c4c6f2414f800a399a0a1c0051bc104ae1ba883a81e30e5c0e3408fa6d6503c0d7408b816652bc00e405d960a07dc596405ba802114402cc06901c500b662e81f71a6100860a5881a800f050ca5a400580421c3c0168021000e15ec0db800500b60d6402c8f1703b62b5c56a8ad329460e545388e2115010166010808b294600141ac802d0822001c2bd839500b229f45448a850f4612fc3d58e1880b300141ac802d08220084003805914d62af455d8ab9078a253c1548a5717fe2a3202cc08b005a0d64002805900ba2b845538ae280bb00b4003857b032a0d6400286d507ee01741e2808f01e256ec54a8a610ae6286a078ca51129a299a047c00506b200b400383f700ba0f1401083d10af62bbc16d808f2b76053c530408f86b229446278a7480bb29dc531899115bd0166045802d0042001c1ac800517fe574405880592cb603ec02e8ae312062b4202ec359082215ec02e88c529cd022e003800506b2354202eca951a9a2b3a02cca7914ce3534537402d8e2a0086002800703ae0d6454f400786b2001400382db005a103c17b82f500b2017404581a303c21d7c3ce808f148628e45258a37097e09340fb802112de2932047c70f000a0d6417b8715082212cc17a82db14da023c55e8ab9125a295c1278aba811f001417b871503aa00141ac805b05ee016438a84b30dea101417a84dd0ae2592c66084730132037c06880db0a7e29b4163916f0b8210bc21c806d0e8e33e2045c007005a1c3c16d82f705ea00141ac808b14d62af438a81be811700141ac84b300b61bd438a8151055e2b145168f07132d00b600382db06b20014016808b05e601640478885148628fc5258a371476155c1dc84bf0c4e07dc1bf8021071e2932047c00701160bcc02c802d000a016c1ac858f01e2170c76d808f0aea3b4c53f835909660b741ac81d081e3001c04582f300b200b416d8359000a290c51f8a4f149628dc51d85570c4e0ee41f584bf06fe07dca358a4d00434b0c0108f4c811f0bcc1aa8edb125e12cc09c820314fe0a6c0fb916f01be234a045c02d000e0b6c002805b06b20174045812b011e290c5238a3f1472292c2bb83b906d9023e002805b06b225cc37a84b305ba00141ac84b312e6023c18e83c5000a016c1ac84af09c203ec099863d026e2b4c4818ace811700141ac805d005a001c02d812b090a022c5218a39149e30bc168408b800a016c1ac808b01e208b455b8ab5157615dc259890a845b00140eac35900b61bd40e8c4b3046503c6002808b05560ee41ac8485072a0b6c02d92c329be27f4053868f0dea12cc53685950fb21f9493e873711c224f4995408b800a0b6c02d8359095e518c07d80f1011504ae01680072ba20be2047c359158d022e5518ad51596220c7ad40078116023c003800506521c3c002871506b212cc02d86f507a212145778f0b03a9001e0028359148a023c045800500b60d6437a81d1000e1c54a448a23150a29f40958a8683a300141ac84b300b61bd424281d1110a1c5411681dd03ab07542ca41d1800a0744385831d07fa4ad2047c08f06910db62a88a4d2586518c04c8911146d0d26002832986b22912168c8c91495023e045800500b6023c44285c301963b6c29a802d1dd23b8c497805926ae28a439d408f8116001402d835900ba00b404787ed26fe25cc06382d1063b0d64259805b0dea0b74119c233158d0b464b984af09c203bc168813285bb0d6455a890b15750b4635c84af07b61954261896c826716347a2408f800a0d6402d8ac1000a0d6402e808f026600141ac8ab3000a016c1ac86f5090a2b1c1198a6d14b22afc54f86f7099a129c324423392161f3452d4133800a0d6425780fb01e32b1c4818abe811f00141ca805b06b2564c9618a2929be518c04c80fb0dea12cc155808f046603c45388ad315ae107c52e40f186b208cc32b82ab0966016c37a848501e2165430f87db126e1de434386cf0652196c54a408f87be1b64201874d011e24dc365813281e30d64078423394d62a74546849f14ad03c63c688350ee6315c4ff92bb14d9022e0028359011603c452294a3000a0d64119948914fd08ce2e185350a7e3b6c065800500b6163c18885270e2a0774116892f1eae02d42f180e3099611f427b422d800a0d6418881dd158a18e425980cb15de0e6c69c84270c7a0d241ac822d1d6a)))) (q (q (ReplayFast.packedGroup 6 0x1f743868525285606dc3f38d0b06da1c4c6888a05103a49f41dc83550fc91f9ea158d128fbf161c4254525a856338c3ed852902c650ac3ef81d91a1250ac2928b208fbf4dcc68445298fb6058c29487dd28561f92294c5290fbe5364a1584210e26334468888d919851f7ea158d0a8a531c343ee87df099a1f6ca158a6d1a26040c2948cc319a2222c3f2c1d916411f7e3ee942b1a261f6c0b184cd0a5250ac6888cd10806076447b8b208fbb50ac67147db8e1a50ac68987db28a650ac668942b0fba1c6467187e51a16204c4948b2119860dcc17e946f0fbd1f96a15871919c6514c1dc882f250228143efc7131a211f76a1587dd0ad2041c0d88719108a3b7c1c98ce28fbb50ac68447db836e0db23ecc1d9161509be067826e8b6f53ac2db821c8faf188c64547d581820fda1afc19f10920d7c13247cf85ea06fa3e6c7950fad1f2647e874b2c851efe9418ec68e071684a96449983ea1262298c531189218ac68145318c4a188c62043ad875a1c0c31385308e0733c4727468f961218945bd45c1942e2eac3128c0e8b533abc606416f962233d45bc4129827a05045f440c181821c0c210802f025103061e8816f0d1e03040d985352a2a0364577416f82de1efc2e0416f8b52029c0568f0b0e0611bc3df95150fda14d441080ef0ff205bc03587c501be04a23e2c1c301d20bd432b87950ede18e48e3878703c11efe2d480d1025116a61fe83d1035a06cc29a9515038e030c0088119125d03061fe870307a20e4434781ad036614d43f39515038e030c06085a9007a00bc075468f87a202b405387dd0d1d1ed628a86570f2a488a2c5c3d5076a324449f80af0b1514be290832b0f7e1f0426c86230cee201c3da92810a5e565c36e47c18aaa193c0e78724809f02bc02747bf8d1a156c0e7864686af12f431183568f73158410786f48f6f26cc4da86650cda49c23d5c5550d3a1a342f0869a8f4715943118572862f0dd418b42a3854626d42b246a5841233522c5c39929ed12ee2a8858b0d4a2a3c25d40a1a4b2493c05092448f430efca35479d86f21bfa3cdc077261900160028fe28f2f0014abf4795800a55e23c6c00512391e1e00289d48f0b001475f402f800a00ba0e1c00503851dfe0028f5082c700140b141eb800a07aa3bec0052b811b9600286e48ef700146db4777800a55623b9c0052b591dbe0028e4a8ed30014a64475f800a53ea3aac0051efd1d4e00293fc8ea300147b841e3800a078a3a7c00514911d1e0028a5e8e870014623473b800a2f12398c00514e51cbe0028d268e5b00145044729800a3a12392c00517351c860028e30898f0014263471f800a335a385c00516991c1e0028d368dff00146cd46f5800a3602378c0051b7d1bb60028dc08dd7001471d46e7800a3082371c00515991b7e0028db08dbb00146f546d9800a39ca365c0051ce91b260028caa8d8b001472d46bf800a30a235bc00517211ace0028df28d5f001473e46ad800a39fa352c00518051a760028af88d3700146054699800a2f9a34ac00517a91a4e0028bf68d1b00146184689800a2a92327c0051bf919260028dd48c8f00146fd4637800a3152318c0051aad18be0028a828c4300146b5461b800a350a309c0051ae118460028d728c1300145494607800a2b722fdc00515b117ae0028a308bc7001456d45d9800a31a22e4c0051761170e0028c8e8b7f001463b45b5800a32922cac00516b9163e0028b9c8b1700145b4457b800a2dda2bcc005167115de0028b888ae700146804571800a2c922b7c0051a3915960028d248ac30014674455b800a2e622acc0051b79155e0028ac28aab00146194551800a388a284c0051869141e0028e8689ef001472644e3800a3a22268c0051a5112fe0028cb6897700147124227a1ce432c11390c2896b4894113919a89672d7c0e98afa896337940e981d915f9128e3629312893f17349e1449989ca5164271448f8dba1b7c01244859b0e2d046bd8d8317ba36142c08e0888fb463481a822f23a90e1e1cb838683730e8c12b81b888e70b6c4a5826904d641b2221c0050c721c4c0e144398ada3c4a21ac4bd026d075e2b386d30326075a208c31902850aae0a287590efa0aaa18cc005050a0e4c79e4285800a0e4c0e18e65000a0a141c984111ac200149bf88850fda030c18c807b016e1634205950922b200bc0028f710b760bbcaac87fb286a4b8a216c0051956311ca738cb6883f00146148c3529ce2f12142c00507260a12208c393080f0014731440587ea0fda0a3c0050726070c7428005077e0e4c20281fb1cfa35bc7438dbd028e228c09c8edb1a4910161c983f7000a0e4c79543f7800a2e020b2c00502c90fd60e781da87271c3400c436d99f650ac602401986da00643898e611cba0e4c0e783f51abe397c60a8d0b1ca607ec17388aa87270ef42b481cf07260fd6a158c14872721d41c984b91cbe342c2fe8e2e872b30b460485fd17850e4e9a1859b185a30245e185752b750066389836d072600646b383951cda50ac0fd95e3077a159c1fa8d0719ba188c1b982ef28d50fd6a1581fb2bc638dc1eec2e70c4652da1cac1cf183900661c9836d00320e541f581fb285610b41dcd4e71df10e5600c83bd1aca50ac2be8cc32b76354a00cc1cf17a20e541f58018872b30145028c1a87270db41c98e6b2856) (ReplayFast.packedGroup 6 0x37246f38425069632f46708999026d0d2e1a58bf111da25ea1a5c60506950a2e17b82f30372048c08e802f020e09fc38682db0e260a1c145831d0c8a0d2c302832a863b073c590428b9416344c73683bf1ace38dc2b183dc850f11541438bc9134a2ef2143cc1b0bfa301213fcde3037b06f460c4259839e2c9a0dec1cf170505de0dc8123005e15a4179870d014a063c09c811d05ee4dcc9a1859b063215d43898de504b23c6c07280b71bc605dc5f983f1037905de0bb875a84b30bcc17b949b27560394143828d1b9e590c3118de2837302940c840ed81da0392083c149020e378a08bc3af04b103d638981c2814b029438980a501aa036c070808100f601dc21b89cb189603d40f9856909a6561a07ac0db01aa038405284371396312c18e8081113607b417982f705b603d407d810f01de44040dc827f05161d3462c840d2ac2271418c8de506560d5c08b8bf908aa23b421a43579ba2374c4818d3a8373020406d80a501aa038421b89cb189603d407780f3021e0c740f681b906ae006224ec82f106e4a0439b8417093a28141bf8bcf039e2cc224ecd631e120d620dcc0db01c20bdc03d8081087e06e21abc583116e146a0dcc54d1b9d03d606d80d501c2029421b89cb1896067c18e807b05e60bdc24e818d0372052c07a840d04f63c8c06a80a501c201dc04082f705e607b406d831d093a063403d8437139602cc625814b03720c641ab8de4886f14e4a0341b983724d0c492846e86af0b6c2068173033e03d413d80011b9e158c6e48357086e358c6c18ded06460c7c28c44378c4610dc92d435786ae378a250c96126e1127618e818d051609fc040889b01aa036c03d82f305ee128429c853d1396312c237849c89430a2c13f80811136029406a80db01c20bcc17b93430b3615042a289cb189612760a580f52c5d124e1b1949a863b1c34052c02f0386035406d80e1010207b403d82f305ee0b6c18e8407014a316475e86030656267c29181d10a4214bc311849d211d0c7621d814909261fb42ac87290c8e15943578507077e228a052c081080e0c74017808105ee07b407081c3014a3b7c06d82db0a4614843029241211a128429747fd84ae02a404b8495138d1fde03b807b01ba035c4a48c4a8fe7386c0b1472983861ca23f7c2ef0fd70bac2df47dd83de273a0a8c1510b7e0b9c3a147db81ae1fb2274c04909d11f1626580e68f1b1f9c0f0453383b2155a1e3c1430aae0af60ec83f683f70b9c2b881d90e61054617082ed0ac105260a881fb0e1e4dfc0a487ed0186312c0c882ad8fda030c4048839023e087e08c841083f705443ed83fd057a0f3493d853305ee05240fd80db01aa13fc6259289055a150410f41fb8a6605241fe927b03f6522442e8191023e25041e384cb01c90f1e17b80df0f890af60a887db03f600bcabd839b079e00bc1fe82731dde1e3432b885d057a0b948eb91510446463a15ec743057a0f1a3edc1510ce7070c38d4523897a1c82156d5430321054601c81510a4a1c34a1586570fc6041c291830708a218fc0e4867301be03849fd83932c16585c98487db234e492415690b08fb71f6c22f905920420ab47fe47dba09a485411791aa8ce70c1c31f8741074644040a4810726764d0c1c985392c1619cc06d8691812e312a339c0e5069e594436796248c7f1f8c06180d901aa4cec1308392860f534418380d90a6e4d0a291c151020e148c03d843f2856514c7a980390a4a0b9c38686570c7e19cca00941f29a224144a04673a3ca429422d80d723dd18fe8f191830c8a083c6d6452382a2041c29282e70fc600e429192f7262206c631f9030820f06c40838edf0725148e0a8852505ce1f748fb438ba062479423291f682a31c340a887190a4a50ac0c486570e26379431c81d524d5054638680390fba1c64292818916a6514c0a88805100e49f49408dcf0e2637941c5957d0bc224a4596415180721f7438c8525031210dc33785230c460542291c7191b9d10de25e8dce8717373c25e86230cde201c94085e1086e2d6a0bbd2811b9e55f42f08b3280730c74386831d0fb61c4c0b1838b0fde05dc18e85250c8a00e41f382e7255219cc20b878f24fa1bec29186911b2607046434691882e1e449408a0528d6189463f467387161fbc9548177063a1494322803907ce0b9c2c3837b070234cc62f8d930c4a1a4433984b90c76362c2af86e90fee2074210927d29ce36321c5c7ef070a0c745a987ef0a4a0f9c173838b0e264a745b684170f224a045028b64871707643f74177863a1fbc0bb8b5316de1f6c0ec8ab082ef322401c8d950fde0c7470687131c561f6c2b187e7156100e618e87ef007250ac0ad885f1c2e0c742018741016e0e44a6c94530a4a0b9c38c8e0f0afa539c4538177106e0e2c6408737265607bc94a40398fde1fcc3f5831d0b0e071406381c70806385c3fe856d1e424dc46a58d890072383a3fec7db16ce076455547f786f607645a147f3863a149417387efa7ca0c723f5c31d0e3214943f582e71b911fae18e8587038a50ac3f587db02c51fae42f865701ae036481b817922291f6e3ed831c8fcf18941e483e505da0deca3547e58fc6161c2b681e70232250475647dd8c0a1f6e38c8dc90a4a0f9c17394530e2638546c48e05077e14a631185631969149638c836da85614a468487db02c6)) (q (ReplayFast.packedGroup 6 0x1e6441387350ace0f2c17b87cf037e45042d3829b0aae03fc0d3809f0e410bdea6c86c50f32207493e94e705e71c3c0a742a18102132407540a588c24152027c46d1b390136026804f05ee02940b1814303a6076a052c2f305420134017858d0fda031c0ce840b018602941ea8f1f0b221d1475c90330f4a3c9c36796048543013417b867284e30af40a1404d809e0bcc17b8b5304e20134112870d02ee07645c185250c8a2e1a146c4251c650136386804d0b0e09c45a9804f05ee0892145c1cd16ad0a1e5b881cd03b22fc2112ced915e6074c5ab404d844a0bcc32b804d24910896179865704e22d4c02782f7044a0384143828d0516119c22d82a12462042490c42a1830205ec15084ff21da042487042a1a26e0424895428d809e2d4c13882f30cae0894425807d051a43ac98f8226851b06049144287a44606040bd863b21ca3414897422585e6195c143822508d24162112c271163a12e40268b53009e0bcc17b828b10960894750806b2612121a112cb1d051a05fc0c290db234203bc097813103fe08948ae428d963a409c8228181200603bc097813103fe088c80b428785e6195c92e82f30cae09c45a982f709920a1c145c32b00722dac0ec8dcc850f01cc82c42859df609f6113827b88aa074c0bb4227a45205ec89a420f8a6e1cf2076c227030212d48ab404d8e2601345a9804f05e60bdc16d8ed901da2d5a026c04f033a161c02680df01b213243a081c503924bf41d1820f080614ac9f78569001624bc26783310a210136026858704e218ec13e85d704f602a4061820f0e8109f69dd84450096228213dc27104f609f4085427b84e209ec13ec04b0082228213dc5db0ba2175c026870d0da2169415089fb22020344107404d8bbe01349a7934284e3013c0b1422f93f24da453d420f872e505a0ebc5812b7506f625981d9039a2fe20c4c17b030a4022083d2132442129c84140ed82c612c40ec81d3070a0efc5788ae710062bea052c93f04f5013e13881d707aa08bc0c4804f099210dc05282f305ee1c3432b840d0322063c07780ed0a7a041c13e828d03de3db430e806d1341041e179804f031208bc13880a503ae063c07685530a7a14ec09c807f03220bdc264870d081a083c14283bf07aa06f45a9810705b6039405b801104ae0ed44aa861f10221ba4246881d104a180c3ac87330ce21154473852e84e302940c78f1b04e10a161178189050e083c5a9828484e3075c179822f0312013c26480a501ca0a240839561060609c2076c1d7045e013c0c484c9020e0294179937100fe063c14580e501da4eacb268444851702940c481d7009e132417b818f032203bc179859b1d6e15146e583d5045e10dc13e828d1e3607bc30e840d00da3db44d0420f850e0bdc1078de4850f075c1ea822f0312013c2648437020e0294179856b0e124dc432b82871d2e09f41468f1913250a1e26480e501da0a242229633064109c69cd844501d9083e0c4870d045e06f45a982f305ee2d5c6e785e1103a49f45f98ce31c32379a0ebc22f037a062402784c916a6041c17982f705b61c3438981d713ae55849b88553041e578c138831d177d09c62a98271050b14e460d4271877e1274138837f0ff651ac60986231c323902138c27106f234d2138c3bf28d6188c6a9420f8cae37940bb8271090a083c8df42719636339465e82711995075e14282f703121c4c5a983191bca08bc0838bf31a7a37745ab81d71b9d0a1617b818916a60c646ef422f837a062402784c9086e2d4c08380a505e60bdca2987e3108a15ac386822f123e0a146f28ddf050e245495b8ed6850f2d5c2f0881d24fa0ee46f341bd8312013c264843716a6029417b81bd0fc6247c11782851bc508be3fa807f031e03bc128894103de272a0ebc57f03ad06f617b8de303122d4c0de41898386013c17b81890fea0ab438d418983b60bdc0178e950312050a027c04f05ee378c027840716a6041c179828b045e34647378b8b077a073c61194530e1a36cc4518e78845f0a2c02784070696514c18383bd05e602940838e33050e18fc3f6822f19ee364471488a31c3d0d2e183804f071d0c1e143804f014a041c2038e3316a62dac117c431114a483c824822f048e08ec8d3924527b64582145c287009e101c5a98107014a0bcc4948e33114a0d641458b6b164e10c44eb87e9122e36a2145c929071d0a1e17b804f080e2d4c18c83070379013e027802f1d2a0a1c0a48404850f013c17b8142809f052417b83dd17e60f740a48b5315e60d2c30282db05ee0bcc0a48b530696029408383dd05161c4c2a083f10e1a10d436693110a320a1c0278395031d150625e8c04872b0bcc32b82db24ba19d406f80d9100a49f44e8839529ce3072143c3190b06145c29b859b09720a1a28cd0fd031d10d632b926687e31c3422a428b977a1814145871317910f761a58b5305b60f741f88519086a1c4c29cc1cf170910d61df84348a330f745a985190e1a1914297c1cf170d14661ee82f316a60c72212ce370c8a33ea1f8c3dd16a6052476743dd85ee373c5a982f706960b6c5ab86050e260a2c6f2434b82920caa145c4bd0c461efa13fc7550ac20fcc34941b9880a050a0c4c1cf07ed05de212818919d904de4a09100820f06e4091802f023a0bcc17b82db0e1a05dc25c84c9020e09fc14587131bca) (q (ReplayFast.packedGroup 6 0x7345ad42df8b06083c4a142d181960eaa151d42b0523032c20341398ac215c418c81cf10721cea087c2e5078a1b4c12681f72b8d015e18183f900ad02ae08780810996043c02682a324f60e841ff81c301020f3c17887950cae101c5ff8077042e0e8ca8880ab02720a6430f82910f6a46e411491f48523148c1fb85510ace12ea09cc04d0152094419c833d05221b3c17a89b4821f013408784b904c5043e151804d24f60ffc0e18bff05e2544420382d12032063c09c8191021e1b3c97886030f2a053c1f18329064a4c9437d88330e6619bc33a82e505bd0ca602684df01c6187c05b866f100a1d6447381da85a34b4ca11832906590a8e16882a3079e52845ff804d26f223c480c43298652132a196c04d01d603a40548eca865326acafe818e84c7098c07542d19426070c1d1804d079e0a5426194a105462ffc10c892a8547284c1fe83a3079e52845ff81c3009a01dc03d8081042e0b4406e80cf05460a5462c873e8547237cab682091fa2101c15182f58a460caa16fc7a30e5d02261e6808883f307e4345862906590ab614d81f704650a8626482a08333066420484910db64bfc66484290c9a1d9412a804d07aa1ff416f82ad05ea1c641948b7116ae2e0c5c28b47077e0f94177852886530bd438c84910db6102497f8cc904aa0134167819907aa1ff416f806b0cfe51ec0c78ed885eb124436d840925fe332412a804d059e06641ea87fd05be01ac33f82f505e20c8e1fa814285eb124436d840925fe33240cc84290c9a1d941fb42df909e162a0f5c1eb0c910b161df83c90b7d068e0d1870685631e5c14d40a58562058a027d5f9009e029482640a381464532158c1311141008e38c802285430a84040826384de03a2101c637290618c2011c2f513361454158854f05ea008c366842306ca1b0c13181650d563b6c16f801f058a080c34e855b0d6e0bac09e910c85bf108c1b28273031e020419582df0dca455a16fc60524490b163a783230bf5080e0ba81cd057a007c194868d01fe0bac101914684c71af41584245858a18da011c0230b4e0bd41fd85150f7a059415886ab0a9e1af43668273048a0cc413185c905be1a32198c273097e141c16fc42305be0d9467742639d3a20bc94082631616520c2bd4263a502070c3b78ec6848b358c2bc86950c6e098c308402385ea14541fd87bd02ca0ac4355854f0d7a1df4011824506460e0c15e43238bd61d1c303826391961e62122c69507061d3a101c263155a5034a07936b04060914831826b21990c86900865d24050c766b181f717650bce2b581c285630bd420087bd05621c641fb42b185621c6420342b185ea0ac4a50839b287202dc200839906d604e421383d30a2a0c7419082f311ce1d6c94087990e3208ca179c71905e50c8638c81da863b1c640e8430f88e641d2183c62f0bc61d1c76485fa858b233c30942bd8d2a07342bc42b18e320bd4a5083d3079e18e43b7854f08020e641b482cb1a720dac158823984720af48a7824322f50af611e823524010ac638788b30c7a1ef436782b123aa456c91a86e500460bac00f8637030e0c8c44942b18c0645cc37282350046481c194831f06ce184211cd1d5245e08e48ad42ad880232fa122d1d5245e08e4122915b007e410a149c2c527ad07ee0658554838318e43b79226834f0dec1c0870682bb186c32786dd11b21bd20a8c8d90e1504ce36a86d309c5032e0d380cb03b2155c0118149055a19ca065c3f70526059477080cb0abe158c37540cb852603e40b1816502ba008c065815103820f9c099878d077e070c58585d901f2058c3b785c306f63d52099c29302ba008c0e1813305622c2a099c1fb02ca18940e083e7077e008c065815d02a204cc31e82bd0dd23cd440e42bd85263bc426c816483830594149815d0196008c0e18743038215c407c87310ae6158c3f3871f05633bc438d41c1819607042b7815d0e86059414980230f32207493e81d90e62052421d871f1d320ab426841c183820a4c21082bc838305941838625052624a421083bf0046032c0ae81510da617ac39881930ace1e641f3824d28d620743c1877529b218240e083470c0e236c1584307852624a40ae87470526057421087d885ef158c2b9423187ce093411887b08527008c065815d02a2070c3b78639005e47e20ffc3d5009a3cbc0ff8341052505760ae81fb804619ca0aec04d0386067436d840b05ee07ec9bf84e107b602c418e815d084226c4187886683f7008c0fd816302920ab615687f483f7059406581a702ea0bdc3a880230ed207ec26c83bf28d6188c0ec857a85ef069c065816522b2058c17b832108e20c1a190c931009a4dfc25783db0162056c4b6430783b20c1a18ec4e9095d0c1e1df84d90ae215ec2bc82e707ce188c1c0946a85ef070c09984c301964e120eec37f0c5d069e01181428197008c0e188850e35008e0e181d100461c3c17b80cb034e077411940cb83860ff43e7927b01822ffc3a18b0b0c6e032c76d85a70a4e1d1c07f876f0c720e0c86c42f78e1e03040e1829f034e53645ff876f085a593c58540238182008c1fb41a78faa008c0df86570f2a08cc0f0804d05ca21743c3918e8047008c0d381e08047008c0df82f70fda02dcace87750b3d0bde0df824d05c20f2c3ca814f06a65672011c023110a1b14ad0814e834f) (ReplayFast.packedGroup 6 0xe4615982fb880e032c1c8840701960ed2159c70f0f9e00bc1e684070196070c026875f08623b843508ff30ee60acc0fa833b05f60eac27184bf0796163a1d5c42d07561c92216c42d0b921c5c34e442d8ee610cc00f83c90e39071e20380cb005e070c02681c70f9e1c3c2188ee1085910c606581c30db216d437386cb0792075c375442d879a0c0c3508ff30f8e0cec42b81f50d7a0ace1598b0b0e4a1a742c788810eda3862159c2b3075715540e685e285670acc00f41c7805e101c065804d038e0eaa213c43b0a65071e0178ee1095a071c1c843ab884e0eac36e4427884e0eae7f983aa884f1b9c0e78576884b15dc36e81cf0dcd0ff60a1837903c10e461c886e2876b00bc77083aa87231b740e986e6838f100c1c88f210a6a071c944815b01a227921d8d0dd21090ea6020843f074b15a4ac343959c662e0c6b18c790eae37b21c5c3d505310e262c1820f116e12821b6ccc9115d0dae75e84fa86d301341ca436188b2131a1acc459089100e63028038868f11ac01c431988d200e217cc46700710bde232803885e7118c01c42e388c200e216bc45f00710b1e22e8038858b116c01c42b187fa493a157c35907690a4e06081da814745f405141178762045a13fc0f50ec9097e02687dc84b70f5c503424f821a1f92125c40f063108c602685ae845b0db406541b385e617da0d8c50f0d01069e29280ca82e3013442741678bba3bf20b2c2e905c6294209cc56d105a00f43f0410f802a1d22045c03903624c441c540058e1a1c3c148800507560794387825f000a0594203829102860a6c29087550495003e30d86f50dba22e42ca400582ca00147c8863d080e193414881c304be00bc387810f001e04e424d82c50ede022c056807b023203ac0d787770972154c0af87eb2509057e16284070eaa0fd4414873728b5022e12f802f000a1024087870f05223e443268165001e04e42c486bb0db6057c04580c50c32332405989611309022e16783a904b6022c03b93d905ad057e2c484a30b6d04e620381c302721d940ae815f05361d540b385d9055e1b7a0b3c8d9049d057e0ae862f0e8e1b8c163860882bb069c1a3413982ba1a22007cf910c9a162435d838926f6263c974800e821f00141d28f910b1210240e1825f005e1aec0b38293021e057c35c813919920b2c1b4839925ea06b43b78639007a22ca09cc6b901c6039c23b93990a2e025c29b812d10d606ba087c40906d60e6418486b912c206ca002c1c303a2043c12f802f0b121aec09c8705000a0f6c0588ee30caa14dc4dd400584be08c4203827f04060a44116800502e20b9c0e7857909de15da0b8c1cf0ae104e612f810f02e209fc11682910e1e0e8c01785af0272148213fc1712ac20782118c25f02e25584116870f071208c409c81e0846305c41c482910e1e148209cc139080e2814414873705ce130414d42038522076a0b8c22d077e0a4412f81710d2a1d3c39d8381080e0b9c99587912502281434d417185f208b2087c2910386097c38782b12ac21ddc13f810f084e05c4101872f05ee1d0ca358625080d080e12f81c3021e05c4213870f05220ac4ab0827f0eee105c3c89281046608c410186128463093438782912ac209fc12f8777082e1e3c36381c3005e08c42aa87530de2065479f9430846308c4203410f8e1e0a44158956104fe070c12f864f0dea1a4c2b085bf0c36065417e810f080d0ac6387878504be00bc212868906920ac41b044258522097c212869503a618ba212c2910e1e070c0e881bf0f0a101c1bf82310849109e17482e30e850fd62038a050ede21b4375425f87ea1c3412f840c884b1d1c0e985c887eb1c34116425f8e1e1c3412f814287970f2c36989bf0f31097e386870f1072109412f8859080e112c1fa870b0ae20b9ca71823b1f711096386870f080e032c212811b03711096386870f0286103620380cb03b60be60e98162847f4dec26789b68477013417c41c1899202040c787f5009e1234279845680ff070c02680810c721dbc03f823f11fa458c7ac407f83860134017876f0c72020482b81c1047645cc026807f0e95102e2e98a0287fb44c4281926887e303bc0b486c326b50f9e2e085a887cb4bf4b05945509d61a9c220898325210c863db89b507ca0c82159c2b311010f964da86610cce4812037c60100de160c96b43e3907e22821eece3305ca33820b5c05f29e21d840b543d399920b4a0c8c1911142058a079c0f301ee062a194d5490651062e0c5832886e3152c2a3850b0a1a0dc21dece8f092e025407143b9801a005404143b5a462487c33291d2872b07bc329417da06205f4887438f88aa04f443a434f869e123401c437da21e44b4332913486cf12f401c435986ce0d648e743678cda198c911436589524eba1acc66123ad0d4e332866d24610c162a384d71396007215bc03f00c6500415b83d501060c1400e87130ff90ade22985a1056d0d2e47f95608203070c38d878503321fba07fc0ff0202314a133c67904ce41bc134908884cf099c135916880e701cc01c41dd8562077434443478c120dcc31743418b4a4bea027c48b009e00e219cc10720fa129483f4331ac2e00e2196c431007108c631282308657133c2884039865600e470943298d6a058a192c37d1a610ac61c283830c35041615885eb0c5e041437142f597ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd40e082df081605860268639067205ca0abc02f0b06027c11d815726e6083c16a81610d9a146428b416183221c8c1a74157814200bc3898583013e08ec070818f0322055c0b085b705764b3c0fc82b9128616b42d08e9b0bea1b442a4854b066a1aa20b0c02f01c2064402687130c720ce40b0840b02e70eacb21416181c2013431c83390769057e97c86cd0a2d02860178583013e08ec2dc88f90992038406f80d9031e06449fd815702320e5c1cd801d06da151c24a894305820b62016c163005e0ce4026802d01b6063c0c8821b0ada1fcc04781e700d6036c495402d809a058c01783cb0c72027c11d833902c20354070808100ee1c341078437115e312c1dd81070002500402e802d10f604441bb925b01420be492341118c7205bc050823d244d04362d883e10e990176086882c805b013401780e10e1a041c0408077041e027c11d80d5086e22bc1dd83cb0c720ce4016881500ba0e4c19f86cf02de268a02ec04d020e038406a809f05b637941bb805c820f06ec9fa834127e1017631c800115420e5402e8ec7104a1ccc0af8dce805b020404f823b01aa00bc0708437115e312c03b820f0776013431c80fb0b620444139824b000237941bb802d072a0d5c1b3810706ea0d620b0c1630796027c017823b067201340c7819102c203bc0b98cc900d60394264870d07c60f941f993f30e960f641c9962512bd0fce36885a5040e40ca1f2c1910d9e20f481943e38fe604749fd839707360b64a12881f105651444bc43d9809a18e41bb964287971c4c01743bb91c607cc1d443b591fa0eae1bb816f82de0f9a16ac02f086e035406d808100f622bc059838885830b0416a8989083619420b7c1cf02dd0d960c78191069e03bc34b433985460eaa083c10706ca0ce21d5c09f04750e462d1849686f30d9c6e7416f82de2c2c313868e86ef027c02683619bca075463c862507b238ca1acd08f24860cb446e434ba5a2238c0754345819e0f8a192d0e90302489a191c09f22810af61fb82bd084e101215ec3f703b2155c12594d90809065e0a183c722b210120a8c29f0f9e4cfa082c1cd03b5032e2038323020a065c0a88577039a032c609419781960af20a8c19702a21c920cbc407039a032c0cb88d90d31041608286090dc618bc44b85e286471c541e342ff8b664f8c9cf42fb8e32155a168cac90e1a155a159d03105ae477a156d1f723be0b1c8f24293872e4e52117c2ad229505760ae86f506ee186a07cc5e90cca03e20fdc5830bd907e69708b0e83eb2d641968b5483d708bc9b4832483c342c485982c72171071e84282c7210d06de95c8b07052d053e1448440826720fc0c840f986b21eec1b040bd85420f9205cd4010cfa03a203fc0b9009a322c04f822d1d9a03e403f837f1aa501fe01782db017a1e843c887930abe4b2c3bc92810e664ca403f86871c5a15b410784f9068a354a07cc02f05b63b843f983850f42157c0e98c128173027c14f823a813f1c64017409ba0760392044d11d242a140c916407f89721324159405792d25352017c1c303a200bc05c808900ae071c26e81c3009a0b6c04d88ff080e1dbc1fa807f104a00e4399867706ce1c8204dc02f01720224256843b0722015c207809b0c56148204dc057017200bc044843b095a071c2af8391081e137416d9597104614843e1834b00fe0cb404d85710d6e0934266849912dd026e0e7809f0dee1cea044c40d00af013411981c303a201340e1876f080e032c01780b9038e157c1e486e9104a1dc402b84ad0112521c0f582ff129e1c3c27b8a1d0b1d022601780b900ae12b420380cb0f9e0c8c2ca4057809a070c3b781c70abe0f2437488250ee218e47f48407005e02e418182db00ae1f3c2b082d108020f5c9c184190135015e02681c30ede071c2af83c90dd220943b88407019600bc05c830309ba0a7c440948703ea03e40f583cd05fe022445a83f32922015c17d863d139a4d6a07cc407019603e4149869281f300bc1eb804d03861dbc0e3855f07921ba44128771080e22040fa88230f86032c05c8303129e050c044833b01f6044c34394c501f200140a740f98b961af435640b9817204cc07c82910d2503e609981b70efe06dc0998197017200bc02682a30ed21e7407c81e106f21c7c395870a83c30de42ec41b7809a04cc0cb81c70abe0b6c20381970386032c2e087550f41065e0e181fb080d057e1b382b2826702e40a180b9009a070c1c881c7005e07441dd8407036e13740e181cf02be1da41bc86ff0e1645ac209809906ce0cb440b40b9838601343e784070196078417f403187560f24126813307e606542ae8301129e520c4b787d30e5a1bb40fc881d292200c43ba81970f06190c05c43ab8de2333c27143018ed61dc493e88251c32520c27142ff880e0a4c3d5869b0d3a172468f882483c3013411981c7009a070c3b781d105b61f3c12684070abe0f2437488250ee21f4c4408031032a1b4c1f9881d0f061dd40f481f92922190432181e10173167c17f830101710e46026823285f752443228390856700e433b41c7805e01340e3800505661f3c20384311fe600bc77082fa8723142430381cd0b1d0bee20380cb03b60fdc0e685568567071c017804d05f63fcc22589290849071e0e181d10566071c20380cb005e070c02683911fe61b7436f837902bd) (ReplayFast.packedGroup 6 0x5f481481792219047e14880190ada042c93b93fb014e02b414783a707460304423816305460394047819d01a64404249811f026a1c4c09041358032243a08fc65703d605dc8eb410b85460064148856d01ca023c0608397039221dc08594a9026a047c0f580d7121d042e0e480c3072e21dc00c94d906aa042c0ad80ad027203ac264867d011504d61ef80190ada023ca548163023e035c48781218c7206140ab9034823f058c00c811f01d606a40c1411f819e223441640fb897e07dc30840e596a60a42070c235244d037e92d9247058a494206dc229046a450a06cc4530b42006415b93f081ab006407540d18fde101a04fd24724ca0b1c928409b938247ba04bc397288d021681f920f05ae485203fd23f20a20b5c925406f85664792026c59912b1012e38c8006803b0f240eb40079bbe38bc02583eb1cba15b477180071dc21c4c03f82c11cbe357c2b187a107020dcc0b188b11b49001e00384c91cba15b4771801911321c4c31c807f058200748f0404b8e1a3982003c06f009618ec2c3853f000e0134560407f85da3262025c04b00df4cec00c8c1503a60a840b1404b9cba15b477180191132012c7178367065a477438982ed0c721354921404b994638e4176862706ce47cc3898638804b4fec1cb856d035e161c4a0869f051d00761968e528033009400e80190672012c026c1d31829012e00e809f004a377a017c2f503a6076457b4025803205d419c809f005e00942b68224804b0f2c025804d004a01760f38e350c4e327a012c02f0b06166c06f8025035e49d407084c9009a0f2c31c801902ea017493286cd047e22fc97c81f880bb012c01785830b36132401c404b813e378c1e58005005e160c00c8339009a0b6c02e880d01be49d4734806f18720eb41f4804a80df0fac0e0804a80bb006419c809f0379015e9618638805b15b47904025803205d419c809f0449007600c801d0796074c09e802506ee00b40268638805b00640169057030a489a016c02f0a020ce406d882d1df644ca012c019003a074c00e8019013e0a2a010c1d31bc9007600e83390796306a00ec02506722bcc370802d00320ce402682db003a0f9c01086f307d6012c03f8563070a1e82025cd631e8e38ca010c33900423072016c0250672027c026802f01ea00b45fc8ba915da3794312856d1e4210e40929275079218e45f880df01b6372c5fe857d129a56ec5ee8bbb04261f22016c0f5004a00b4181804b00ae0ce4579405781ea0ce4026802f1dc210e41eb927507ce304c07d80df01b613342af959710461f0c27384e50d0e10bc19d9651069d012e19c8c1a805b03d4280801902ea0ce4026816d005a2fac1bd814107ce18e4890402d8a020ce400c817502da03d4026802f05b600b42b68ee124ea0f9c31c8c1301be036c2af8dcb131a06243d0402d877e2bac3e5870d15fd009600c8339013e07645f940218e1a00ba00ec339013e2fca00cc09f005e058c0168021003a006401284c901c2036411d87e90496012c02e806f26fa015a037c33127de0aea02ec02f0e260dda02bd44d27ba4fe4959404b80121144198804b0321009601784370032007404f804d0e2608ec1f08401004a015c06a80c5019216ec1b240578802039445780811896226c1af4025805e013406880db20760d94027818f032207cc31d851300de3e1200cc01d005e027c026940d003208ec200802501b61b3438987e92ac6063c0c8826507c218e41258043026a0ddc31d8fe90a860d8c0b04025813e006411d801d080200bc21b86cd2a76558c132805701ca1fa40c880251992012ca6a405781aa1a42012c04d005e1c4c31c84010d9a099407287e903220ccc664824b02420b5200cc01d005e027c02684c901c20364366823b08021c343f48019284a063cab182d910d21c4c1f0837711363fa41b1401d805e0ce404f804d05b615b44588057012e180c04d92c327f620b402e8399072e0edc1cd8119047618e48ce829f1992007438687e901ca021414184c92606151c24a93f30d9a07e436782d90d0a0ddc46083e7075a083410a802506fe06541f486d50b0216f491584170f1e1e4c93e81e90ece1bec37c82490c1e19ec2f3831b03ee094c3d7409b80ae3cda04bc057005e22c404b84c9069e013c79b85b901ca20b49d8811912e1025e017856d0336027c44c834f0662037c06c937d27f608ec1cc839707360e7c16c93c527ba004c2c183710855015e01780d501b6038403d807727f6017421b801d0736025a010c02d02c6015c03b80e101b60354017804d041e10dc04d8c4b04a2008204dc303012e22bc1d1839b2a86061c89c405782c600b401787f3031e0644948815902aa026c15c93b71032094408f804d009e110c2fa820b036605cc02b81f885730644026802f09924fe422180f502e607e204dc02f031e0564948809f01361324b0593f905720cc204dc09f0136013c15cc23b08021b34980409b831e05540c8811f02b24a44026809b29aa0ae4222409b809a026a16ac37703f10b0631384d48577499492882f720ad026e228867d01350ae62d092d72762026a0abc15706e6230210dd057248e0d1c93241f98e4602820f3c6250fad0706719943f1cd105ce19c804d0755055e6d48a151b2d028682b924705ae4942016c02f02c6013401687130142055c26480811232)) (q (ReplayFast.packedGroup 6 0xac04b800f005200fc0a1400f805619cc204809707ee101c148801904961ddc30d86f50d66003c17e8067011a014a033c2910d260fbc203801904aa0aac40e85e10c9100ae1fb8291005602ac3c2841103b6022403381cf0f7102263c28017259e08647a9821729621684004808909124c1422240898032005c1fe81348057070c3b7802a80cf005c20380192032462c04080388057005c00c81c30056086410b85a10e06002410382388057005c203801900cd007e00b84070032001433985570156007c01594e300cf1cfc80c80810f0200e48e29201045248ba015c01f000a19cc05580170032070ca448273084608e438185b6803f001433980ab03861dba00bc01f002e17d400c802b00ce0fe4011930d1f821ef4044810f0bea3f04b1f86b505f5022636689e880cf00ac00b8019284655741fd80672946036c93d808881b700640e185cd088e18d2044c0170bea087400480670e9601ac43d801f0032070c08786b5060d019e00b955d284600ac00c81c3079e0bc425b849f2acd00ae00f802b03ba1b3403380170522070c38d8005276e036c068810101120d740b6886f0185040620382ef0d65036e00f802b03ba00648e84067803e00ac0ee80190f0a4742015c0170bea00aca118fc10a5a19ca015c01f002e070c01480d10d9e1c6c0028557005621ec080402b8606030c1eb85ce80530664339401f81b6005c0f2801f00ce00ac01180c5005202043fa818f04a2087c008402981b6079400b801f00564edc062802300ce17d400c80290c1a052c2e8825f18960344037402b803e555c00b401f802e007c2fa879b0055007e00f89190053005c06d82130802008c2fa80190c1a4f6c3668f2d04ca097c068822e803f036c00f80230032070c04080e31e6e056200fc01701b607949db814b0426008c2fa80190c1a03f49ed85d104be03448a580292a7a007c28287c4805300640c380290a0a038a06dc0170bea16da065c2910b9217640a286c8812f0a440e187c0807f0fdc148803f039e1dfa01fc2910eaa0fdc203885100a5007e1258348802f032c38780cb002e025c46f801924f60fec00f80ab007e04841b787d101b60bea090c017012e237c065801924f60e8400f83d50d9e0cf436683fb228202ac0848291090201e496f851d0ef6195c203801906f9032e00b809711be032c09087f10ce5048600f8291003219cc3b481990f0a00140be40cb802e007c14881ed0371025e00f8183012e030c00f8bff012f062400f81410156060c00b80190a2a284c36780970196175409041898e1e050600f8183002e006433983c7010206243c281412295062600c825508120b3c06781b6830700640e183db016223d2090c16301b71e541134055880e006436483270c41007e00c801f00aa4742065c29100be4b7c19f836b0195015620382e5003e048400b93f50032070c02a80db22b6173495f863505d6185c642874281b7101c17280190cd645bc17580d70f5a1d0a02ac40705ca005c00c805504d219ac3a182212332035c3d64055880e0b9400c81c305d608843a1919f07f6173402a401f830604840c4870f046a005c9fa81c3003e02040c9953f01b5064e00b93f5080e197c11494252289007e203829105d6007a0c4c1c30c72005c9fa8019229604840e1818904461b3c8c8831f048a0f34b12841c8313005c9fa80192296088c8c641838242005c9fa801903860f443b7863915de060c3de86cf0d9a589493680db229646341a681a28307070c31c876f002e4fd40c1915b0442467a0c1c01923a905f63bd816d221905660cb871a8243005c9fa801901a2452c0e1876f0c72463411191d480ab1c0c95f88bb00a90406148816d0ef600640be910c8053101c14881c301421f043128052802f101c14880191256174c0c88a0311a2005c01482e502020bc405584df0e76058c05889348053101c1488019038611f409081630156046c0ac8520802f24ac00c819111a20cbc0248029002e26e40b9c40705ca04041fd81be82c31314037847b048208ac16b919682b3188c3e04157803203a2060c1c30d1203043594155803217cc1a14141a3a2088c8c4404780320104023413d816e0f0c0c982fd0f161ac474c835b105e083418a9281059e1cbc3cc8742818f031c8034125acb6592c9ab4113838e4242023c04701d5041608283f682170f5414c83872a16251a081c25512360b3a078c0dd0359039600c83d2818f05ec81f40c3857a050a060c6dd0c36040c327408b83a6304c35f81030d29012e02582910b0e15b4127882d24ee02b4053846f01e1012e148804b07ae4fec21c8113024a00b42108b53128204dc0b5806b01163e8c7bc892a8117012c21c81250226250400c8421026e05ac07484c9005a01b4770808a811b1ecc193404b82c6030407282910b0e15b40478019054604f4085808d25864fec4168ead072e031c061828f03e200f40a094d9009605546b181c11cae1b5c734415585ca08b20a0d4a9046e10540f5408d852215b4056808d0282033c06e81c92202223493b4141852202b404682a301ca15b404781412202526c49541418ada034c9a1413d8e1a0a4209ad1cd20520bdc8e94121a3a20614818411fa6760a42085c2910ada042c42393fb24ee047c06e80cf111a440208fc2910216058c2b6927727f6006408f80e9107e) (q (ReplayFast.packedGroup 6 0x198c873818728362fca013c08111c6070c06e80d70032009c082806b0d9e1b340e3808b23f647e4855907b23fa47fc30785c7010e00cc255867b1c6638d44d481fd0c4a42720e3d1df2492491c20a865f1bc5022e0358019082a022c1968e3307ba0bac1698c6f27b60a5a0e1c0810032036c1a581c1000a06fa0e0d215243a0b1490741bf80320d2c0db841503660414044806b247e496c6ee809b03730cb471941b7a3ca47bc16291de836706cc91f923b05c649120d9c1b324960b1c92c41b3858a0be492741afa2de0b148b241a381023b7a091c1a3099e061c0cb403182464264018964909a61fda091c0cb0102048c19b88650a8e1fda0d6c23527d9036697e823d2295000e06c8002809b01340014025804a000a0d4c3bb0005001e0038002805b00b400141a3ac8a000a0ccc6fd0005065e1d28002832b0ea4001419383f6000a05ec0bd000504e609c800282d705ac00141898712000a0c1c2a1000505f6406800282e71fcc0014137826e000a0b4c20f0005057621b800282b31f7c00141519132000a0a2c8550005050e74f800282833adc001413da86e000a09ad371000504ae9fd8002824b502400141218e82000a08dcb530005043e8808002821720b40014105a7e6000a080d373000503ee0e4800281e34d0c00140db8c76000a068c5830005032e2b48002818f161400140c38e12000a060c587000502ee38880028163132400140ab8b36000a04cc5990005025e2cb8002811b15b400140278006037403d808101ae00649d693f300d6009c8fc91eb20ee476c255870d0d9a0a34169887b080202ec15a40278006020403580190e32037403d80d7082a009c76f9565052e099c63840278006020403593f300321c6403d93ad0116009c3a5826718de0cb411a915e804f000c040806b27e6006438c807b275a01dc01389cf052e0e1c100860d0e1a1674214810b0be205dc91e91af24ae0d344ca408b803237b417582e518e633941c3842881130de46f1406b80b203f2034c65f1c65019e8ef83472061016607a84c280ab18541de405380d203a2018c0030ad224e2015c79f000500a6703800280431c34001401d80c64192008c4890661003e44880c68017224481f40058e32000e00e800300220f3c00283fb004600c40cd80b10016596a002c1bf038607440088005003a003c203820300560fdc78195d100420f1401481d70dda23643654029801e1bfc46c86ea8043000c14d400b85fe09fa002c003003a003c0ba829100161c3c0cb80050042574404580c080431c3c0078291038600842aa401f8bf2005e02992f280171c3c148800f02ea00140b6877b0006007400b84070032057400582550812447c886866d22360c2c754400b800a003c0ba800302ba0a440b6877b00321e148864003801e05d414880190052002c3c2801f00061da402a80050ef64432001c01f000614b403587f0803f002c3394003803a007c058800304b50156005800f02ea0a44339800502d9007e005801e80a7006403180588017002c00c80552282003c0ba829100a6038c4b2819080a700a4a4d8053001e000c02f825b1269015600e80b107ee00648a08029001e526c0e68053801e101c14880190e763aac34c403f80be038a005c70f0052195c3ca8227001d000e00e825707aa00640d08029001e05d400187850ce643cc3b491d08007006400e83d5083a003c0ba801300360a4400e83d500160da400181a104ae17140b48029003202a40e1829909864c344ce93c3007e005c20383ff0f2a406406b82af02e605ec88a403f803a00640e187fc80530544014801d803a00c61fb802b801e0734101401f84e2003a00ec011003200741fd87bc802300440a1401d8022050c0078291020a06fc00c83d115de08cc203870f0406007437f8ccf09ed007610180190386101c119870f07a22bbc00f86f1003a1bb200fc01903861dbc31c840704660b8438783d115de003c0ba8291060204ec8899377003e3b840188430803f101c170824d001e05d40e18125013209d43e983c10c25004614881db03a6003e2ab8017080e006401f81c3002218e4190876f001e007c068871b23aa00ac3bb8f450a6a023c11c402b87ae3b8408d916b082603c4968802a8023003c00c83db016207b434181ad01c6063c0088257046100fe0078019038600fc24d8e9507b602c432a86831fa216ac352403f803e005c203801903861dbc31c80d1240200e40409035048e4752015c0170032480481a834723c1007e007816307a2528400c870f038602ac31c876f002e195c3ca9233240a090c938400f801e007c06183f7080e070c01181e50e1e02ac191802b09c61844268829d097d00ae0e181d101561c3c0118407052200ac20f92a10b9100ae2b3801915de0edc055870f0046101c01587430c4a1f32015c407129e08ca00fc00f07ee101c14881c30bc61d3c1688567078e0fe40118731129e284c3a3400f803e155c1fb8291038600ac007870f01560feca4494a107360154029803f0aaa138c095861280a7005c20380190bb21c1c2119537064d00fe2038019007e1ecc02980fb062612fa029c407052200640e18e990afa20bc41a92810eba1e642e480cb0c6e04f4a8e403f807e014a02ac01700320154a9b8422807f101cad0803e80a703ec30883170d9500fe1548636801f) (ReplayFast.packedGroup 6 0xe630f8051004e03d405980392bea036e62c8010804f187c02880a9017a036407a86390236037401380d700be05ac01c951701b606c418281ff00d6530c36840db8152035c05e80270c3e006402880d902d6037407a80990166025c31c804d0326045c30a94ff0c6603ec4ce40d9812e006c07b94c7009902f607a80a9012e18e408d8005017a009c06b8163038a089205ec0f5015202cc0108f9b012e187c00c80510c72046c95e8055009a03cc05e84db0316036427685cd002103660c5870100221b340028021031e058c58e88911af221d4151802e817b03d4059861f00a200e428e95f50d9a0042059c61f00a218e408d84c308a6113c979803900da063c19440a981ea00642618343015201ac0d940a9808e4fba044d311087a238c21f85a10ec6013a03fc07f01124124162904c814700649f5833301d102761f381d306c1025616b9058811301fc17983192475021e3228b208007034400140498042195a022c66d0cd6499201cc0d101960caa019c03501a2000c01c937d003201149e2804925e6046c01982dd06a2016435c8151024a042c10d83610232039467984fd05de02062988d2a8073006401c4049808a00d4068800300324bcc2d5805900ee05340a9850d010e020406580490112038c3518e0b03420132044c6ef0e720254026404980321c9c06286ef12420132022c03501a2000c00c937d25e6168402c8209040a011402480e3070e0e34044408782a6053401a806d00620064043937d25e6168402c8209040a011407183870113040c1444087a5e6168402c843d0436020400280f500f5020600c8f2480f705bc1b040778062063a01cc10106960d3a01ac031002206440c787010cb216844bb93450b6d00c603b8081000614fc0688451004e00c401a81b302a204740ca403580ee00c4040802700060344228853f00f600149d681c1297206fa019c62d258500c600180c7006a021c018800502ed00c60438027010200c41378039006a18f400c808907da18f40198de28113006401a863d006209bc169808900f608240dd85a1085210042db4089804e020403b800301a2114401c85350366006405e40878072009c03b80810006034422885350032092c05e81b280733af401c4069abae073c1748b0a8073020401a803104de009c03b800301a2114401c8019000a18f42a281b7038201a41538ce305a608d42ce916e80d300640db80050cca378a01cc00301a200c4013807701021144060807b01ea1b3c035803901bd00d60188027000603440608035000a0204082807708a201ec07a86cf275a01ac06f80390112497201cc24b02de02a41ea884c806b009c03b80810006034422880c70032027440f80352a4a01a400c803104de000c0a08077006a5494149802701020344228825513a606ca01ac003018e207c0a08027000a03442a1808100f6006401c86c10496082401a40398006031c40f802701ea0014018826f00ee02040688451018201ec9f88001003211040888035811200d2018c0390032009c0738031018a01dc040800301a2114406385350a7e0504043809d000a289c1258176813b499c92e82e324a5021e01c80270d9e3af40a240398032009c0738031018a024c03b80810006034422880c70696050400280f5036601ac06f803902ee378c6f291fb0c460f7201cc0d101820064125838b02dd00ce1578039006a028c11a91f6806301dc04080030a7e06a401880c10032009c07380cd1896034422885450a8600cc011840110920c240a5826505960b0c0c680f50d9a04341568321055e0a040d6403380ee0204001853f035200c40608019004e039c0668c4b01a21144063854300664cfc07a808725fe1ea416482cd18b20abc1568415011200e44294087820e18e406f827702de0272019c00301a2092c00280f50102000c044802700ee034422880c700f600646f280870066059c01a408780320414035887b2aca037c75281d480671b442d28209006900c6002800301a2031c29f808100f601dc0d48de3028e09440cb8b831c66395c19683b0804f025c001c08100ee0064013803101ae4be49be80030e7d00c601380810032036c1a5803101ce4f8404380330642022e2a68e328067020400c8032810f0424013403180320204013807b00ee04249be8453006216840548069a7e21cfa019c059068500c622880b30311009e002807b0102009c09181c301ba52d400c803103464744125803300d655940454033855a03648fb4031838602040348087006610540184033806648944058669244d00c604081c301ba0064018880b25fa022e14b827718e100c60438069004e01ec0e182eb18e200c40d64087810201a401381c301ba01ec00c93ad00d600cc07a8edf082a3794ab2829703aa03848b9406980f60204013812303860374a5a80cb00d2037404080190066202c97e80bd061e0a5c1258c7880d310546f1402781ea02044718033000a009a019c01923a2485490782c7244a04140359229244e420403440278102238c00c8027055a00cc1219244806702044718019004e0ab420a81c301ba044c06b81e102ea021c0a480330116078c5f882430c95022e255809f2b1e06b2043c1b91bd900ce0408027010e238c00c82ad082a070c06e811301ae052447480330c72069408d81f4810f499c16392528067)))) (q (q (ReplayFast.packedGroup 6 0x6bc30680fd000a00ec10889cf0a9a004e2f28c6e802342c485982c52169003e8459085058a421a006c01923ee0be48ef40098006006405580d10171000e00980cb001e02c400c800d0012016ca0f800301a2133c9bd898306dd002600680111d7a006440580090cb60044058802500190046006800901620064013803102c60044019809e802302c400b81050021005e006803101ae004c058801900c21b3c041847909f50046009800d002e00440188163012e035c00c82d30042001436784fb016609f200bc097099e27240af4011801a035c00480190242007c20181a710f64292006c009001e02c400c80e3001a004400b806f004e013200bc013001e02c400c801700b61bbc2d58963008500460068009003200442e885d70cb500460588072801b003c00c80e30162041405f8075001a02c40828010802702c401a8105002602c40358034807b06048754013806a00fc0588013087a00240078049009a00c40b1804d007a48a432f9226807b0604028865f044e00f4875405182f60c94899803d807a03bc09c931e809b028432f8094809302c4009843d003201bc01891d102c600c400c817b0302443c867805f007a4d5c016931e807f003c00c810908ea038a01ac03500a2002400c800d0cb500d602880b1002610f400480190022027c01a81630067196c00f8005002b03d403b40138042207c2d08009001e02c400c8027002e004c32d85d3139e03d400a80a100620ee40b1813904ee545c585953d01fe43a200ac05d0011004e988865a8013004c00480b1002a009602084410042207a00ac015001202c4007801901c6004c97e80bf2065007e15187db0cad004e05880090026007c15181050065007e0248008802b0024058810480270024006c00f0162007a004c0b100ae4bf40068065000a006400b808702c6002400a82a31bc60764009804b261a13f459340138162003c02088e300262e0a00ac065001a005c043816301624bf4002800f003206f408d805504ee31e40e98bb28027042c08a80248013021c0b180b1000a003c004843f002613b408581bd0012005400c8137128200fa009c0b10012004c2208391010e058c00280d9012e013202bc00d002e0194002800f016200d4008816301ae019c019c0b1006a058c002800f00d201540de4017801e02c400b400d806617fc058937d00b216840328035001a01a421e87010882050c020805680d302c401a8163000a003c040809e801b02c4019937d00ca00d40b185ff0b4200140078de3001a10f400880d703b203ec0958b82801b02c49be8035028601a406580c10162035c0e280b302d60034220886480670064036803301ae4292033c0fb1bc604ac05a403380ca01b414f803302c601642d0800f016200640718067033a053c042406780ca1684058806700d301cc00840678b56003c00c80e312c6019403685a11c6602c402d8043087a019c0548e5680870344267804c806701642d08005001e02c400c8175006a00c402d844d01c600cc494817305120334220809300ce0e2c034804280db0194002800f016200640368175006a016c2268033125205cc03d8ceb04b22f1a03dc00f003200c407180b1006a016c2268033018a0982036c0590b420194002800f0162058c03680d700f60a8c06480c5010a10f428f81bc810b001400780b1043602060de92c300ed01ee06b8059000a003c0588ceb00f6086c0ec8b2702364b0c040407b81ae02c403ad2fd206501b600c82d31a1d019603285f5003201b406b82d3214a343a036c0650b4202c403680738e020642036c5f50be602c400c816080cb02c43068019001e273c2e980b100d6003c00c82771939003e04b8099001d010e0028de2801f003c70585ab0b46037403980b10086183400840439c1616ac04880b11242113c03682790d9a02c406e801926fa4062007c0dd016201d402190fd031e003c0b1404381ba010c0288075000a03d401080f300e602c400c806f0142034c31e806502ee1054042406581ba0064151807702c6063c03286b903de01ea069c0b101ba01cc0828095a4a6025492440c39bc602d60ec8b8280ef027408d8287037a188c258407580ea058c028804300e6037406980b10032086c008807727f24f7478e810f163a001413d8edd0186036a03bc07301ba00440b1850d001d01d6021807301ba004403a850d031d01d603980dd002202c49fc807680a302c4013404381620134028861f016201340cd807301ba00640218011016a40ec03a40b5800a066c0ce80dd02e201b40c78edc808702c402683b3033e066c0d0807301ba0064367819109ea010c0d5812f0a3202d446a93db02c101d603a806700224df4a7440d9833a066c0de4073a1fe02c4968801901b2021c0b193930b46382c039809701c2226c17b817f1f9213c486f40e1816243fc00c80dd25fa0afa06dc11b013901ce06e80b121fe006406c808702c601cc82a40d9a726168c70585a127824bf496892f312ae0344267804d03360e741d782952075021e0588034805f021c5c34007800e00ba05eca29036a18e2059cefb0ff200f4201815b0f11006e00d80a7027102a619691a7054a4922033c06723ed015e0e5818a80ab046c02b40398302438a013c0f5257a02a430f801900a2025c0138055009a02f406c803909b602cc0c884ed01b5) (q (ReplayFast.packedGroup 5 0x3aa006c003001a00fc0bd921c801b000c896921d000600fc006905100720046004807d002e000c0088159023e4c7a008c00900fa01e400b800326b603440be83f10021003600b8163030a000c020911b00e2000c00c80e901d620fc006404182f200fe00b81628067031cafb402f88aa07340094027804e44443309114804f19943369136802700bc5c1400f802e058c0139389000a000c07a800f011a047c09a809d244e05ec0c2803b22663bec82b400f802e0014009816300324744913807706c20a8c0074013802e058c009800502f600ec205803302b20892019c013000604c43d3831101aa11fc03e931f006500ee0c08019064a433c20a836080630a8c32b4011802200aa013c0210cae009c01d811b0bde004c305848f0006006406a80e9015e0b34664818325fe0292013c0210cae0a8c018811b004d00ee0098159000a00640c1816302360892019c54d226643ec892906904da00ca01bc1a71a1d00d60948db9027630aa019cf0f258a00da007c16503b2077a006c17f030a4352004c005001a002402084410bb6261c01989370236000c04480cb01e200c40b18013001e00d4171809d24b500d604e9264801f003400480410882176c4c38033126e003c08d80030112032c078803102c6500404e92508067000c0068089019603c40048031004f058c00fc0050449004e0048ebd001900462679620801f002400688e300060402004c00d0006011c06a800f00124eb4027400f81964b42006c003003200340b4800f00fe03a406a80a301a21b34099851a801f000c00680190022033c013854d1c66004c0db800f01be19ac135809b0bde4c3c00282970382105463740138006055400640118006003400981090021005e00180190062098a006c00303660d3c0098019001a47bc85a9259019e4f8492e80270cc6022a006c003069e004c0068017019e007a00bd0b905f242c2009c0170025007e01380450115005e00b8003003e06cc03180312841004e009801f041a009600c873e803f005c084801f261e004c0018019036e00941109160804b000c00c81b7003e4c3c0098221035d007e00f8013041a02dc00180190be617bc0db82d3214a343c3329253058a492200fc013041a000c00c8592802f02dc00f40138006004c4bf8013002e0be4012937d2375009605b80130212007e0018156802f004c9be91a68027000c00c81b300fe06dc0188017234e4f6c2fa93b90c1a03f4002803b139e153413b8012802f005c001807f006200640db81b3058a46ac9ed85f52772183407e80050076273c2a682670025005e001807f006200640db81b3247e46d49ed85f52772) (ReplayFast.packedGroup 4 0x5c0b18007001a002403c80130006006400a808d02363c8404784830002042c77d802123a205ec88740218cda0082000c0f500060064067935300020c8464e81f71ac5005600980170449001e0068019000e479c92a8665002a002403c8013002e058c0de808d02363c840478d6322ce0c740fb81d318f10056006800724aa00648f386650026005c17d80bb002a008c1c7802f22523bec09e401582da00d48944007800a001c00a8027011a046c0478024804f005c0b18013000600640de83212ada1cfa00ac01702c6002403c8013005a0892003c015000a005c0b1800900f2085ca7780330026001c13d92730a0644dc77d90ed030248c200ac01529d617fc002801702c6004c0b682b1000d005601180270012005c0b180130032000c19081bd011a01e4790811b011e005411c40278046003400c91f70026005c0b18007001201e400c80311df6009c0de808d1e42358c1c1911f246204fc07c4027804e05ec1a94031802e058c0098031037a0d4c332803c8063023405e401d8006006400e8052804330640e98de28027012c018803f002e058c01b82a3002607640108005003205dc17291fa8027012c0108031007e001401b82a30032004c8fd82e716ad00fe00b8163000a030a01bc2a3006d00c601080308073000c00c80e9068a))) (q (ReplayFast.packedGroup 3 0x4c0f88a2900ee00ec913400d8002000c004800b011a04d400e801901d6039c085807d02fa031c0a0800f103e049c22284828017001400a40018002005c0b1800b002e058c0c2817b0072401a005c03900150006002801702c6004c0008225000f046c2214001802e058c00480010006057423f8013044a02340be8135018e1b3c3668145003604b418689450c3a0e6c12e82850051000607a8007002e058c00980050002002403c92d70b5616849db8003003218cc19081bd011a046c7908422800f005c0b1800301a205f4009801e8003002400b8003000204040b4848302c60664015916300224b840764001800a) (q (ReplayFast.packedGroup 1 0xc005808d026a0074004800f009d00260008003001600240be80c7103e0034056808d026a00740088445001e120a008c00900f2002c00680a70236) (ReplayFast.packedGroup 0 0x5c0b18001000e002a000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34816 : (runProg 6 (evenMask 217) (s34816,get4 s34816 0) p34816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h72 h80 h84 h92 h102 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s34816 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z6757 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z927,(R Z4694 u120 120),Z7673,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R Z5749 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4146,(R (R (R Z6985 u44 44) u92 92) u108 108),(R u72 Z185 72)⟩,⟨Z1128,Z4985,Z1128,Z1128⟩,⟨Z1863,(R (R Z5465 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2933 113),(R Z5858 u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,Z4328,Z7317,Z472⟩,⟨(R u29 Z1267 29),Z5088,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,(R Z5554 u102 102),Z2189,Z2189⟩,⟨(R u128 Z3244 128),Z6164,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4520 u102 102),(R Z7567 u92 92),(R u16 Z577 16)⟩,⟨Z1425,(R (R Z5167 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2398 45),Z5658,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3585,Z6475,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z6811 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),Z4907,(R Z7707 u92 92),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5293,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2737,(R Z5779 u120 120),Z2737,Z2737⟩⟩,⟨⟨(R Z268 u8 8),Z4186,Z7089,(R Z268 u8 8)⟩,⟨Z1149,Z5005,Z1149,Z1149⟩,⟨Z1931,(R (R Z5487 u39 39) u103 103),Z1931,Z1931⟩,⟨(R u124 Z2988 124),Z5990,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,Z4364,(R Z7348 u92 92),Z500⟩,⟨Z1323,(R (R Z5107 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2241,Z5575,Z2241,Z2241⟩,⟨Z3319,(R Z6360 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4559 u39 39) u103 103),(R Z7584 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5189 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z5679 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R Z6516 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R Z6833 u92 92),(R u65 Z65 65)⟩,⟨(R u20 Z1006 20),Z4927,Z7742,(R u20 Z1006 20)⟩,⟨(R Z1761 u102 102),(R Z5422 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2791,(R Z5801 u102 102),Z2791,Z2791⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4220 u102 102),Z7206,(R (R Z325 u8 8) u39 39)⟩,⟨Z1183,(R (R Z5030 u39 39) u103 103),Z1183,Z1183⟩,⟨Z2047,(R Z5512 u102 102),Z2047,Z2047⟩,⟨(R u124 Z3034 124),Z6054,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z522,Z4422,Z7495,Z522⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z5602,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3376,Z6404,Z3376,Z3376⟩⟩,⟨⟨Z769,(R Z4615 u102 102),(R (R Z7615 u44 44) u108 108),Z769⟩,⟨(R u29 Z1505 29),Z5228,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z5701,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z6554,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,Z6874,(R u65 Z117 65)⟩,⟨Z1091,(R Z4962 u120 120),Z7804,Z1091⟩,⟨Z1824,(R Z5445 u102 102),Z1824,Z1824⟩,⟨Z2846,(R (R Z5827 u39 39) u103 103),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z398 72),Z4247,Z7261,(R u72 Z398 72)⟩,⟨Z1205,(R Z5053 u120 120),Z1205,Z1205⟩,⟨Z2156,(R Z5533 u102 102),Z2156,Z2156⟩,⟨Z3158,Z6090,Z3158,Z3158⟩⟩,⟨⟨Z555,Z4471,(R (R Z7524 u44 44) u108 108),Z555⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨(R u45 Z2336 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3472,Z6436,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z4636 u39 39) u103 103) u120 120),Z7647,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1552,(R (R Z5250 u39 39) u103 103),Z1552,Z1552⟩,⟨Z2575,(R (R Z5727 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3762,Z6616,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z6774,(R u65 Z19 65)⟩,⟨(R Z933 u84 84),Z4705,Z7683,(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),(R Z5279 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2662 124),(R (R Z5757 u102 102) u120 120),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4158 u39 39) u103 103),Z7004,(R u1 Z206 1)⟩,⟨Z1134,Z4990,Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z5472,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2952,Z5868,Z2952,Z2952⟩⟩,⟨⟨Z481,(R Z4336 u102 102),Z7323,Z481⟩,⟨(R u93 Z1292 93),(R Z5093 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),(R (R Z5559 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3293 128),(R (R Z6206 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4527,(R (R Z7571 u44 44) u108 108),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1469 29),Z5173,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3595,(R Z6494 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z6818 u92 92),(R u1 Z36 1)⟩,⟨(R u20 Z994 20),Z4911,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2752,(R Z5785 u120 120),Z2752,Z2752⟩⟩,⟨⟨(R u72 Z276 72),Z4198,Z7110,(R u72 Z276 72)⟩,⟨Z1160,Z5011,Z1160,Z1160⟩,⟨Z1940,Z5493,Z1940,Z1940⟩,⟨Z2997,(R (R Z6001 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z504,Z4374,Z7364,Z504⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨(R u45 Z2302 45),Z5580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3326,(R (R Z6373 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z714,(R (R (R Z4589 u39 39) u102 102) u103 103),Z7597,Z714⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3647,Z6534,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R (R Z6841 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z1011 20),Z4932,(R (R Z7750 u44 44) u108 108),(R u20 Z1011 20)⟩,⟨(R Z1788 u39 39),(R Z5427 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2805,(R (R Z5807 u102 102) u120 120),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z332 72),Z4227,Z7218,(R u72 Z332 72)⟩,⟨Z1191,(R (R Z5035 u39 39) u103 103),Z1191,Z1191⟩,⟨(R u72 Z2074 72),Z5520,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3051,Z6064,Z3051,Z3051⟩⟩,⟨⟨Z539,(R Z4435 u102 102),Z7503,Z539⟩,⟨Z1364,Z5131,Z1364,Z1364⟩,⟨(R u109 Z2323 109),Z5607,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3403,Z6412,Z3403,Z3403⟩⟩,⟨⟨(R Z774 u80 80),(R Z4620 u102 102),Z7628,(R Z774 u80 80)⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R (R Z5709 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,(R (R Z6574 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R (R Z6925 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1108,Z4968,(R (R Z7821 u44 44) u108 108),Z1108⟩,⟨Z1831,Z5449,Z1831,Z1831⟩,⟨Z2853,(R (R (R Z5833 u39 39) u103 103) u120 120),Z2853,Z2853⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4251,(R (R Z7273 u44 44) u108 108),(R (R u72 Z404 72) u80 80)⟩,⟨(R u20 Z1212 20),Z5060,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2161,Z5537,Z2161,Z2161⟩,⟨(R Z3182 u64 64),Z6124,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4483 u39 39) u103 103),Z7534,Z559⟩,⟨(R Z1408 u92 92),Z5152,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2356 109),(R Z5634 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3521,Z6454,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4644 u39 39) u103 103),Z7655,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5254 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),Z5732,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3767,(R (R Z6634 u44 44) u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,Z6797,(R u65 Z23 65)⟩,⟨Z962,(R Z4715 u120 120),(R Z7691 u92 92),Z962⟩,⟨(R u16 Z1612 16),(R Z5284 u102 102),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2705,(R (R Z5763 u39 39) u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),Z4166,(R (R Z7016 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨(R u45 Z1880 45),(R (R Z5477 u102 102) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2975 124),Z5958,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,Z4343,Z7337,Z489⟩,⟨Z1307,(R Z5098 u120 120),Z1307,Z1307⟩,⟨Z2232,(R (R Z5564 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u128 Z3300 128),Z6224,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4536,Z7575,(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1475 29),Z5178,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u16 Z2444 16),(R Z5668 u120 120),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3615,(R Z6502 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R (R Z6822 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z998 20),Z4916,(R Z7719 u92 92),(R u20 Z998 20)⟩,⟨Z1723,(R Z5303 u120 120),Z1723,Z1723⟩,⟨Z2778,(R (R (R Z5791 u39 39) u102 102) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z287 72),Z4203,(R (R Z7130 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1170,Z5020,Z1170,Z1170⟩,⟨Z1947,Z5498,Z1947,Z1947⟩,⟨Z3018,Z6008,Z3018,Z3018⟩⟩,⟨⟨Z508,(R Z4386 u102 102),(R (R Z7377 u44 44) u108 108),Z508⟩,⟨Z1343,(R Z5118 u102 102),Z1343,Z1343⟩,⟨(R u45 Z2309 45),Z5587,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3334,Z6378,Z3334,Z3334⟩⟩,⟨⟨(R Z720 u80 80),(R Z4595 u102 102),Z7602,(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5217,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z5688,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3668,Z6540,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4079,(R (R Z6856 u44 44) u108 108),Z88⟩,⟨(R u29 Z1057 29),Z4952,(R (R Z7777 u44 44) u108 108),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),(R (R Z5435 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5816 u102 102),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z382 72),Z4234,Z7234,(R u72 Z382 72)⟩,⟨Z1196,Z5041,Z1196,Z1196⟩,⟨(R u109 Z2115 109),(R (R Z5524 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6072,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z544,Z4443,Z7508,Z544⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨(R u109 Z2328 109),Z5616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,Z6420,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4626 u39 39) u103 103),(R (R (R Z7636 u44 44) u92 92) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1529 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R Z5718 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,Z6582,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4118,(R (R Z6952 u44 44) u108 108),Z141⟩,⟨Z1117,Z4973,Z7833,Z1117⟩,⟨Z1847,(R (R Z5456 u39 39) u103 103),Z1847,Z1847⟩,⟨(R Z2862 u64 64),Z5841,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,Z7307,(R u65 Z440 65)⟩,⟨Z1229,(R Z5064 u102 102),Z1229,Z1229⟩,⟨Z2180,(R (R Z5543 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3209,Z6132,Z3209,Z3209⟩⟩,⟨⟨Z563,Z4495,(R (R Z7546 u44 44) u108 108),Z563⟩,⟨Z1412,(R (R (R Z5157 u39 39) u102 102) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2362 109),Z5645,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3531,Z6462,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4648 u39 39) u103 103),Z7661,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5259 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z5737,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3793,(R (R Z6648 u44 44) u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,Z6806,(R u65 Z27 65)⟩,⟨(R Z984 u84 84),Z4731,(R Z7701 u92 92),(R Z984 u84 84)⟩,⟨(R u128 Z1641 128),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2719 113),Z5769,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,(R Z4175 u120 120),Z7082,Z247⟩,⟨Z1145,Z5001,Z1145,Z1145⟩,⟨Z1925,(R (R Z5482 u39 39) u103 103),Z1925,Z1925⟩,⟨(R u124 Z2984 124),Z5982,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z496,(R Z4354 u120 120),(R Z7344 u92 92),Z496⟩,⟨Z1315,Z5103,Z1315,Z1315⟩,⟨(R Z2237 u108 108),(R Z5568 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6268 u44 44) u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4547,(R Z7580 u92 92),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5183 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u128 Z2475 128),(R Z5674 u102 102),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3620,(R (R (R Z6508 u44 44) u92 92) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z61,(R (R Z3942 u39 39) u103 103),Z6827,Z61⟩,⟨(R u20 Z1002 20),Z4923,Z7733,(R u20 Z1002 20)⟩,⟨Z1736,(R Z5309 u120 120),Z1736,Z1736⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z5796 u102 102),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z314,Z4210,(R (R Z7152 u44 44) u108 108),Z314⟩,⟨Z1175,(R (R Z5025 u102 102) u120 120),Z1175,Z1175⟩,⟨Z2030,(R Z5505 u120 120),Z2030,Z2030⟩,⟨(R u124 Z3029 124),Z6034,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z512,Z4403,Z7489,Z512⟩,⟨(R Z1354 u92 92),Z5122,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z5597,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z6386,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4606 u102 102) u120 120),Z7608,(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R Z5694 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3677,Z6546,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4088 u102 102),(R (R Z6865 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R Z4958 u39 39) u103 103),(R (R Z7797 u44 44) u108 108),(R u93 Z1077 93)⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5822 u39 39) u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4238 u120 120),(R Z7243 u92 92),(R u72 Z389 72)⟩,⟨Z1200,(R Z5047 u120 120),Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R Z5528 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z548,(R Z4455 u120 120),(R Z7516 u92 92),Z548⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R u45 Z2332 45),(R (R Z5621 u102 102) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z6428,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4631 u39 39) u103 103),(R Z7641 u92 92),(R u16 Z789 16)⟩,⟨(R u93 Z1533 93),Z5245,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z5723 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,Z6606,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4134,Z6974,(R u72 Z174 72)⟩,⟨Z1121,Z4978,Z1121,Z1121⟩,⟨Z1854,(R Z5460 u120 120),Z1854,Z1854⟩,⟨Z2893,(R Z5849 u120 120),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4323,Z7311,Z455⟩,⟨(R (R Z1249 u84 84) u120 120),Z5068,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),Z5549,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3234 u64 64),Z6148,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4510,(R (R Z7550 u44 44) u108 108),(R u16 Z570 16)⟩,⟨(R u20 Z1418 20),(R (R Z5161 u102 102) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2385 45),Z5653,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3564,Z6470,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z896 20),Z4671,(R (R Z7668 u44 44) u108 108),(R u20 Z896 20)⟩,⟨(R u93 Z1580 93),(R Z5264 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z5742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3810,Z6673,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3824,Z6760,(R u1 Z12 1)⟩,⟨(R Z930 u84 84),(R Z4696 u120 120),Z7674,(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),Z5272,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,Z5752,Z2628,Z2628⟩⟩,⟨⟨(R Z191 u84 84),Z4147,(R Z6987 u92 92),(R Z191 u84 84)⟩,⟨Z1131,Z4986,Z1131,Z1131⟩,⟨(R Z1865 u108 108),Z5468,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2934 113),Z5862,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R Z4333 u102 102),Z7318,Z475⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z5555 u102 102) u120 120),Z2209,Z2209⟩,⟨(R u128 Z3246 128),Z6180,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z579,(R (R Z4522 u39 39) u103 103),Z7568,Z579⟩,⟨(R u20 Z1427 20),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2409 109),(R Z5659 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z6476,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z6812,(R u65 Z32 65)⟩,⟨(R u20 Z991 20),Z4908,(R Z7708 u92 92),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5294 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2748,Z5781,Z2748,Z2748⟩⟩,⟨⟨(R Z269 u8 8),Z4187,Z7099,(R Z269 u8 8)⟩,⟨Z1154,Z5006,Z1154,Z1154⟩,⟨Z1934,Z5488,Z1934,Z1934⟩,⟨Z2990,Z5992,Z2990,Z2990⟩⟩,⟨⟨Z501,Z4366,(R Z7349 u92 92),Z501⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z5576,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z6362,Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R Z4560 u39 39) u103 103),(R Z7585 u92 92),Z671⟩,⟨(R u93 Z1490 93),Z5192,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,(R Z6518 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R Z6834 u92 92),(R u65 Z66 65)⟩,⟨(R u20 Z1007 20),(R Z4928 u102 102),Z7743,(R u20 Z1007 20)⟩,⟨Z1762,(R (R Z5423 u39 39) u103 103),Z1762,Z1762⟩,⟨Z2794,(R (R Z5803 u102 102) u120 120),Z2794,Z2794⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4222 u39 39) u103 103),(R (R Z7208 u44 44) u108 108),(R u72 Z328 72)⟩,⟨Z1186,(R (R Z5031 u39 39) u103 103),Z1186,Z1186⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5513 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3035 124),Z6056,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z528,Z4426,Z7496,Z528⟩,⟨(R Z1359 u92 92),Z5128,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R Z6406 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z771 u80 80),(R Z4616 u102 102),(R (R Z7616 u44 44) u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),(R Z5703 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z6556,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R Z6906 u92 92),(R u65 Z118 65)⟩,⟨Z1095,Z4964,Z7808,Z1095⟩,⟨Z1825,(R (R Z5446 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2847,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2847,Z2847⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4248,(R (R Z7265 u44 44) u108 108),(R (R u72 Z400 72) u80 80)⟩,⟨(R u20 Z1206 20),Z5056,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2157 u44 44),(R (R Z5534 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3179 u64 64),Z6114,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z556,(R Z4478 u102 102),Z7525,Z556⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u45 Z2337 45),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z6444,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4641 u39 39) u103 103),Z7648,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,(R (R Z6630 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z6775,(R u65 Z20 65)⟩,⟨Z934,Z4706,(R Z7688 u92 92),Z934⟩,⟨(R u93 Z1595 93),(R Z5280 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2668 124),(R Z5759 u102 102),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4159 u39 39) u103 103),(R (R Z7009 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1136,Z4991,Z1136,Z1136⟩,⟨(R Z1869 u108 108),(R (R (R Z5473 u39 39) u102 102) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2963,(R Z5871 u120 120),Z2963,Z2963⟩⟩,⟨⟨Z483,(R (R Z4338 u39 39) u103 103),(R (R Z7325 u44 44) u108 108),Z483⟩,⟨(R u93 Z1293 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R (R Z5560 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u128 Z3294 128),(R (R Z6208 u44 44) u108 108),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4528,Z7572,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z5174 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),Z5665,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3596,(R Z6496 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z6819,(R u1 Z37 1)⟩,⟨(R u20 Z995 20),(R Z4912 u102 102),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5299 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,Z5788,Z2754,Z2754⟩⟩,⟨⟨Z281,Z4199,(R (R Z7111 u44 44) u108 108),Z281⟩,⟨Z1161,(R (R Z5013 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨Z2999,(R (R Z6002 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z505,Z4378,Z7366,Z505⟩,⟨Z1332,Z5114,Z1332,Z1332⟩,⟨(R u45 Z2303 45),(R Z5582 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,(R (R Z6374 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z715,(R (R (R Z4590 u39 39) u102 102) u103 103),(R (R Z7598 u44 44) u108 108),Z715⟩,⟨(R u93 Z1494 93),(R Z5213 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,Z6535,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,Z6848,(R u65 Z70 65)⟩,⟨Z1042,(R Z4933 u120 120),(R (R Z7769 u44 44) u108 108),Z1042⟩,⟨Z1800,Z5429,Z1800,Z1800⟩,⟨(R Z2810 u39 39),(R Z5809 u102 102),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z334 72),Z4228,(R (R Z7220 u44 44) u108 108),(R u72 Z334 72)⟩,⟨Z1193,Z5036,Z1193,Z1193⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5521,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6066,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z541,(R (R Z4438 u39 39) u103 103),(R (R Z7505 u44 44) u108 108),Z541⟩,⟨Z1368,Z5132,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z6414,Z3413,Z3413⟩⟩,⟨⟨Z776,(R (R Z4622 u39 39) u103 103),(R Z7633 u92 92),Z776⟩,⟨(R u29 Z1510 29),Z5234,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z5712,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,(R (R Z6576 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4106 u120 120),Z6946,(R u65 Z128 65)⟩,⟨Z1111,(R Z4970 u102 102),(R (R Z7823 u44 44) u108 108),Z1111⟩,⟨Z1834,Z5452,Z1834,Z1834⟩,⟨Z2856,(R (R (R Z5834 u39 39) u103 103) u120 120),Z2856,Z2856⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4252,(R (R Z7274 u44 44) u108 108),(R (R u72 Z405 72) u80 80)⟩,⟨(R u20 Z1214 20),Z5061,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2170,(R Z5538 u120 120),Z2170,Z2170⟩,⟨Z3183,(R Z6126 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z560,(R (R Z4484 u39 39) u103 103),Z7535,Z560⟩,⟨(R Z1409 u92 92),(R Z5153 u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2358 109),Z5638,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3527,Z6456,Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4645 u39 39) u103 103),Z7656,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5256,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z5733,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3769,(R (R Z6636 u44 44) u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R (R Z6799 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z979,(R Z4716 u120 120),(R Z7692 u92 92),Z979⟩,⟨(R u16 Z1618 16),(R (R Z5285 u39 39) u103 103),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2708 113),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R (R Z7017 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1142,Z4997,Z1142,Z1142⟩,⟨(R Z1894 u39 39),(R Z5479 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2976 124),Z5974,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z491,Z4346,Z7338,Z491⟩,⟨Z1309,Z5100,Z1309,Z1309⟩,⟨Z2233,(R (R Z5565 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6246,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4538 u120 120),Z7576,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5179 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u16 Z2450 16),Z5670,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3617,(R Z6504 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z6823,(R u1 Z42 1)⟩,⟨(R u20 Z999 20),(R Z4917 u120 120),(R Z7723 u92 92),(R u20 Z999 20)⟩,⟨Z1729,Z5305,Z1729,Z1729⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R (R Z5792 u39 39) u102 102) u103 103) u120 120),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z290,Z4204,(R (R Z7138 u44 44) u108 108),Z290⟩,⟨Z1171,(R (R (R Z5021 u39 39) u102 102) u103 103),Z1171,Z1171⟩,⟨Z1948,(R Z5499 u120 120),Z1948,Z1948⟩,⟨Z3019,Z6010,Z3019,Z3019⟩⟩,⟨⟨Z509,(R (R Z4390 u39 39) u103 103),(R (R Z7378 u44 44) u108 108),Z509⟩,⟨Z1350,(R (R Z5119 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z5588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,Z6381,Z3335,Z3335⟩⟩,⟨⟨(R Z721 u80 80),(R Z4596 u102 102),Z7603,(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5218 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z5689 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,(R (R Z6541 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,Z6857,(R u1 Z92 1)⟩,⟨Z1065,Z4954,(R (R Z7778 u44 44) u108 108),Z1065⟩,⟨(R Z1814 u103 103),Z5436,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2835 u120 120),(R (R Z5817 u39 39) u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4235,(R Z7239 u92 92),(R u72 Z383 72)⟩,⟨Z1197,(R Z5043 u120 120),Z1197,Z1197⟩,⟨(R u109 Z2116 109),Z5525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6074 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z545,Z4450,Z7510,Z545⟩,⟨Z1375,Z5138,Z1375,Z1375⟩,⟨Z2329,(R (R (R Z5617 u39 39) u102 102) u103 103),Z2329,Z2329⟩,⟨Z3454,(R (R Z6422 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4627 u39 39) u103 103),(R Z7637 u92 92),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),Z5241,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z5719 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3738,Z6584,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4122,(R (R Z6964 u44 44) u108 108),(R u20 Z161 20)⟩,⟨Z1118,Z4974,Z7838,Z1118⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R Z2864 u64 64),Z5845,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,Z7308,(R u65 Z441 65)⟩,⟨(R u72 Z1230 72),(R (R Z5065 u39 39) u103 103),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2182,Z5544,Z2182,Z2182⟩,⟨Z3211,Z6136,Z3211,Z3211⟩⟩,⟨⟨Z564,(R Z4498 u120 120),(R (R Z7547 u44 44) u108 108),Z564⟩,⟨Z1414,(R Z5158 u102 102),Z1414,Z1414⟩,⟨(R u109 Z2365 109),Z5646,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3533,Z6464,Z3533,Z3533⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4655,Z7662,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z5738,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3794,Z6654,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R Z6807 u92 92),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4732,(R Z7702 u92 92),(R Z985 u84 84)⟩,⟨(R u128 Z1647 128),(R (R Z5290 u39 39) u103 103),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2720 113),(R Z5770 u120 120),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z255,(R Z4176 u120 120),Z7083,Z255⟩,⟨Z1146,Z5002,Z1146,Z1146⟩,⟨Z1927,(R (R Z5483 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u124 Z2985 124),Z5984,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z497,(R Z4355 u120 120),(R Z7345 u92 92),Z497⟩,⟨Z1316,Z5104,Z1316,Z1316⟩,⟨(R Z2238 u108 108),Z5571,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6350,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4548,(R (R (R Z7581 u44 44) u92 92) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5185,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z5675 u102 102),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3632,(R Z6510 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4050,(R Z6829 u92 92),(R u65 Z62 65)⟩,⟨(R u20 Z1003 20),Z4924,(R (R Z7734 u44 44) u108 108),(R u20 Z1003 20)⟩,⟨Z1753,Z5312,Z1753,Z1753⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z5797 u102 102),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z317,Z4211,(R (R Z7154 u44 44) u108 108),Z317⟩,⟨Z1179,(R Z5027 u102 102),Z1179,Z1179⟩,⟨Z2041,Z5508,Z2041,Z2041⟩,⟨(R u124 Z3031 124),Z6046,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z518,(R Z4406 u120 120),(R Z7490 u92 92),Z518⟩,⟨(R Z1355 u92 92),(R Z5123 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5599 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z6392,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4607 u102 102) u120 120),(R (R Z7612 u44 44) u108 108),(R u16 Z732 16)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z5697,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,Z6548,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4090 u39 39) u103 103),(R (R Z6866 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4959,(R (R Z7798 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨Z1819,Z5442,Z1819,Z1819⟩,⟨Z2841,(R (R Z5823 u39 39) u103 103),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z391 72),(R Z4239 u120 120),(R Z7244 u92 92),(R u72 Z391 72)⟩,⟨Z1201,Z5049,Z1201,Z1201⟩,⟨Z2133,Z5530,Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6084,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,Z4462,(R Z7517 u92 92),Z550⟩,⟨Z1386,Z5142,Z1386,Z1386⟩,⟨(R u45 Z2333 45),(R Z5623 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z6430,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4632 u39 39) u103 103),Z7643,(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),Z5246,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R Z5724 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z6608,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4136,(R (R Z6975 u44 44) u108 108),(R u72 Z178 72)⟩,⟨Z1122,Z4980,Z1122,Z1122⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨(R u49 Z2895 49),Z5852,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4325,(R (R Z7313 u44 44) u108 108),Z459⟩,⟨Z1254,(R Z5069 u120 120),Z1254,Z1254⟩,⟨(R Z2186 u108 108),(R (R (R Z5551 u39 39) u102 102) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3235 u64 64),Z6150,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4516,Z7552,(R u16 Z571 16)⟩,⟨Z1419,(R Z5163 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R Z5654 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,Z6472,Z3566,Z3566⟩⟩,⟨⟨Z900,(R Z4678 u120 120),(R (R Z7669 u44 44) u108 108),Z900⟩,⟨(R u93 Z1581 93),Z5266,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R Z5743 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3813,Z6676,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R Z6768 u92 92),(R u1 Z15 1)⟩,⟨(R Z931 u84 84),Z4702,Z7678,(R Z931 u84 84)⟩,⟨(R u93 Z1592 93),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u20 Z2647 20),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z194,Z4148,(R (R Z6994 u44 44) u108 108),Z194⟩,⟨Z1132,(R Z4987 u120 120),Z1132,Z1132⟩,⟨(R Z1866 u108 108),(R Z5469 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2942,(R Z5864 u120 120),Z2942,Z2942⟩⟩,⟨⟨Z478,(R Z4334 u102 102),Z7320,Z478⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),(R Z5557 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3263,(R Z6190 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4523 u39 39) u103 103),Z7569,(R u16 Z582 16)⟩,⟨(R u20 Z1430 20),(R (R Z5170 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2411 109),Z5661,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3591,Z6478,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,Z6813,(R u65 Z34 65)⟩,⟨(R u20 Z992 20),Z4909,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5296,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2749,Z5782,Z2749,Z2749⟩⟩,⟨⟨(R Z270 u8 8),Z4194,(R (R Z7100 u44 44) u108 108),(R Z270 u8 8)⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨Z2991,Z5996,Z2991,Z2991⟩⟩,⟨⟨Z502,Z4367,(R (R Z7355 u44 44) u108 108),Z502⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨(R u45 Z2299 45),(R Z5577 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z6366,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z682 16),Z4570,(R Z7586 u92 92),(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5208,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3644,(R Z6520 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z6835 u92 92),(R u65 Z67 65)⟩,⟨(R u20 Z1008 20),(R (R Z4929 u39 39) u103 103),(R (R Z7748 u44 44) u108 108),(R u20 Z1008 20)⟩,⟨(R Z1763 u102 102),Z5425,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2796,(R Z5805 u102 102),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4223 u39 39) u103 103),Z7210,(R u72 Z329 72)⟩,⟨Z1187,(R (R (R Z5032 u39 39) u103 103) u120 120),Z1187,Z1187⟩,⟨(R (R Z2053 u8 8) u39 39),Z5516,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3042,(R Z6058 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z531,Z4427,Z7497,Z531⟩,⟨Z1360,(R Z5129 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z5604 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z6408 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z772 u80 80),(R Z4618 u102 102),Z7618,(R Z772 u80 80)⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),(R Z5704 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3716,Z6572,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,Z6918,(R u65 Z125 65)⟩,⟨Z1101,Z4965,(R (R Z7818 u44 44) u108 108),Z1101⟩,⟨Z1828,Z5447,Z1828,Z1828⟩,⟨Z2850,(R (R Z5830 u39 39) u103 103),Z2850,Z2850⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4249,Z7268,(R (R u72 Z401 72) u80 80)⟩,⟨(R u20 Z1208 20),Z5058,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2158 u44 44),Z5535,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3180 u64 64),Z6118,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z557,(R Z4479 u102 102),(R (R Z7532 u44 44) u108 108),Z557⟩,⟨Z1406,(R Z5148 u102 102),Z1406,Z1406⟩,⟨(R u45 Z2338 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,(R Z6450 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4642 u39 39) u103 103),(R (R Z7653 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3764,(R (R Z6632 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,Z6794,(R u65 Z21 65)⟩,⟨Z936,Z4707,(R Z7689 u92 92),Z936⟩,⟨Z1604,(R (R Z5281 u102 102) u120 120),Z1604,Z1604⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5760 u102 102),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4160 u39 39) u103 103),Z7010,(R u65 Z221 65)⟩,⟨Z1137,(R Z4993 u102 102),Z1137,Z1137⟩,⟨(R Z1870 u108 108),(R Z5475 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2965,Z5954,Z2965,Z2965⟩⟩,⟨⟨Z486,(R (R Z4339 u39 39) u103 103),(R Z7332 u92 92),Z486⟩,⟨(R u93 Z1299 93),Z5096,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R (R Z5561 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6210,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4534,Z7573,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1473 29),Z5176,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2424 109),Z5666,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3613,(R Z6498 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z6820,(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R (R Z4913 u39 39) u103 103),(R (R (R Z7716 u44 44) u92 92) u108 108),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5301,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,(R (R (R Z5789 u39 39) u102 102) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z284 72),Z4200,Z7114,(R u72 Z284 72)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1945,(R Z5495 u120 120),Z1945,Z1945⟩,⟨Z3011,(R (R Z6004 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z506,Z4379,(R (R Z7370 u44 44) u108 108),Z506⟩,⟨Z1333,Z5116,Z1333,Z1333⟩,⟨(R u45 Z2305 45),(R Z5583 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3331,(R (R Z6375 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4591 u39 39) u102 102) u103 103),Z7600,(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R (R Z5686 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,Z6536,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R (R Z6849 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4935,Z7770,(R u29 Z1044 29)⟩,⟨Z1811,Z5430,Z1811,Z1811⟩,⟨Z2828,(R Z5810 u102 102),Z2828,Z2828⟩⟩,⟨⟨(R Z352 u103 103),Z4230,(R Z7227 u92 92),(R Z352 u103 103)⟩,⟨Z1194,Z5037,Z1194,Z1194⟩,⟨(R u45 Z2084 45),Z5522,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6068,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z542,(R (R Z4439 u39 39) u103 103),Z7506,Z542⟩,⟨Z1369,Z5133,Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z5612,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3420,Z6416,Z3420,Z3420⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4623 u39 39) u103 103),(R Z7634 u92 92),(R u16 Z778 16)⟩,⟨(R u93 Z1527 93),Z5237,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z5713 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z6578,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4107 u120 120),(R Z6948 u92 92),(R u65 Z129 65)⟩,⟨Z1114,(R (R Z4971 u39 39) u103 103),(R (R Z7825 u44 44) u108 108),Z1114⟩,⟨Z1837,Z5453,Z1837,Z1837⟩,⟨Z2859,(R (R Z5837 u39 39) u103 103),Z2859,Z2859⟩⟩,⟨⟨Z429,Z4314,Z7279,Z429⟩,⟨Z1216,Z5062,Z1216,Z1216⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R u128 Z3198 128),Z6130,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z561,Z4487,Z7536,Z561⟩,⟨(R Z1410 u92 92),Z5155,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2359 109),(R Z5639 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,Z6458,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4646 u39 39) u103 103),Z7658,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5257,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z5734 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3771,(R (R Z6640 u44 44) u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z6801,(R u65 Z25 65)⟩,⟨Z980,(R Z4718 u120 120),(R (R (R Z7698 u44 44) u92 92) u108 108),Z980⟩,⟨(R u16 Z1623 16),(R (R Z5286 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2713 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,Z7054,(R u65 Z233 65)⟩,⟨Z1143,(R Z4998 u120 120),Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R Z5480 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2979,Z5978,Z2979,Z2979⟩⟩,⟨⟨Z492,Z4350,Z7339,Z492⟩,⟨Z1310,Z5101,Z1310,Z1310⟩,⟨Z2235,Z5566,Z2235,Z2235⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6250 u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4539 u120 120),(R Z7578 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5181,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5671,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3618,(R (R (R Z6505 u44 44) u92 92) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z6824,(R u1 Z44 1)⟩,⟨(R u20 Z1000 20),Z4920,(R Z7724 u92 92),(R u20 Z1000 20)⟩,⟨Z1730,Z5306,Z1730,Z1730⟩,⟨(R Z2782 u120 120),(R (R (R Z5794 u39 39) u102 102) u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4206,(R (R Z7145 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1172,(R Z5022 u102 102),Z1172,Z1172⟩,⟨Z1949,Z5501,Z1949,Z1949⟩,⟨(R u124 Z3026 124),Z6012,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z510,(R (R Z4392 u39 39) u103 103),(R (R Z7379 u44 44) u108 108),Z510⟩,⟨Z1352,Z5120,Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z6382,Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4598 u102 102),(R (R Z7605 u44 44) u108 108),Z722⟩,⟨(R u93 Z1499 93),Z5220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),Z5691,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R (R Z6542 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4086 u102 102),(R (R Z6863 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4955,Z7783,(R u93 Z1070 93)⟩,⟨Z1815,Z5438,Z1815,Z1815⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5818 u39 39) u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z4236,(R Z7240 u92 92),(R u72 Z385 72)⟩,⟨Z1198,Z5045,Z1198,Z1198⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6076 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z546,Z4451,(R Z7513 u92 92),Z546⟩,⟨Z1380,(R Z5139 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2330 45),(R Z5618 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R (R Z6424 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4628 u39 39) u103 103),(R Z7638 u92 92),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),Z5242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z5720 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z6588,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4124,(R Z6971 u92 92),(R Z163 u8 8)⟩,⟨Z1119,(R Z4975 u120 120),Z1119,Z1119⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R Z2865 u64 64),Z5846,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4319,(R Z7309 u92 92),(R u65 Z446 65)⟩,⟨(R u72 Z1235 72),Z5066,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2183 u108 108),Z5546,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z6144 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z565,Z4506,(R (R Z7548 u44 44) u108 108),Z565⟩,⟨(R u20 Z1415 20),(R Z5159 u102 102),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2382,(R Z5648 u120 120),Z2382,Z2382⟩,⟨Z3536,(R (R Z6466 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z883,(R Z4659 u120 120),Z7663,Z883⟩,⟨(R u29 Z1568 29),Z5262,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R Z5739 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3799,Z6656,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,Z6808,(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4904,(R (R (R Z7705 u44 44) u92 92) u108 108),(R Z986 u84 84)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5291 u39 39) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2731,Z5773,Z2731,Z2731⟩⟩,⟨⟨Z266,Z4182,(R Z7084 u92 92),Z266⟩,⟨Z1147,(R Z5003 u102 102),Z1147,Z1147⟩,⟨Z1928,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1928,Z1928⟩,⟨(R u124 Z2986 124),(R Z5986 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z498,(R Z4356 u120 120),(R (R (R Z7346 u44 44) u92 92) u108 108),Z498⟩,⟨Z1321,Z5105,Z1321,Z1321⟩,⟨(R Z2239 u108 108),Z5572,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,Z6354,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4550,(R Z7582 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5186,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R Z5676 u102 102) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,(R Z6512 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R Z6830 u92 92),(R u65 Z63 65)⟩,⟨(R u20 Z1004 20),Z4925,Z7737,(R u20 Z1004 20)⟩,⟨(R Z1759 u102 102),Z5419,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2787,(R (R Z5798 u102 102) u120 120),Z2787,Z2787⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4212,Z7174,(R (R Z322 u8 8) u39 39)⟩,⟨Z1180,(R Z5028 u102 102),Z1180,Z1180⟩,⟨Z2042,Z5510,Z2042,Z2042⟩,⟨(R u124 Z3032 124),Z6050,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z519,Z4414,Z7492,Z519⟩,⟨(R Z1356 u92 92),Z5125,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z6402,Z3373,Z3373⟩⟩,⟨⟨Z750,(R (R Z4608 u102 102) u120 120),(R (R Z7613 u44 44) u108 108),Z750⟩,⟨(R u29 Z1503 29),(R Z5226 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,(R Z5698 u120 120),Z2522,Z2522⟩,⟨Z3691,Z6550,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4091 u39 39) u103 103),(R (R Z6867 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z4960,(R (R Z7799 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨Z2843,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z392 72),(R Z4240 u120 120),(R (R Z7250 u44 44) u108 108),(R u72 Z392 72)⟩,⟨(R u20 Z1202 20),Z5050,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2136,Z5531,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6086,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,Z4466,(R Z7518 u92 92),Z551⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u45 Z2334 45),(R Z5624 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z6432,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4634 u39 39) u103 103) u120 120),Z7644,(R u16 Z793 16)⟩,⟨(R u93 Z1535 93),Z5247,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3760,Z6610,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4138,(R Z6982 u92 92),(R u72 Z180 72)⟩,⟨Z1124,(R Z4982 u102 102),Z1124,Z1124⟩,⟨Z1857,Z5463,Z1857,Z1857⟩,⟨(R u113 Z2927 113),(R Z5853 u120 120),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z462,Z4326,Z7314,Z462⟩,⟨(R u29 Z1255 29),Z5071,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,(R Z5552 u102 102),Z2187,Z2187⟩,⟨Z3237,Z6154,Z3237,Z3237⟩⟩,⟨⟨Z573,(R Z4518 u102 102),Z7553,Z573⟩,⟨(R u20 Z1421 20),(R Z5164 u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2394 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3572,Z6473,Z3572,Z3572⟩⟩,⟨⟨Z908,Z4686,(R (R Z7670 u44 44) u108 108),Z908⟩,⟨(R u93 Z1582 93),Z5267,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),Z5745,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3816,(R (R Z6741 u44 44) u108 108),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R (R Z6772 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),Z4703,Z7679,(R Z932 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5278 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2649 u60 60),(R Z5756 u102 102),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4156 u102 102),(R (R Z7002 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1133,Z4989,Z1133,Z1133⟩,⟨Z1867,Z5471,Z1867,Z1867⟩,⟨Z2946,(R Z5865 u120 120),Z2946,Z2946⟩⟩,⟨⟨Z479,(R Z4335 u102 102),(R Z7321 u92 92),Z479⟩,⟨(R u93 Z1287 93),Z5092,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),(R Z5558 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6192 u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z593,(R (R Z4524 u39 39) u103 103),Z7570,Z593⟩,⟨(R Z1436 u60 60),(R (R Z5171 u39 39) u103 103),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2412 109),Z5662,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,Z6480,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3878,Z6814,Z35⟩,⟨(R u20 Z993 20),Z4910,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R Z5784 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z275 72),Z4195,(R Z7107 u92 92),(R u72 Z275 72)⟩,⟨Z1158,(R Z5008 u120 120),Z1158,Z1158⟩,⟨Z1937,(R Z5490 u120 120),Z1937,Z1937⟩,⟨Z2992,Z6000,Z2992,Z2992⟩⟩,⟨⟨Z503,Z4370,(R (R Z7363 u44 44) u108 108),Z503⟩,⟨Z1329,(R Z5111 u120 120),Z1329,Z1329⟩,⟨(R u45 Z2301 45),Z5579,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,Z6368,Z3325,Z3325⟩⟩,⟨⟨Z696,Z4572,(R (R Z7590 u44 44) u108 108),Z696⟩,⟨(R u93 Z1492 93),Z5210,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R (R Z5682 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3645,(R Z6524 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,Z6840,(R u65 Z68 65)⟩,⟨(R u20 Z1009 20),Z4931,(R (R Z7749 u44 44) u108 108),(R u20 Z1009 20)⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨Z2802,(R Z5806 u102 102),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4224 u39 39) u103 103),(R Z7216 u92 92),(R u72 Z331 72)⟩,⟨Z1190,(R (R Z5034 u39 39) u103 103),Z1190,Z1190⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5517 u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3044,Z6062,Z3044,Z3044⟩⟩,⟨⟨Z532,Z4428,(R Z7501 u92 92),Z532⟩,⟨Z1362,(R (R Z5130 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2322 109),Z5606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z6410,Z3385,Z3385⟩⟩,⟨⟨(R Z773 u80 80),(R Z4619 u102 102),Z7623,(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5231 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z5707,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,(R (R Z6573 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R Z6921 u92 92),(R u65 Z126 65)⟩,⟨Z1107,Z4967,(R (R Z7819 u44 44) u108 108),Z1107⟩,⟨Z1830,Z5448,Z1830,Z1830⟩,⟨Z2852,(R (R Z5831 u39 39) u103 103),Z2852,Z2852⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4250,(R (R Z7272 u44 44) u108 108),(R (R u72 Z403 72) u80 80)⟩,⟨Z1210,Z5059,Z1210,Z1210⟩,⟨(R Z2159 u44 44),Z5536,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3181 u64 64),Z6120,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4482 u39 39) u103 103),Z7533,Z558⟩,⟨(R Z1407 u92 92),(R (R Z5149 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2339 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3512,(R Z6452 u92 92),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4643 u39 39) u103 103),Z7654,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5253,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3765,(R (R Z6633 u44 44) u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R Z6795 u92 92),(R u65 Z22 65)⟩,⟨(R u20 Z941 20),(R Z4714 u120 120),(R (R (R Z7690 u44 44) u92 92) u108 108),(R u20 Z941 20)⟩,⟨Z1606,(R Z5283 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2682 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4162,Z7011,(R u65 Z226 65)⟩,⟨Z1139,(R (R Z4994 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u45 Z1879 45),(R Z5476 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2970 u60 60),Z5956,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R (R Z4340 u39 39) u103 103),(R (R Z7336 u44 44) u108 108),Z488⟩,⟨Z1304,Z5097,Z1304,Z1304⟩,⟨Z2231,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2231,Z2231⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6214,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4535,Z7574,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1474 29),Z5177,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z5667,Z2435,Z2435⟩,⟨Z3614,(R Z6500 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z6821,(R u1 Z40 1)⟩,⟨(R u20 Z997 20),Z4915,(R Z7718 u92 92),(R u20 Z997 20)⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨Z2769,(R (R (R Z5790 u39 39) u102 102) u103 103),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z285 72),Z4202,(R Z7124 u92 92),(R u72 Z285 72)⟩,⟨Z1169,(R Z5017 u120 120),Z1169,Z1169⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨Z3016,Z6006,Z3016,Z3016⟩⟩,⟨⟨Z507,Z4382,Z7373,Z507⟩,⟨Z1341,Z5117,Z1341,Z1341⟩,⟨(R u45 Z2306 45),Z5586,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R (R Z6376 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4592 u39 39) u102 102) u103 103),Z7601,(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5215,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z5687,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3665,Z6538,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z4078,Z6854,Z87⟩,⟨(R u29 Z1050 29),Z4936,(R (R Z7776 u44 44) u108 108),(R u29 Z1050 29)⟩,⟨(R Z1812 u103 103),(R Z5434 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2831,(R (R Z5813 u102 102) u120 120),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z380 72),Z4232,(R (R Z7231 u44 44) u108 108),(R u72 Z380 72)⟩,⟨Z1195,(R Z5038 u120 120),Z1195,Z1195⟩,⟨(R u109 Z2110 109),(R Z5523 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6070,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z543,(R (R Z4440 u39 39) u103 103),Z7507,Z543⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z5613 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z6418,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4624 u39 39) u103 103),(R Z7635 u92 92),(R u16 Z780 16)⟩,⟨(R u93 Z1528 93),(R Z5238 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,Z6580,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,Z6950,(R u65 Z130 65)⟩,⟨Z1116,Z4972,(R (R Z7830 u44 44) u108 108),Z1116⟩,⟨Z1845,(R Z5455 u102 102),Z1845,Z1845⟩,⟨(R Z2861 u64 64),(R Z5839 u120 120),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4315,Z7284,(R u65 Z434 65)⟩,⟨(R u20 Z1219 20),Z5063,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2179,(R Z5542 u102 102),Z2179,Z2179⟩,⟨(R u128 Z3199 128),Z6131,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z562,Z4494,(R (R Z7539 u44 44) u108 108),Z562⟩,⟨(R Z1411 u92 92),Z5156,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5643 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3530,Z6460,Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4647 u39 39) u103 103),(R (R Z7660 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5258,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z5736,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3773,(R (R Z6644 u44 44) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z6802,(R u65 Z26 65)⟩,⟨(R Z983 u84 84),Z4730,(R Z7699 u92 92),(R Z983 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5287 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2714 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4174 u120 120),(R Z7057 u92 92),Z244⟩,⟨Z1144,Z5000,Z1144,Z1144⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5481 u39 39) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u124 Z2983 124),Z5980,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z495,Z4351,Z7341,Z495⟩,⟨Z1311,Z5102,Z1311,Z1311⟩,⟨(R Z2236 u108 108),Z5567,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 Z3306 128),Z6260,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4546,(R Z7579 u92 92),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u128 Z2469 128),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3619,(R (R (R Z6506 u44 44) u92 92) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z6825,(R u1 Z45 1)⟩,⟨(R u20 Z1001 20),Z4922,(R Z7728 u92 92),(R u20 Z1001 20)⟩,⟨Z1735,(R Z5308 u120 120),Z1735,Z1735⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z5795 u39 39) u102 102) u103 103),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z300,Z4208,Z7148,Z300⟩,⟨Z1173,(R Z5023 u102 102),Z1173,Z1173⟩,⟨Z1950,Z5502,Z1950,Z1950⟩,⟨(R u124 Z3028 124),Z6016,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z511,Z4402,Z7384,Z511⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z5593,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z6384,Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z4603 u102 102),Z7606,Z724⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u113 Z2517 113),Z5693,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R (R Z6544 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4087 u102 102),(R (R Z6864 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z4957 u102 102),Z7792,(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R Z5439 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z5819 u39 39) u103 103) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4237 u120 120),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u72 Z386 72)⟩,⟨Z1199,Z5046,Z1199,Z1199⟩,⟨(R u109 Z2122 109),Z5527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6078,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z547,(R Z4454 u120 120),(R (R (R Z7515 u44 44) u92 92) u108 108),Z547⟩,⟨Z1381,(R (R Z5140 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u45 Z2331 45),(R Z5620 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z6426,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4630 u39 39) u103 103),(R Z7639 u92 92),(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),(R Z5243 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,(R (R Z6604 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4130,Z6973,(R u72 Z172 72)⟩,⟨Z1120,Z4977,Z1120,Z1120⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R Z2866 u64 64),(R Z5848 u120 120),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4322,Z7310,(R u65 Z447 65)⟩,⟨(R u72 Z1241 72),Z5067,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2184 u108 108),(R Z5547 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3233 u64 64),Z6146,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4507,(R (R Z7549 u44 44) u108 108),(R u16 Z566 16)⟩,⟨Z1416,(R Z5160 u102 102),Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z5652,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R (R Z6468 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u20 Z894 20),Z4667,(R (R Z7667 u44 44) u108 108),(R u20 Z894 20)⟩,⟨(R u29 Z1569 29),Z5263,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z5741,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3801,Z6660,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,Z6809,(R u65 Z30 65)⟩,⟨Z988,Z4906,(R Z7706 u92 92),Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5292,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R Z5775 u120 120),Z2734,Z2734⟩⟩,⟨⟨Z267,Z4183,(R (R Z7088 u44 44) u108 108),Z267⟩,⟨Z1148,(R (R Z5004 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1930,(R (R Z5486 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u124 Z2987 124),(R Z5988 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,Z4362,(R Z7347 u92 92),Z499⟩,⟨Z1322,(R Z5106 u102 102),Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R Z5573 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,(R Z6358 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4556 u102 102),(R Z7583 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5188 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R Z5678 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R Z6514 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R (R (R Z6832 u44 44) u92 92) u108 108),(R u65 Z64 65)⟩,⟨(R u20 Z1005 20),Z4926,(R (R Z7741 u44 44) u108 108),(R u20 Z1005 20)⟩,⟨(R Z1760 u102 102),Z5420,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2789,(R Z5800 u102 102),Z2789,Z2789⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4219 u102 102),(R Z7177 u92 92),(R (R Z323 u8 8) u39 39)⟩,⟨Z1181,(R (R Z5029 u39 39) u103 103),Z1181,Z1181⟩,⟨Z2044,Z5511,Z2044,Z2044⟩,⟨(R u124 Z3033 124),Z6052,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z521,Z4418,(R (R Z7494 u44 44) u108 108),Z521⟩,⟨(R Z1357 u92 92),Z5126,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z5601,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,Z6403,Z3375,Z3375⟩⟩,⟨⟨Z767,(R Z4614 u102 102),(R (R Z7614 u44 44) u108 108),Z767⟩,⟨(R u29 Z1504 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z5700,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,Z6552,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4092 u39 39) u103 103),Z6869,(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z4961,Z7803,(R u93 Z1088 93)⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨Z2844,(R (R Z5826 u39 39) u103 103),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z395 72),Z4246,(R (R Z7258 u44 44) u108 108),(R u72 Z395 72)⟩,⟨Z1203,(R Z5052 u120 120),Z1203,Z1203⟩,⟨Z2145,Z5532,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6088,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z4470,Z7522,Z554⟩,⟨Z1401,(R Z5144 u120 120),Z1401,Z1401⟩,⟨(R u45 Z2335 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3470,Z6434,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4635 u39 39) u103 103) u120 120),(R (R Z7645 u44 44) u108 108),(R u16 Z796 16)⟩,⟨(R u93 Z1536 93),(R Z5249 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,Z6612,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z182,Z4142,(R Z6984 u92 92),Z182⟩,⟨Z1125,(R (R Z4983 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1860,(R Z5464 u102 102),Z1860,Z1860⟩,⟨(R u113 Z2928 113),Z5856,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,Z4327,Z7316,Z471⟩,⟨(R u29 Z1266 29),Z5072,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2188 u108 108),(R Z5553 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 Z3242 128),Z6156,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4519 u102 102),Z7558,(R u16 Z576 16)⟩,⟨(R u20 Z1424 20),(R (R Z5166 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2395 45),Z5656,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,Z6474,Z3575,Z3575⟩⟩,⟨⟨Z926,Z4691,(R (R Z7671 u44 44) u108 108),Z926⟩,⟨(R u93 Z1583 93),(R Z5268 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),(R Z5748 u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3821,(R Z6753 u92 92),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34816 ok34816)
