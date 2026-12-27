import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 127554489745446) (lf 57349)) (node (lf 8412526040113556504708) (lf 10201137176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 1144013269854912564) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1071946878649925659) (lf 15638241477) (lf 15638241477))) (node (node (lf 83572078723204) (lf 3490145) (lf 7305739405685070168100) (lf 83572078723204)) (node (lf 130304812916909) (lf 918820090991411228) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 8265105220901695832128) (lf 1679563) (lf 1679563)) (node (lf 1080994217999302828) (lf 1098986071620747332) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 10603749406) (lf 1153018270220681264) (lf 10134659219)) (node (lf 3557187603) (lf 1144001175227007006) (lf 3557187603) (lf 3557187603)) (node (lf 990909030104334484) (lf 10402988040) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395719213236274) (lf 7305703361494888349704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677893641) (lf 14227767363) (lf 1677893641) (lf 1677893641)) (node (lf 105565532881048) (lf 9371909854331165917228) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008927826794610844) (lf 882790749048438804) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 2105473) (lf 82473304375316) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 108863999754296) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 711654506655629340) (lf 3825524745) (lf 3825524745)) (node (lf 1630403) (lf 9371954894725486215220) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 137999850012710) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 7231916401692590342182) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 8855401011470265925660) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1080980466318344264) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 138005219033168) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840614172431630340) (lf 11543273516) (lf 1153022668267192376) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 9371954882630858309662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553853078) (lf 1044920334828765192) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 134705544077493) (lf 9445615746041636225032) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 7084252369413516525592) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 1144009971319881774) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 11007123492) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 8560036929110215540756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 135253218738246) (lf 10000375941)) (node (lf 10920940896786848186376) (lf 8264916049926136627228) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1026937276495052932) (lf 954875276826345526) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 96767425773616) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 8707745999584586399782) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 8855401037858544992332) (lf 130856783495310) (lf 130856783495310)) (node (lf 70926084202577) (lf 6789077433839769534472) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6641530511650192507012) (lf 117658683621430) (lf 1153055653616320592) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 747674506507804684) (lf 1007711) (lf 1007711)) (node (lf 17249001705) (lf 127552744914956) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302559) (lf 774702703623634968) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 7896125293534955274286) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 16845946950) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 135249997512726) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 135256305746036) (lf 9597689991)) (node (lf 59926672416781) (lf 7896017197248293535772) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 918839882200711232) (lf 5436416071) (lf 5436416071)) (node (lf 13429734148749317144620) (lf 1044936279022436408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222795) (lf 10200834072) (lf 9002839867066505691184) (lf 11745222795)) (node (lf 7583703085) (lf 98966650126366) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 7231862342004387381256) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171548823) (lf 116561319460936) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 954857684640268332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 1107970729880502284) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 96766553096206) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 17181925504) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8781695096670051434518) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 135251071254566) (lf 1106053)) (node (lf 95668720124038) (lf 8855392002071987912728) (lf 95668720124038) (lf 95668720124038)) (node (lf 141300197695665) (lf 112162266251316) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1153011674963247140) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3195235) (lf 9445561718239270469668) (lf 9597722763)) (node (lf 130303739076749) (lf 10469572636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 8855446067257749012544) (lf 1663115) (lf 1663115)) (node (lf 69826438291503) (lf 138001997496390) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 8781713125362212110384) (lf 14161207443)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 747682759421771784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 9445525674049088651272) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 14362001475) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 131952938975276) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 70926084087873) (lf 96766955749396) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 130854232637496) (lf 2483101701)) (node (lf 3288637449) (lf 7822131141761518780444) (lf 3288637449) (lf 3288637449)) (node (lf 46734412161093) (lf 105557948629046) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3482023) (lf 8707655927592038826022) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 123155772080156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062962225558880396) (lf 14362001480) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452463) (lf 1130537662458789992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 9445831945212029468728) (lf 99516339626131)) (node (lf 101716973740181) (lf 783720897994670124) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167513) (lf 1130534357481406472) (lf 5839167513) (lf 5839167513)) (node (lf 69826975031351) (lf 1044909887320621064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 7896071250339426730030) (lf 1400987) (lf 1400987)) (node (lf 8657838161) (lf 11141079078) (lf 8657838161) (lf 8657838161)) (node (lf 3260675) (lf 9445525680646158417940) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 16375513168) (lf 13221666949)) (node (lf 7181017131) (lf 783712101901647900) (lf 7181017131) (lf 7181017131)) (node (lf 12027664485213765386246) (lf 14227767350) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925227) (lf 1062946279485440048) (lf 1925227) (lf 1925227))) (node (node (lf 1215988393071165446) (lf 3359103) (lf 1153012772662542374) (lf 1215988393071165446)) (node (lf 8781442908838841073806) (lf 7527055295275178770462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 96766150443016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957683957892) (lf 548918) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 954857684640120876) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1130500272888872972) (lf 1827037) (lf 1827037)) (node (lf 17248985273) (lf 6789140486433576091660) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960982613777399822) (lf 8855211858086892765208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 7896161322331974303790) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 15570526312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 6494001593950499291158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 8560036937906308562980) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 85766739247132) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 1080969471201968192) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 1107986673805738040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722761) (lf 783715955829489692) (lf 882802289357127728) (lf 9597722761)) (node (lf 11879702701) (lf 10603642910) (lf 11879702701) (lf 11879702701)) (node (lf 5704933397) (lf 9372026971011221946454) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347177) (lf 9002749773083725561864) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 711652314142883974) (lf 589891) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813337) (lf 1144008871808401452) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 1130511268139532302) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634747966) (lf 130851414065166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3557138469) (lf 1008889885857595416) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 1080962874132054068) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 792723704772952100) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 107763145932836) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 11811815472) (lf 1138823)) (node (lf 1035923583015338118) (lf 8855446045267516456984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151792) (lf 116560312827956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 9445615761434799013924) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 8855355975473992138780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9372026958916594040896) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584177088541540398) (lf 1130534361642156102) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 29139004465171) (lf 94562832187427) (lf 7305793459875714990136) (lf 29139004465171)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667543) (lf 828747552714588168) (lf 7986667543) (lf 7986667543)) (node (lf 1675403390463148084) (lf 8560117987306438590472) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431)) (node (lf 17249067201) (lf 134150351650836) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 13153992772) (lf 4630618117)) (node (lf 7046733833) (lf 9371657643955939688476) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 1080969471201902646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1107976778201088038) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472325) (lf 3277173) (lf 7231952430489609371686) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 6641602572536254922782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681671) (lf 16107044936) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 6051171642093026263048) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 11677491246) (lf 1153029265336959044) (lf 117108525703317)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256201) (lf 1130538755527983112) (lf 6510256201) (lf 6510256201)) (node (lf 16577880279) (lf 9445795890026731372552) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038606868) (lf 7822131139562495524888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 9371810776238875213870) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 16845766704) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326211) (lf 91269531746326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 130857453863016) (lf 2617319431)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 14362001462) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 1130534360165761072) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 3473791) (lf 9445795906519405789222) (lf 1171595)) (node (lf 1450033) (lf 8855220868584682405918) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082760) (lf 117661971955796) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129722499121) (lf 127552476479496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836387863) (lf 954868685058244672) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258023) (lf 1144008871808253996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 85221547048972) (lf 1810587) (lf 1810587)) (node (lf 140753999134904) (lf 6789194529629104635916) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 999903581552459926) (lf 7822203197156533583896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 15973179502) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 8560081966206000955414) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 6789194542823244169252) (lf 13355901063)) (node (lf 97318390292621) (lf 1008892084880850972) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 7896125303430559924288) (lf 7047028805) (lf 7047028805)) (node (lf 132507057823917) (lf 1130512371275055172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96766553849992) (lf 10940022812) (lf 8560181059691454447664) (lf 96766553849992)) (node (lf 16174686383) (lf 8265006123018195828766) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 7231871349203642138632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963857191810515078) (lf 13691543628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 112161729380396) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 1098963530759962638) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 8560027918612425900046) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1130504672546062372) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 130852890460196) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 134152230699056) (lf 1204363)) (node (lf 7046750245) (lf 139648178307096) (lf 7046750245) (lf 7046750245)) (node (lf 581699) (lf 117659824472116) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888517) (lf 3244397) (lf 9003074047650059616292) (lf 24740957888517)) (node (lf 26941189349415) (lf 8265096193911231774748) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 1080976068271767624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 129752774836304) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 963864884028997667) (lf 9445615772429915291704) (lf 46732801155093)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 891797947497889800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 9445561702846107680776) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338640520) (lf 17046683683) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 963865983540707374) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 1044920335768289302) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 6493992585651732906004) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 135253084520516) (lf 9463472261)) (node (lf 7046897673) (lf 774704902646890524) (lf 7046897673) (lf 7046897673)) (node (lf 125907840311429) (lf 117653516124214) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 882802294390292528) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3252619) (lf 9076626837863919976486) (lf 95118293049477)) (node (lf 97318524477583) (lf 7822194193255813709854) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783528134) (lf 8265096220299510841420) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946225) (lf 81372987424776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626117) (lf 1080962877555081268) (lf 1153030364848586822) (lf 99516339626117)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549285556453179416) (lf 698139315498287116) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 140204310323415) (lf 96766418878476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990878240020267148) (lf 9371657641756916432920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 1080959575597318190) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 13154607172) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 10066984982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 135255768875116) (lf 4764852231)) (node (lf 26941055131685) (lf 810733698457960476) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 1144037459110920246) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1153018272033013808) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 3309953) (lf 828759093828583472) (lf 11745353871)) (node (lf 4362477615) (lf 7527082316872943042590) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 9371954912317672259668) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991998988336) (lf 140746616209416) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 8265006130714777223212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 1062934733606715404) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 882782498147827724) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 9371729699350954491928) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 8855446057362144362542) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 16510050422) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 9445525681745670045718) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 9002803831672416895012) (lf 4899151881)) (node (lf 103915728511141) (lf 7822284264148849655836) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416009) (lf 7896161332227578953792) (lf 5436416009) (lf 5436416009)) (node (lf 1080994218402152620) (lf 1130531062973005892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11812323464) (lf 89620801306654) (lf 1044931877553176624) (lf 11812323464)) (node (lf 16174817457) (lf 918821190503039006) (lf 16174817457) (lf 16174817457)) (node (lf 121510330671253) (lf 698136016694919176) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804336) (lf 9002758780282980319240) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1677910037) (lf 1008922875703066708) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 116559775957036) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 8560117990604973473806) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664705601584) (lf 918833285130944564) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564517) (lf 1130531060825522212) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 96768163708966) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 129753513033766) (lf 90117)) (node (lf 1368103) (lf 7822338305145354944536) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 7822338320538517733428) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 1130537657895387172) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3514795) (lf 8560118002699601379364) (lf 1006739467)) (node (lf 130304007577741) (lf 954848888547246108) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 8855401031261475225664) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 8707908134668730171440) (lf 12013707411)) (node (lf 7717953587) (lf 7822338308443889827870) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364884) (lf 16845438984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 792708306576998408) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410069) (lf 1144030862041055267) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 8855446056262632734764) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 85222083919892) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 6789077440436839301140) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1089541) (lf 3473719) (lf 12348686392) (lf 1089541)) (node (lf 7046897703) (lf 7084261378811794538524) (lf 7046897703) (lf 7046897703)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246859) (lf 3342703) (lf 7305703377987562766374) (lf 10537246859)) (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 14227767368) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773485231) (lf 140754333728848) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 13087637548) (lf 8707908139066776682552) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 131951999451166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 891787498379329544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 702645109585575960) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 864786790799114286) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 11006861348) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 8707610881700160389140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 15570108496) (lf 11074117765)) (node (lf 1400875) (lf 8855211860285916020764) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 1080976068271767606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 138000521101360) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3187075) (lf 1044926379995037734) (lf 1171471)) (node (lf 131403384938639) (lf 9371720695450234617886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 117661435084876) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084202545) (lf 675614716265152520) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822122132367603810436) (lf 117660831105078) (lf 8781713156148537688168) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 747682759690207244) (lf 778267) (lf 778267)) (node (lf 17249001657) (lf 129751768203276) (lf 17249001657) (lf 17249001657))) (node (node (lf 34636696838159) (lf 7527046284777389129752) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 8855355985369596788782) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 1269840) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 140747555733526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 140753998184566) (lf 10134560903)) (node (lf 59926403915789) (lf 8855247889082935050268) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 954868679756546112) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 1130531062167699512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671480967) (lf 10939990040) (lf 9076626843361478115376) (lf 10671480967)) (node (lf 62126769446957) (lf 918821190502891550) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309182611) (lf 123159664394326) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 7305649318299359805448) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118207768879239) (lf 117660831105096) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 963864884029227052) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 698139315632504846) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 9530114062) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 864774695634255896) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 747687700647411739) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 91270471270436) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 140748629475366) (lf 1204357)) (node (lf 126455515504802) (lf 116558433779736) (lf 126455515504802) (lf 126455515504802)) (node (lf 869299194305118384) (lf 9371864822732938641460) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 1153059504323035172) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3309923) (lf 7305793448880598712356) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1144000075715379228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573222) (lf 1044943975603830854) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7748434236364146507923) (lf 94568939175980) (lf 9445795912016963928112) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9371864810638310735902) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 1144031961552699427) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 9372026947921477763116) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 1098963531162615828) (lf 8523604055) (lf 8523604055)) (node (lf 1729453183866896480) (lf 101165002326036) (lf 1729453183866896480) (lf 1729453183866896480)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 135252279214136) (lf 4630585349)) (node (lf 7046832165) (lf 8264852999531353325596) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943860034904130) (lf 954868679756480566) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3539315) (lf 9002803832771928522790) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 131951865233436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 1144031961552699464) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 1080959579020197934) (lf 8707755023276515573828) (lf 117108525670547)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272585) (lf 1098963530357309448) (lf 6510272585) (lf 6510272585)) (node (lf 13798732086116386390102) (lf 1152996279988125704) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1286173) (lf 7084261376612771282968) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 8265006131814288850990) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695248) (lf 16845684774) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 16509747280) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7527055294175667142684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736542807803314182) (lf 1144030862041055286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 1130533260654116912) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189164187654) (lf 3383707) (lf 8707908129171172032550) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 7822203200455068467230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 9372026965513663807564) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 101164197019656) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957885309060) (lf 105564055601216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 1008900880973873196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643)) (node (lf 16443580601) (lf 6494001588452941152268) (lf 16443580601) (lf 16443580601))) (node (node (lf 86441664369572064459407374) (lf 94568200896536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864795044384964764) (lf 8855392014166615818286) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892581) (lf 16846225512) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 6789149499130388987926) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 8707610890496253411364) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 918820090991263772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 12885491776) (lf 5436416069) (lf 5436416069)) (node (lf 132507057873069) (lf 1153022668266995739) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879440525) (lf 864780749122306076) (lf 8560172052492199690288) (lf 11879440525)) (node (lf 132503030849709) (lf 1144001175226859550) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433477) (lf 139652339056726) (lf 7852433477) (lf 7852433477)) (node (lf 132507057856689) (lf 9445471630853560107016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963857191877664914) (lf 1597512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362543159) (lf 7822338316140471222316) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634616894) (lf 135249460641806) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3020201989) (lf 10200989720) (lf 3020201989) (lf 3020201989)) (node (lf 17114325167) (lf 12080037940) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1130500274499485732) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 11006509092) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 127555160834096) (lf 1204359)) (node (lf 3288653861) (lf 123155503644696) (lf 3288653861) (lf 3288653861)) (node (lf 1153027620231119024) (lf 9371900851529957670964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 828753601303609382) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3228009) (lf 9445624768634053771300) (lf 1155085)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 1130538759688732742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 882806687403638840) (lf 46731190509587)) (node (lf 31339638579221) (lf 9371900839435329765406) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 8707691939896383438856) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122707067016) (lf 15033172035) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 864786790262161454) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 738675561106538518) (lf 1843423) (lf 1843423)) (node (lf 141304358904033) (lf 135249863294996) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 127556503011396) (lf 2483200005)) (node (lf 3825606665) (lf 6420241642551826022428) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 12885426230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1153012774474874918) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611119757) (lf 3309941) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 97318524510375) (lf 7084324430306089467934) (lf 97318524510375) (lf 97318524510375)) (node (lf 13624729743) (lf 1144046255204073544) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 6789041405042750504968) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 98966985687092) (lf 8781713136357328388164) (lf 99516071190661)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510256153) (lf 1153006725885853704) (lf 6510256153) (lf 6510256153)) (node (lf 17114783975) (lf 9445831918823750402056) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606860) (lf 8264852997332330070040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 918829986596061230) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 12348489755) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 96767089967126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 135255500439656) (lf 4764803079)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 1144031961552699446) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 1098975076504469552) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 3506559) (lf 9445831935316424818726) (lf 10671480967)) (node (lf 3288719405) (lf 95668115193886) (lf 3288719405) (lf 3288719405)) (node (lf 1513271053890756684) (lf 9371909876321398472788) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 70926084153393) (lf 129751499767816) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 47832447000599) (lf 963875879145463872) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 864785691287486508) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 137998105182220) (lf 1827027) (lf 1827027)) (node (lf 135256306679992) (lf 828739302619283468) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 999903581552459918) (lf 7895990173451506008088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 8855401021365870575662) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 16846274670) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 8707655918795945803798) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7231916400593078714404) (lf 13356032135)) (node (lf 130304007577771) (lf 10469425180) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 8855355995265201438784) (lf 4899512329) (lf 4899512329)) (node (lf 132507057627309) (lf 107762542051396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9530605704) (lf 10469531676) (lf 8707755012281399296048) (lf 9530605704)) (node (lf 12953460909) (lf 8855301933377975222302) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319301) (lf 139654083887216) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014896) (lf 747672310303211528) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 13690830915) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 9371864818334892130348) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 698140415546802196) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887615) (lf 747675608838094862) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 7896071238244798824472) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 8265006135112823734324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 135251742343216) (lf 1335435)) (node (lf 3825606695) (lf 6346391615862070296604) (lf 3825606695) (lf 3825606695)) (node (lf 614467) (lf 9371909858729212428340) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 3309933) (lf 9445795905419894161444) (lf 42333143932933)) (node (lf 61026184060971) (lf 8855392004271011168284) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 13690830920) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734831) (lf 138004547862608) (lf 17114734831) (lf 17114734831))) (node (node (lf 29139004465157) (lf 1080958476085461027) (lf 8560181064089500958776) (lf 29139004465157)) (node (lf 64325255864357) (lf 9371909846634584522782) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 1130512367248523272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 882780299124572168) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338624136) (lf 17046986878) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 1008901980485500974) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1098963531296833558) (lf 17114587351) (lf 17114587351)) (node (lf 17248821441) (lf 6494001592850987663380) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 140750642741316) (lf 10000343173)) (node (lf 10920724719606016802824) (lf 7527046286976412385308) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1026937276964839618) (lf 131948912115766) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 1130511270421233712) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3277175) (lf 9445561719338782097446) (lf 112710479093893)) (node (lf 131403519221927) (lf 7895981169550786134046) (lf 131403519221927) (lf 131403519221927)) (node (lf 122059348295822) (lf 8855392030659290234956) (lf 122059348295822) (lf 122059348295822)) (node (lf 70926084202601) (lf 6051198663690790535176) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117108525670533) (lf 12080930868) (lf 1062977062656868432) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 810742495758942252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054011318296) (lf 10403020812) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1144050111280365782) (lf 101164465455116) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 990895282651873428) (lf 6420241640352802766872) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 11677532206) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 13154345028) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 127553416003606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 140753327095916) (lf 2617434119)) (node (lf 26941055131661) (lf 810733699665920028) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 16107044918) (lf 4899528773) (lf 4899528773)) (node (lf 62129722662957) (lf 1153059505128341552) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1302671) (lf 89620398653464) (lf 8560118009296671146032) (lf 1302671)) (node (lf 7583703087) (lf 7822230222052832739358) (lf 7583703087) (lf 7583703087)) (node (lf 16309199059) (lf 131955623329876) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991730552880) (lf 6125057697579801018376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 8855301941074556616748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 1152998479011381260) (lf 1007731) (lf 1007731))) (node (node (lf 352291) (lf 7822230218754297856024) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 123156980039726) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 16846340214) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 7231952421693516349462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9076590807967389319204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 7896071240443822080028) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 8855392024062220468288) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855504637150434525356) (lf 1062957274601717828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11812307080) (lf 864777994370547742) (lf 1062946276331094064) (lf 11812307080)) (node (lf 1080969475564880044) (lf 954849988058873886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134705007206549) (lf 1130481580922486792) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586608) (lf 9445480638052814864392) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 31337759301641) (lf 1080980466318344227) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 9371900847131911159852) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 747682760227078164) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 9445561706144642564110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682631049378) (lf 9371810764144247308312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806492703664705568816) (lf 954862082686779444) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 1062939682415673380) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 101166210285606) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 130853024677926) (lf 155659)) (node (lf 3691372583) (lf 7896125281440327368728) (lf 3691372583) (lf 3691372583)) (node (lf 141300197728441) (lf 7896125296833490157620) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1107975676205760539) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3539297) (lf 8707691955289546227748) (lf 2885787659)) (node (lf 103915460010125) (lf 963856087936204828) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 117660629778496) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 1107993270875504708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 8781695110963702595632) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 8265060166213724373022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098995421161226388) (lf 738675560167014408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 8560081958509419560968) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410057) (lf 14362001443) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 123156845821996) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 137998642053140) (lf 6510338135) (lf 6510338135)) (node (lf 70927023743041) (lf 90169885884436) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 872488965) (lf 3506487) (lf 127555697705016) (lf 872488965)) (node (lf 7046750217) (lf 711654507863588892) (lf 7046750217) (lf 7046750217)) (node (lf 1728707) (lf 9372026952319524274228) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3375473) (lf 792724799251415078) (lf 11610988683)) (node (lf 61026049810447) (lf 9371909845535072895004) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 1144030862041055304) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 1130533264412213352) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 1144008874291871788) (lf 9445777902016500924472) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 1130533257969762312) (lf 6510272597) (lf 6510272597)) (node (lf 2023543) (lf 9002902895471056437256) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 7822122132363240767512) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 7527136368864564609070) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 16845668388) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 9445480644649884631060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 15838576720) (lf 13221601413)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 13690830902) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 1044931880975925296) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603750411) (lf 3219847) (lf 1062940778772955174) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 7084333437505344225310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 90169080578056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 131952334995510) (lf 9445831973799331790956) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007691) (lf 1130494775330652172) (lf 1007691) (lf 1007691)) (node (lf 16577798329) (lf 135249326424076) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551816850382935736334) (lf 7822194189957278826520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 112161863598126) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 1007696) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 98966515908636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 963875879145504832) (lf 7047028807) (lf 7047028807)) (node (lf 13429734148749316948012) (lf 1130533261190987832) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 11745222791) (lf 10201096216) (lf 9445561724836340236336) (lf 11745222791)) (node (lf 7583834161) (lf 963857187447685150) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 9371954913417183887446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 8560027915313891016712) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532435) (lf 589859) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 1080958476085690412) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 954846689523843096) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 963869282075590708) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 96768029491236) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 101166881374256) (lf 1335429)) (node (lf 1035923583015338118) (lf 8265105198911463276568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9445602264933595545776) (lf 8265096207105371308084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547813) (lf 792724804284579878) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3342691) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 7822338307344378200092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 9371954901322555981888) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666995246) (lf 1130531063107223622) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 864785697394393132) (lf 9445831940813982957616) (lf 1220629)) (node (lf 1089970077883973778) (lf 7896161313535881281566) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7986667591) (lf 792718755695558664) (lf 7986667591) (lf 7986667591)) (node (lf 2007157) (lf 7305739390291907379208) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 1144031966183538774) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1130537656821645332) (lf 6376054815) (lf 6376054815)) (node (lf 17249067249) (lf 107762072190996) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 140749837434936) (lf 1409392645)) (node (lf 3825508361) (lf 8855148809891132719132) (lf 3825508361) (lf 3825508361)) (node (lf 97926090784102505085681668) (lf 963875879145439286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 3195253) (lf 9076590809066900946982) (lf 10537246853)) (node (lf 91277957880799342247591950) (lf 139648446742556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 1080987063388209224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 1153059508886437992) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 11677319203) (lf 1044942872669454404) (lf 86321931657349)) (node (lf 134702322573477) (lf 7822203208151649861676) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272537) (lf 1130537656016338952) (lf 6510272537) (lf 6510272537)) (node (lf 13798700558169410289718) (lf 8707908112678497615880) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 711652308840333336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 8855301942174068244526) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 11812429872) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293443) (lf 9002839851673342902292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 17180917840) (lf 1006706695)) (node (lf 11745468587) (lf 7822203199355556839452) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 1008923970718318646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1071953478740197424) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480971) (lf 3408255) (lf 9445777892120896274470) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 7895990176750040891422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755400) (lf 139651667968076) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084186193) (lf 107761266884616) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1237015) (lf 105557948653632) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 1080958476085542956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 17248886969) (lf 747674509326467084) (lf 17248886969) (lf 17248886969))) (node (node (lf 855771350710796430) (lf 9371720692151699734552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 15838961772) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 6789194535126662774806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 9002758795676143108132) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 954848888547098652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 1144019866924679232) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 1153022668267544632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879440521) (lf 918823944650850332) (lf 8707746005082144538672) (lf 11879440521)) (node (lf 12953460911) (lf 864777994706092062) (lf 12953460911) (lf 12953460911)) (node (lf 5704818709) (lf 131956428636256) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347121) (lf 6494001586253917896712) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 963853893275631750) (lf 1080976068271767587) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558553) (lf 7896125292435443646508) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 1130531059349127182) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186097745982) (lf 140747018862606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6778429477) (lf 864774696171208728) (lf 6778429477) (lf 6778429477)) (node (lf 17114325151) (lf 864790089333997620) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 828752495148040219) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 127554355527716) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 129754184122416) (lf 1335431)) (node (lf 3825524773) (lf 9371954879332323426328) (lf 3825524773) (lf 3825524773)) (node (lf 1153027620096901296) (lf 8265105214304626065460) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449944167) (lf 1130504672680280102) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3309929) (lf 8707908128071660404772) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 9371864809538799108124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 954875276826345544) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 1153059506604736582) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 918841537910636588) (lf 8560172056890246201400) (lf 29139004497941)) (node (lf 64325255864371) (lf 8265105202209998159902) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403389523623988) (lf 8781478916191355863048) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 101165338640532) (lf 16107462768) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 918829986595913774) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 792718756635082774) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904001) (lf 140747421515796) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 129755526299716) (lf 4630683653)) (node (lf 7046897713) (lf 6641602571436743295004) (lf 7046897713) (lf 7046897713)) (node (lf 125908377247941) (lf 1144019866924613686) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 828759098861748272) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758603405) (lf 3342709) (lf 8707691956389057855526) (lf 13758603405)) (node (lf 131403519221931) (lf 774706002158518302) (lf 131403519221931) (lf 131403519221931)) (node (lf 14966907023) (lf 17046683720) (lf 14966907023) (lf 14966907023)) (node (lf 70926084202605) (lf 8559928836122088685576) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108257235077) (lf 864790095440904244) (lf 9445795923012080205892) (lf 117108257235077)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704851481) (lf 1153059502443986952) (lf 5704851481) (lf 5704851481)) (node (lf 17114783959) (lf 90169349013516) (lf 17114783959) (lf 17114783959))) (node (node (lf 85837127663780156267462668) (lf 8855148807692109463576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 954858784151896110) (lf 4362575917) (lf 4362575917)) (node (lf 17181712606) (lf 12349300792) (lf 17181712606) (lf 17181712606)) (node (lf 3482023) (lf 101165136543766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 140753058660456) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 1080987063388209206) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 1130537658700693552) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3539327) (lf 7231952435987167510576) (lf 11745222791)) (node (lf 35737416622125) (lf 9371729702649489375262) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 8855446078252865290324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129454063665) (lf 134149546344456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 30238650327059) (lf 1008911880586788928) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7822284272944942678060) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019)) (node (lf 140753999036600) (lf 8707691942095406694412) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 8191210140077751713934) (lf 8264925054926368129048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 117659421818926) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 16375832692) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8781442895090918227990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 8560081973902582349860) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 864776895194464284) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 112163071557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 138001863278660) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96766553849992) (lf 774708756708950046) (lf 9076689893756261417008) (lf 96766553849992)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587504) (lf 8560036922513145774088) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13745439023113) (lf 963886874261880867) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 7896161321232462676012) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 10403086356) (lf 15101305045) (lf 15101305045)) (node (lf 140204310257855) (lf 792711605111881742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125905692565637) (lf 8265006119719660945432) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228421268288241712) (lf 8855301945472603127860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 1130511269615927332) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 135250937036836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 140749300564016) (lf 1335443)) (node (lf 3288653833) (lf 6420178592157042720796) (lf 3288653833) (lf 3288653833)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3342701) (lf 9445831934216913190948) (lf 42334217805837)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1144026463994478664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 138004682096720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509573) (lf 1080958479508570156) (lf 1062950674377605176) (lf 46731190509573)) (node (lf 64325255864341) (lf 8855446048566051340318) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 85221278613512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 1080959575597170734) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1107970730551590934) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758318907584) (lf 6789149498030877360148) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 13288210502) (lf 11074084997)) (node (lf 10920940896786848202788) (lf 7822194192156302082076) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 954875284410613892) (lf 589878) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258185) (lf 891809493645049904) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 3309943) (lf 882796791798988838) (lf 112711552835717)) (node (lf 131404458762415) (lf 8264916051025648255006) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855441318030) (lf 116561923440716) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 6124985639985762959368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 12080144436) (lf 1071984262045827152) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 17249001717) (lf 107761535320076) (lf 17249001717) (lf 17249001717))) (node (node (lf 990895282651873420) (lf 774702702415675416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 1144009971320029230) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 16845930564) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 129752439291926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 135255903092846) (lf 4764917767)) (node (lf 26941055082509) (lf 7527082315773431414812) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1144046255204073526) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 1130511270958104632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1433743) (lf 864780748853870616) (lf 8707691961886615994416) (lf 1433743)) (node (lf 62126769446959) (lf 7896017198347805163550) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 9372026969911710318676) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 6493992579054663139336) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 112155286896675) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1098963530625744908) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 90169483231246) (lf 1007723) (lf 1007723))) (node (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 9371954891426951331886) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 17181139072) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 828744800177422358) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10268778631) (lf 3408225) (lf 9445525689442251440164) (lf 10268778631)) (node (lf 130304007577765) (lf 8855301932278463594524) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 116561118134336) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218401956012) (lf 1130533261996294212) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1543675923) (lf 963857187447529502) (lf 1071953475720052784) (lf 1543675923)) (node (lf 1466419) (lf 1080950779504295966) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 698139315229851656) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 6789194527430081380360) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910025) (lf 14227767331) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 792718756500865044) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 1071934784022380558) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026915284114751620) (lf 918817891968155672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806492703664571351088) (lf 1080962874132201524) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906709733) (lf 1062939680268189732) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 107763280150566) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 112160387203096) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728433) (lf 8855355988668131672116) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3162467) (lf 9002839860469435924516) (lf 2885804043)) (node (lf 130304812884133) (lf 1080949679992668188) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 9371909865326282195008) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 1130538759554515012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 810742494416699427) (lf 9445777897618454413360) (lf 12013723795)) (node (lf 12148170899) (lf 8855355976573503766558) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130493675550572552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 9002803816279254106120) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 14362632278) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 9371954890327439704108) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 1044920335634071572) (lf 8523620447) (lf 8523620447)) (node (lf 70927023611969) (lf 91269397528596) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 129754720993336) (lf 1409359877)) (node (lf 3825606693) (lf 7526983236581629083676) (lf 3825606693) (lf 3825606693)) (node (lf 1613893) (lf 139650057355316) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 3457393) (lf 8560081975002093977638) (lf 13758472331)) (node (lf 61026049777679) (lf 8855446047466539712540) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1008923970718318664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 1130534363923857512) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 9445795916415010439224) (lf 117108257235091)) (node (lf 101716973740197) (lf 7084333445201925619756) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167561) (lf 1071941932593037320) (lf 5839167561) (lf 5839167561)) (node (lf 65428660084791) (lf 9445624753240890982408) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269907) (lf 8855139800492854706200) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 7822284274044454305838) (lf 2056371) (lf 2056371)) (node (lf 6510338129) (lf 11141341222) (lf 6510338129) (lf 6510338129)) (node (lf 3227907) (lf 6789194534027151147028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 15972810832) (lf 11074183301)) (node (lf 3020251147) (lf 9371720694350722990108) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504451858498) (lf 963886874261880886) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131957033582820) (lf 1130531061630828592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 25840603750407) (lf 3416479) (lf 1071947978161913894) (lf 25840603750407)) (node (lf 8781505959783715651750) (lf 783713201413275678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 123158993305676) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186217) (lf 91268592222216) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230218758660702340) (lf 1335350) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508531) (lf 94562832269356) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608356753915930) (lf 792718755963994124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985321) (lf 6493992581253686394892) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777399830) (lf 7895981166252251250712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 9371864819434403758126) (lf 12685058205) (lf 12685058205)) (node (lf 876579) (lf 2056272) (lf 876579) (lf 876579)) (node (lf 3195149) (lf 8707601875600417259542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 9371756723147742019612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528713) (lf 1008911876090298432) (lf 4899528713) (lf 4899528713)) (node (lf 13429734148748914294828) (lf 1130537659237564472) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11745353871) (lf 1143997876692082712) (lf 7305793455477668479024) (lf 11745353871)) (node (lf 106114751783085) (lf 1008893184392478750) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 8707601867903835865096) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118208171532423) (lf 1335368) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 11543314476) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 882790748645785614) (lf 1810525) (lf 1810525)) (node (lf 70927023792239) (lf 129751902421006) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1351717) (lf 963853888912801816) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1008905279020384308) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 747687706351681572) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 101166076067876) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 107763951239216) (lf 1597573)) (node (lf 126455045701766) (lf 117657945423896) (lf 126455045701766) (lf 126455045701766)) (node (lf 1153027620231151800) (lf 8855392017465150701620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 792724802137096230) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3178857) (lf 8707745998485074772004) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7896125283639350624284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 131954281152576) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584177088541573166) (lf 1130533262130511942) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 15944596496403) (lf 864785690951942188) (lf 9445840948013237714992) (lf 15944596496403)) (node (lf 1482805) (lf 8855392005370522796062) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1130500272620437512) (lf 5839052823) (lf 5839052823)) (node (lf 1675403390463279188) (lf 828737103596027912) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 101715094446217) (lf 15033172003) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 8264952088618760306734) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1107970730417373204) (lf 8523603999) (lf 8523603999)) (node (lf 17249067233) (lf 9932767252) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 108864805060676) (lf 2483134469)) (node (lf 7046897701) (lf 86871887822876) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 1008911876090232886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 3228021) (lf 9445525690541763067942) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 6420241643651337650206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 15033172040) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 76974940848136) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 11678277678) (lf 1062957271447371844) (lf 99516339658901)) (node (lf 103916265447589) (lf 7895990184446622285868) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839069209) (lf 1107970729612066824) (lf 5839069209) (lf 5839069209)) (node (lf 17114783987) (lf 9445777875628221857800) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164980977407000588) (lf 7526983234382605828120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 105564793733166) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101313244) (lf 11812167728) (lf 15101313244) (lf 15101313244)) (node (lf 3318163) (lf 90170020102166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 129757942218856) (lf 1543577607)) (node (lf 11611234443) (lf 7895990175650529263644) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 1080981565829988406) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 1071953476592713776) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3441023) (lf 9003074048749571244070) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 8265105231896812109908) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926084186161) (lf 9127460872) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 30238650343447) (lf 918839888039215168) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 11543167020) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 140753999134952) (lf 8707610877302113878028) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 999886538786652302) (lf 783709902878392344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 9371900848231422787630) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 16846258284) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 9445480653445977653284) (lf 11208417415)) (node (lf 97318390292645) (lf 963856087936057372) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 7822338327135587500096) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 891820488761327684) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11879424137) (lf 963856087935901724) (lf 9445615768031868780592) (lf 11879424137)) (node (lf 132504104607919) (lf 7527136360068471586846) (lf 132504104607919) (lf 132504104607919)) (node (lf 7852433429) (lf 9372026976508780085344) (lf 7852433429) (lf 7852433429)) (node (lf 141303419314353) (lf 6789149491433807593480) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 963857191877664902) (lf 1080976073842098252) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655833) (lf 8855355984270085161004) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1130533258372415502) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 6789140487533087719438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019871287591070) (lf 7527136372163099492404) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047258149) (lf 828752501791981604) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 129753378816036) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 130853695766576) (lf 1597575)) (node (lf 2617548809) (lf 131951596797976) (lf 2617548809) (lf 2617548809)) (node (lf 565315) (lf 8855401024664405458996) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 882796790993436699) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3195245) (lf 9445777891021384646692) (lf 42333143932939)) (node (lf 1433647) (lf 7896161312436369653788) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 963882476215304264) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 138004279394384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 954857684640038947) (lf 8707746009480191049784) (lf 46731190542357)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 9002839845076273135624) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 16107044931) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 954858784151748654) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 882790749182656534) (lf 15101321375) (lf 15101321375)) (node (lf 17248952545) (lf 6125057704176870785044) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 134153572876356) (lf 4630814725)) (node (lf 7046832137) (lf 7084324429206577840156) (lf 7046832137) (lf 7046832137)) (node (lf 117111747289221) (lf 116553870278710) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1130504673351368752) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758734477) (lf 3211639) (lf 9002839861568947552294) (lf 13758734477)) (node (lf 105015240155303) (lf 7527046288075924013086) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040648847) (lf 7896161338824648720460) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 5534689829625983565832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 98960878764067) (lf 1062958370958999622) (lf 117110136316053)) (node (lf 134702591025301) (lf 9371729710346070769708) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510157849) (lf 1130481581190922252) (lf 6510157849) (lf 6510157849)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 846763051944411276) (lf 86871619387416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 1008901980485648430) (lf 4362575901) (lf 4362575901)) (node (lf 17181712604) (lf 16845832248) (lf 17181712604) (lf 17181712604)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 130857722298476) (lf 2617368583)) (node (lf 1417261) (lf 9371729701549977747484) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 15033172022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 1107982275759226928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171591) (lf 3211649) (lf 7305739412282139934768) (lf 1171591)) (node (lf 62125695688749) (lf 810734799177547806) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991999184944) (lf 135249057988616) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 1080969474624847936) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7896071249239915102252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415)) (node (lf 140753864818872) (lf 9445561705045130936332) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 16846323828) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 9076590800270807924758) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3539291) (lf 8707655926492527198244) (lf 1122313)) (node (lf 130303739125925) (lf 7527136358968959959068) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094345) (lf 9371864829330008408128) (lf 7047094345) (lf 7047094345)) (node (lf 1080994218402152652) (lf 1044942876092203076) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11812323468) (lf 783715955963707422) (lf 9445624775231123537968) (lf 11812323468)) (node (lf 16174686381) (lf 9371810767442782191646) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319253) (lf 1130480481410842632) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837104) (lf 8707610875103090622472) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 31337759301653) (lf 963886881576763476) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 8855392013067104190508) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 738675560972320788) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 828740402130911246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 8855301930079440338968) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705601592) (lf 105565196386356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 140748495257636) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 107764488110136) (lf 1597587)) (node (lf 7046832167) (lf 6641539521041959993372) (lf 7046832167) (lf 7046832167)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 91269867634726) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3162479) (lf 6789194543922755797030) (lf 9887797112474035109892)) (node (lf 61026184060967) (lf 9371900838335818137628) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 963886874261880904) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 138005084799056) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 11544059948) (lf 1098979471933440056) (lf 46732801187861)) (node (lf 64324987297813) (lf 123155906297886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 137997836746760) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 9002893888271801679880) (lf 16443416757) (lf 16443416757))) (node (node (lf 237595) (lf 6346382606463792283672) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 11677384750) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 1153003976569872406) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 127556637229126) (lf 13221568645)) (node (lf 10920940896786848202760) (lf 7895981168451274506268) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1026932878448541828) (lf 139646433034294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161865) (lf 1130512369932877872) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 3342711) (lf 8560172046994641551398) (lf 112711552966797)) (node (lf 131403519221903) (lf 8855211861385427648542) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528078) (lf 9371900864724097204300) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913457) (lf 82472499068936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 105564055535670) (lf 1071986461069115472) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007709) (lf 1130493675819008012) (lf 1007709) (lf 1007709)) (node (lf 16577896681) (lf 9395896332) (lf 16577896681) (lf 16577896681))) (node (node (lf 8117414155484147122316) (lf 7084324427007554584600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7822338317239982850094) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 13288824902) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 130851950936086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 140753461313646) (lf 4765048839)) (node (lf 59926672416805) (lf 7822230220953321111580) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 17046683702) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 138001057972280) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480971) (lf 864774695835664408) (lf 8781478938181588418608) (lf 10671480971)) (node (lf 4362477613) (lf 8855247890182446678046) (lf 4362477613) (lf 4362477613)) (node (lf 16309215443) (lf 139652204838996) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 6789140484234552836104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301511) (lf 112163272884296) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 918828887084433452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1130537656284774412) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 91268994875406) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 8264952076524132401176) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 131953073193006) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 17180917883) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 9002839852772854530070) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268778629) (lf 3473761) (lf 7231952429390097743908) (lf 10268778629)) (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 99135754491495030974873608) (lf 9371900858127027437632) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1067481769849749676) (lf 1130534361507938372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 10940039198) (lf 1098975073886928944) (lf 3422724115)) (node (lf 3691421747) (lf 10603790366) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 698140414741495816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 7231916385199915925512) (lf 7986896947) (lf 7986896947))) (node (node (lf 3825410071) (lf 14228414548) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 117659287601196) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 1130504671472320532) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 1152999578523009038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682161262724) (lf 1080947480969412632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691389105) (lf 12080185396) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 11140726822) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11263e1883310b2106422448bd825e0302422c41703062112437c1e1232d14260c480808a0b14142a58508908b13b401a853910d621bc4628879108a22f421885bd0e594a061e0828aa4ff00ec040527d8afa06e293dc55b0aaa1462937c845118a017c93747d991861f62250c41f094149e624084bea4ef211427688c510d614ea93ac64b0cc545663259158a4e70ae48e844a1808a128421f461f8c3e112a938c72f0bc922fe0298620909720cc45f47af8f5e212a903d20700f549be428920ea4cf499c03d51c983164722936c7a10fe1481e9038844a4d700ac90052698c5a083a933c7c310662164907462188321884286844ca4cb0aec8e8427f87da168c0e8427184fe09c41d75263a332214292ec85724ba1902930c5550949497e2ee86aea4bb21e444a5201882e17dc27584308a431084900451f8a3e154c290525b89b2147292cc7030c16179292bc4ed086145be20f916ea433010400c808b24320eba92ac0630101494e31a806708ad1f3645c87cca4a3002c00481688fb722843ed43458e6a05aa1a0c34507260d02927c1a10eb2161c1f0876b22be071a926c575249716442d7519780e6465a924c1610b3a147245bc1310afa140a444c5930b651cae2e4872b1112231445b52478b3e1a6c3bb51a187d64682922cbf724870ecc1da8b4482df06140c08f8a82d705bc009816aa48349049218fed045a4092921c23104723f9a920ced11d9608bc762523f83be010c0fc523d890212ea91dd23b1f1605fc7c0523b830605e47da46818202050233ec6810b9a19f2404c8a910112036420880ca473091415752378c1e080227ac4f50ac9074e1cb83910b2e074a06fc0df004148d62e585cd0d5d48ce3cd85b4a463181c2508680a447155c25d4807a446201a917c607230d48b62cc8564a1f743ec87e86b321f1488e46388cc825704ac911421183c218dc10852298a9248a2915c5930b5e48a62a684b88b6f107c2ba8577088516d62db85490b6920c646a838f108220c2913c35b244b233c410c8c11041488e2be83fca3470fa48d141bd834606f2910c3e30d5d487e2cb85aea43b136c385521b912222b646288aca4330ca40a0521783c6093c01047718ee21aba90ac3e30815484e06b80f8a42300542f2520f8c4a112e20c844a8ee70af43b986aea41b106402f844c8ff71fec458c8a11161482e0f086330bc9482631980650419481e46287bc90d321e44344d8da3f6218a427c84f11861eea18cce6706323632902c0610975480e20f9201807e1102382c5e50ec21c142b2518f83ae463c0f751ff87a20fd28fec3b707ed10be20b842e888f106422351fb9186213a8fcd1f923f640041098feca3f708ac10f8fe2a3f33f9480982191ff147de2a88563094d47d603091f380ce12ea8f8c073097547be20b85ed08da10ba8f6c5930b5d47ae0808142a3d3168c1f6877ca3cf06841ec814f038d47961f3875f0e5e1e443bd51e38b560fe44408883107907460d281d0a3c30f9c3be51df991633b43c28cf08297121c3b1859f0d421df41ce8656828b0514005814a882b077c01e860d066a07fa209c4150722104a3d2c04908791e8e00387a50f4547762d5876d23b7457443d51d985ce460a3f0c8c10fc1475e1f5877ea3ab180421d51d38c06191a3e0d1bb0f81083e0f0820ea3a30784316820ca39f15ec25551cd8e3e1d4a8e5c4210c56115a436c049028d1eae3d5886d0a714726080816c8eff1d7c3bf420983c208228e3c41f0881471620f81df009600828e1c4d90ac94706303849f088522ce2bd85648fa723143e9489f9186227a3d7c7af116546fe307804b087d46f643c884a8fff142c29c47d782060eba3d9c7b30ffd0ade3d987d6812306a404842b3856e0acc1d751bb914221b28dcc577236f120425351b5872a0b2a8d2c01902e11fbe8d287eea3671a0c16551b18c6e083a8d7c1e1042146b60838168a35704040b451518af245428d4c0e70595469e1e481baa34b232c43d413b827604ac0104135824e04d401041bb8afa06ea8d1c5a1034a039c0e95191834646428d0c75f0b3e1ab43be519f83c218e4108519d878610428cdc8490fab22843ea4899917222628ccc8c51089465e31c820ea32b226445c8846a327231c40351918afe0f0c0de518f909621e43fe518d8a72462e42288c510d5454e2bf9152a2b317248ac88428ef31d7c3bc5189908a231444851878c9e19e236cc8a50db1461612682c6919307a47f348a59192232c45248a7827e10dc28447b58f6a229a8c1c3c10815456e1bc915aa3031374010517f83c607941d75173849a0a42401c3cf22e51f9641b87a1918e1f92125c7a11006092a8bec3b516cd20664638818a2f70edc5445179849a0f141d75177878e04bc1fe5175837a06e41e38146a2e70bfc1ad5171826e066a8b7c60b088145b68aa83fa907f23541fa87b98f7220fa443c7a1110e17228b5c8d1102722a4409480f9196203a8b4c1010041459e0d281d2a2cb13642815163906a458646587eea2bf234c3fbc8830fed457646588c8a2b70efc20551599186221a8abc3f922ab23244658834a2a7068c05f9151879206f23dbc7b70fd506ee0d1813103750ff60d181ba87f70ff41c183faa29f067c2b683b7036145360d0858907a6071a8a5c36d079e0fea8a4c657075215928a3c4870971) (ReplayFast.packedGroup 6 0x4d3e30181faa69b07ec0fc85cb001246ba8c6c18309da00d48c68430a697180c9a4c03d03f911063008440a2d301a48b4534782060c3296ec4f125b90b0e03582c2a68b209c402826aa687009c2399314a683010c0fe533f8c1a07ea99ec6010c8d13f630784fca66b011c99a533b808e183419c81fe8cab011421e42558caa095299cc10509c94cde19a81fe89fb012c8e344b5809213f2259c4b309694cd63018691866607fa347c68f0b821a4295fc5fb257d4cce2418656a66318ac32352e1a5c21eea997c073041d4cb6316820a85674cb410785cb03fe0c9c1598208a65b09e419781f8a657013430f884f00f54ca630681fea64f152428e53258b9607f2991c3c522e54c8605b84a8a63f0574085531d80ca49a298dc60303f948b626c922ca63315ec94e53178aa616ba98ac4ed08614c4e38f8504a623183c0ff530f8782102c986c39d05214c2e30781fc908317b4420530984f607f2983c17910ab113428787ab8f562152982c03d03f122a601a841701fa22a494153038b3249e2980c5a103a14bfe09783c7117315fc1fe44af903e0d6a254c4a90a9a12ba439c6730de90b0e16188b8889b0174226472d8dfa4804396887310914bf601884930b7313444328863233247ec2dc52fb8aa6156c25f52f99122190297bc5590ac612ea97ac5fd25214bce22284bca5e3175433b408b8caa022c12a484190824bbe8c48640a5db0f9420852eb8e3e13fa974c57523d9462e24891ee8a7714ec8c5842ca5cf15dc2d652e58bd21b243205277a4ee2102971c17f069a14444f352e1a3f6017a96fc5a322cd49660189258a5bb17dc21852db8a2241ea3d3c7a701954b6601f92d78c0210fa96ac06701014b4e34f91aea5a30f940e652cf8c66083a966c3070215230e461908320ce087c83847a78f9a1e9a965c5550b5d4b2615d9208a58f165c0e7516f8c0e4a7227ec4fd22dd4b1603391ca9103180444084bca587121404852c18b42073a95fc493085d16e62dc842ea57b17f495dc6dd0c8d4ae63188456a53f363426a528788ee3fb293ac25b06261ea292cc49323dd495e3ab87030ea9486e303843ea433154c2ad84baa2eb12240105149a4361c4a32fc8970cbd232e0518020918f165c8b348c58af206e2461c8c320ea086c83448c3844608d483248c1a3da164c95548bb857622e631991ae915716841f6916691531f5400348a78c72115a450d1ed0b264a7a220c41f088122360d492189117068c8ba48838ec64522440c627250d21e635c927490ef107c92c47738dce1dca43ac57b114d06c60cf81b0838b06840e241c9834207220f7c1d703dd06ce0cf81b2836b067c0da41ad833e06b20d7c19f035d10ae20b842a885b105c2164433882e10ca401c3651005072e0d081ca838f06840e347698eb21da23b7c7590edd1dae3ac876a8edb1d643b6484188e2495a3fcc8410ff11fb642087ec905b220c416485f91062202419c88310bd1ec641987b08f9f20cc3e747c390661f0a3d6c8790f59215e43c8856900322a4400485b9182216a40dc8c1103520ae463882a8f53231c3d4482f919620ba40ec8cb10390c16450830490e7228445d48679172219a3e3c8c50f8d1e7e461879e8e0322ac38045c9911a1722438c88b0b91151e43b8546905f21c42a3482d90ea151a415c8730a8d0e3e417838e905320ac1c74815905a0e3a3d4c829071d0c1640a8304800f1ea400347a78f4e001a3cfc79f000d1eb63d680068f631ec4003527d8bba19e2929c1a324f9187e02c861ea48f108492948bf88ce22fa91bc1df246d48260f09208a43b1d8490e520f8ebe491a02fc05f241d1e9620f87a4a3b30f8c8ec51e18ebe47828e0c41f2381475620f91d4a56f01bc10752b58c5a474a8a8c1a322a1042e0d3810a8e171d84385425583c609523bbc75f0eed1dee3af877a8efb1d7c3be420b83c2082a0dbc1a3036d06e60d181b8837f068c0df420183be08020ffc1df03fd07ee0ef81fa83fb077c0fe443d883e10f2221c41f0885195e3b1865688af108422b430d83ca0c32272c42509c907e60ef81f8839f06940e741d5834a07520e6c1a5039910fe20f843e8877107c21d52b380de46c2947c59f251d4a2e31a928aa56301bc934527380d649ca8f4c75f23d146fe039919e8bb3107c8df420d8042176410652af89b21462956c15b00410a56031818d01010a3e147839505294aae2a684bea55304340ca52a7a402462c29d52a58d66190292bc03524ad4a8e06e80f6a543152494fc54d0975128630384a08fd71fac1c78883105d4a7624084aa90970d5442551d78b36475a425c1590fbb1cb442587dca537019404052998ab6148a94bc1e10c6e082a8d8c1e12361495e20b85ed24ad4a563f283f2889b106422644f9890e19da27ac4f909e910c620b8430842301bc10852938c32112a070c0e100411136287844c811b02342b252918c9e19da947c6ad23ad4a3607e817902b149fe0c7927e896b12d42b2528b884201c428b8456a51315ec2814005800a032a220c049088210fc27c84c0a3bb161c8ee52878dca191a44bc8c5112d13062408564897b12f42aa84c0a50b17dc27887128f93230c3e4527584c217cc24b9274904f232c413838ea50703f40bc84ed006a04828cbc18109de14e2224c44900f519ee2fe864f0dba19ea2dcc5b90895)) (q (ReplayFast.packedGroup 6 0x4b4e11482331bdd392623384731cdd389e6d682371a01387e2b18559097138660d381a3008e050a6fdc64f241537ce0b8886f0a31360e0f8828a9af7014c0288e3d10de38326bbc239046238d43488de89ab31ba433b4d51884238f420f8e390ab215442af874b0e8a394c27f8e570a3213ac2868976938717f432349238ece327248ac5630ab2189c31584b8913b175433f45f59b5a17d46e640a1810602822fac39707520a4448a85f5113a3404491803f1b7215442b1803f095a00ec01e8261092e270c6bb8d830da22dbc1098d7b0c664b4a4e1c03f007a00ec6a881a3147601fc4e18115022e2cf438f8b6a9aa3068c51d83970aa20e942af83430a0e2cf408f8b6a9247158c2a88cf5007e00f401d84ad1246354469c8d4b0aa2157c28084ed16d5350e1148df6913b01dc07d489b8e320cfa2fac3a9073e17d443cc0dd05951ece3d9804b007e34123d9cd15007a37ca2fac8790bea1ecc6828e99046e46bc3168df68f6717d443c8e99045208ac8d7862d1a4117d669d85510ac6245401f84ad072e0ea414888791ba2248c01f86b90bea37cc24b8b2b16de0a7c6fd8de48beb00fc11582130bea125c73b91d11c3117d610985f500761ae43258023034628ec3318b6f113a1ecc03f8dfb03de270c08a8d7a90f337442a885630352069c8e284ad122a00f4011839707520a4443c8cf5043a350c8d7862d046e355243cc6b904c2356424b85f310f22cac5b7889b053e46f42178dfb1a1211bc70f4dfba35e18b437a4d599a2a087470c91af0c5a08dc73b420d83c20832491c92328863562491c25d04c237ea48ac39707520a442b18551124639246a38e27095637a413181a70352245424b94471c71389e1cb83a9052234f2482c25f120934f60d381a92889248e713839707520a4449185630aa212aca248d430426087c69e931b1aa951260d381a904c224546a88495238a387c1098feaa88f107c01085d3087d51160fe81df0ba20082739c3d307ed24560d381a9122624540104d519aa212542488d4a9aa3354424b8e729d333a6410982291a113a666f2821d1a0939ee73d822b043e379273dcdf70426388a713c39707520a4449181a70352389c74c802103be39ea74cc39707520a444918e270f5639ee1098dfa9247158c0d3855103520784010841f0ba212b44918d591cf607f46fd4e7b883e39ec12e891509263a62491c5510ac6107c256944504be248aa22c5d1083e51141308915092e07f46f9544583fa34f2482c1a7035224144818020a887097c69e47ab8ba207f2310c50d0f561882a20c33503f550fe04e81b2a87b19a433785e4a877181c30284fea8730f3c1ab83f7286f208441c54358ada4dd2a19c16502ce0082415c5870eb2067c2b6882aa86316740b081cea85f16740b081d0a85b182c25a91c7070f02ec0df426d8ab6155428e426984da0e1c134542ba2ba45841f0940103921a0c06184c2a533166494c84c2a49f1c940a6924e95ef161c2c48af6a853035c22884bca8330ed416a9418a84f1774391542587d60b3639a859b0ef50b26166839d0591508e2cc815d0a3950860989252a7fb0f1c9fe541f81ba1a7c17882caa83b1e3439a920ea8371cd49475419848a09aa3c9c793282b1a74a0a541782621402a0ac3eb0ef9504e05a81b8a8231384085540f88a248f2402c80f10094f861bf93e0a81b0efc1bc840ea81701ac104540985ae091432e809d04d5501e12282050555501643784bca8071a14a00c3e10b1e1db29ffc3e305da102a9fec12f036d4fee26486d8a7f318240fe53dd87c64f7292fc5d724bd4fde2bc91eca68b09149a2538585ae4e129a3c707268d4896912876ea367030c8d953f5904e201413353f387c64fc61bd840ea7df167c8f053ed80de08229f5c60903f54fa610282a8a7cf15e444453e58aea4d829f1c79123414f861e1840ea32302d48c853df87c60bbc20853dd85da456a9edc24505ae09aa9ecc48109494f5e1c6825906454f5634f80dd097d4eee24493baa7a719c433585e4a7a30f543b553cf86e247fa9e6c0dd05894dfe3cc937e85eb0bd420953cb879202cc0db8123025a4d542a6807d0042485c9cc80ed01214aa60a692a8a79315dc2d753bf815e4efa9e3c24d05d2037435683eb05954f163c085b4a7870dc417283f4a7831a143b653bf814a00829dec78f0b694eee0688090a773155425553b78c0e471a9dad2250ed54ece3cb85b4a76304dc28153af90421fca9d6c60b087d4eae319820aa7531a741f582c7274f01ac16553a187924e829d2c5950b5d4e8e10b90a6a74315e49aa539f86fe102a9ccc0b3036e4e64148539da72e0a2a9cdc3e70f220f041bf840ea7330a2c09693978c1207fa9b3c3c105ce4d9a9cac4d90a354e4e22785e4a72308141ac538f816606da9c6c2f527171e649c4c37f08254e1e09b833ea70b1a1436c53838ce602dc14853818af22a229bfc37b08254df61f3879108214dee03891aa8db31b643b6481585fe081440a937990260aaa9adc3e926b54dde8af81c8a6eb04540d8537387460a329b8c4d909fd4dbe1ce828ca6db04f41fe536b905a234a9b4c2ed26cf0f8c20853658e521daa9b1c2ff104d4d862c885b0a6bf0ee42b7809d26bb047c0da535b81b2231a9acc5750b614d5e01e8080a6ab02cc0de53538092486a9a8c04703f1) (q (ReplayFast.packedGroup 6 0x12468a81c30e591ffe02e87ff109a3754443c04727f121363a2818b10991cb63a5872d1a5521362ac855f034a46ac0b580710a311ffe02e83970aa20e942af8cfd0ffe21146ea8d050e960d0c695850309de0c7c608484580964fe23ffc05d19fa34540e187ff0e9637549fc80090e7e344468481a7034a34bc0b8834b0c46142c42247ff8386017467e8035082e34240ec86eb0bfa34ac2fb92011086212445887ff0e8a34bc31186fd250a221c18f86491b7e34123ffc05d072e0e946ea833f0f8309f49a741c380ba116ca398d18833b373402e81a7034a22fc0f3860927f209f40238009004607ec187819d28c61ecc6908cfd0bda11c498a84ed10921f548dd928319fe05a40b881730ffd06766e688bf0c1209f40fd830f128651049fc804b008e141401180090086079c168805d0ab20e7c2af8d911c4e46c445d877f0a3a25d43e0819d1ad6358c6b88d6708fa070c93547c19b32365c6b98d9d1152366a0cec19d0a223aac7428d8f0bda4d0c0e1d19b250506760ce81a3034a1f040ed81dd123223bc47e898b077a070c3ac93f48f8321346c787c11ac121360268505034a33d46c38d8b1b0234e423e861724d613ac39684170106213458681550f6133d63e08d551aba352c454c47d24d61bf470947c182fa013404188a91cee3a0423e91970f8201ea4bac5590abe147401187b319fa33d467f8cf91a5e105c94184ed01fa020c02a85110fa225d43cf48bf9bca01746da8d911bde35d445f80731d16143c2338df7005205f40278448917f01746da8d911bde35d46fb802902fa013c2ac855f23623aac28e88bf0f7601ec23388a71d1522fe8fd88bf10de3a2a002c00502b136460d385590abe069403792b31be535d61188da0928701746c88d75128637226bacd111aea34826c8c05d27f2364400488bb1b8536466c88d211a12088c6884dd59baa341468482151a21388e06e80f29b8715642b18e27097d36d66e18db51a41384e3d792849bdf36641188d929bcb01746804dbf84fa19e26c8cd911b7d37566ea822d044237926eace13042e37ba6e4ce61046237ba4a1c2391285370e6e18e23042e37da6e1c225046237926dfce61044a384a6dacd09043234126c8c2390442388a6bac22f047234124a1cd21045a37da310c6eb0c411ff6304828903f9188631689c280bb1ff43108da70c5a017433dc6eb138501763108da700ca01746d685f51baa19ea310c05d1b6a086c10a8620928335f42768e3890f3069c0d48941128600823fec05d1b6a372411782350c43368469d8dac80bb15642af87fd02e6063c0c68dc3237a07848d8945f0a3a49a445388791b2236fc6ba8db91bb2017431051bd8ffa06342ac855f23ea46f4a2792c4a3eb370c97b80e901da17d26e1c06100ca019c6e191bda8b651b469d8da09b8715642b18dc29c3f00e40404dd58512515a6e1ce7b098534ee01e93f88ffb47d4011803f007a00e401d94710bba17342ea8e1f04ae19ac69d8da11b7217ec6e18dd503de1ff48de92590c8e37226eacd750aa2157c187831f1baa14043914e1fa3ea00e470f5471a3ea00e4a388e1f9c3e158c01f85510072129c33e54738dd617f49985471a3ea002401c85f5007e158c2a882f305ee129c8fa803b007a0e5c1d286770c0a0d0c1c0546f834e06a42ef85e1004151b66d382191b9147d604085630ab247d2a35c5d50cf14fe613e93f8a66f183499b546988be112aa33c1a7035207840398020a8cb030c25d4e27857201ac45d8e26a38b163c0e44e278ac61564a334e1f8ac6156471391c51c3e519415c9467a37e12e2a32ce1f238a1bac0769464a31319048c49258a8cb3404a31cdc9044a369a70fd1c51c4e387a719ce59043a38ca715ce4d043a38aaa30d16307ed387e2fa806d1c3d517672284691c7947ce41b83f2a3e3202441d51c5a38a389e71386dd0dc217d42b1855923e634048f89452a3e7158c2ac91f2a8b736b46e4821f1b4d389e37086dd0bea01ac0308e26a8a7514c70682371c45514e10e82251c894aee5de8c6d05b238341028c3ea38b158c2ac84bea33f08cc7094e7b802a005c313944c9cdf17f431392ba90f339bc23888789cdf39bc2328e7690f3116c74545f58bea21e416180f690f317d41d4839f1c3e21e48cf4915884212e233dcda1044e36d22fac0fb1b5a17d41d48397073e15446e191c50516516c33d82c71c3e39ec2fe8915258a191ca0e924b0dd21044a2982df166e2cc43c38ddca8a7158c2a8892717462eaca2f84c5094e2e9233dc67b28ba514aa2dd1c51b5a39eca2d8dad1ba3369c14f8dd0a8a712dc6df467b9b5a0ea41cb91c5051617d42b185590cf6174c2f084bf28a639ea33dc0fb0cf6517e0d381a9083e00fc010467b9b5a0ea41cb91c5051617d42b185590aa2129c73d867b097d517622291c51b5a387c73d945b8bea193c1cb83a9238a0a2c2fe9452a8b3178433f51c59b8606a40d391c50ac6154425381df01f600f401094591a7606a40d381df007a00848e28db9092611644af5459884236faa2bc03d1a79515636284d0a8a71b7433c442da3321e8c089842ca8a30a2c33e544f8e8a1472a26c5fd074a157c32785e50e961d14385544b83be0082a24c6dd0ced389e7138dad1a420874711544784663982a22c5fd25e2191a310c4ed0c41510e2b185590985) (ReplayFast.packedGroup 6 0x4a409c8020a3771f941fc519fa2c607228cdc3d107a62b3a506c20506d6427a4d9ca0d02ae26ca8cbc3a3072a0cf28b7c12500413d964f48c4d02a22b9a7aec3090e15384e7098d429d570cf419f8e99808e07f2745c7b510753a161b5900c9d031cd48eb4e7b890e195a73bc30700410aa6154834f038939a62bf81be9cc3156c25c4e5780860d0a71cc2c71c720b2a729cf4104323cda726d0431fd608647ff4e499ebe3d7410c8f649c8b0f4c1e78ae69c83010c98d4e3187a238c271ec20306b938e6035820e9c6b1f941fd4e338f1a21e2718c3cf173538ae18483ae9c4f36441a14915875e45fc12885e48847108c48a4e0d83e60a3a703d46123cd37de8b183f2803300640b64df38b3e1dda6f7c065041137a63c091a09bcb0e341554dd583e20a3a6e4c327075d370e09e81be9b7f1aa42f24db58f1a46826d3c251266536763dc83f69b3705340ca4d9980864c22699c3c71a65365e0ab858d038d365609b85049b270ddc1fd4d9187460a4a195c32b0525363e08682fd067d362e34a86990bc9361e1e383fc9b03166425f4d7d878a0bac0f9824d051935ee1ef93849aef314c9e54d7588b24bf2396c75923b91b663c286d8806700cc3964d7387724f5a6b8c47124ed33d63058cf49ad70f7c9e04ca78902329a693c3e512851cae30a872a8beb349c2fa4d6789c2508a6b1c4d9282d35861dd93748eb70bdc9c1402f805e4afa380c75b0e010c160ee83048497076c1254d5d877a343267ec58f19f933e61ed8cf89aab164c93c4d518b264b9a426c59f1099352e2bb929c9a8f18ac99e4d43806a4b7269cc3c926a934ce2be936c9a5f180c0ff4d2b878606ea073c5a101cd349e21094669a43012c98548a780e6229a68ec04b246d34561f0916122ba345268cc3e5285d34562c78cfd038e1c940a6851c9a2315ac26485aa9a1b15cca1f4d098ae64a54a1f4d058b2e16c2680c57307ee1f94a1f4cff8bb212841454cfd87c21daa67cc58b26c933d621d857f285907562c7916122ba071c1a6876a81cf0fa407381d4999f18d428a8456994f45bc2534c5381664ff25ccc0b528412c360a7914c93cf1a743c691e886a345743b687690a860d4441349e586d60fea4c6c3c70375262e2c68151038d25d606d80f292870bcc20849418186072248cc5a111fb036c8b348efa3b61daa36cc3d50d0a0b7436c48bf8b460fb43bd48a98a92154c443c71f276121e634d91e890b30f149b9833c909b1a9c39987768fff1cd43a847fd8e6a1dda27ac04909ea4eda3e6c57f03791f0e35085e48f670fac34e877887131ccc938435f87da168c8f4877b0d2e49c21aec35f07120d72396c4ef063e0482395c5e9254919ae96285990c02148496c86498af6136426045f58c0210fc03991c72396158e2bd84812459157e0318101031205b2012c1a703520092289c0b70ced005e00b9210804b077c02180208047373401185131bca514c2af86210bea01cc2898de50abe18842fa945300d600922afc55f1c8a08c46f4455f846e350a012cde50ac61564261864f0a260e942af94530c66192495b866b046e08a47458d6b1b3237dc20c80530c1218842fa8d55002e00240128083241607fc0fe8333066a095c6c3870b01fa4a5c14b80cb0f961f343e387a310a602842e294690916176473b466b8a2651746ca8e3d1c8a35ec11886191bd2112c304862110b217d46a387c30012009403d8d7702ea35f2324c649047208dc71a4649a88e3912289c6490c524af428986210bea0174680872b0cd601ac03994428e571d14324c5130c4217d402e8d010c92395c119821d1cd238c473d862d0e5519ee1be816a8c9319241cf85590c4e1dfc28985fd0c4217d400481ff00ba3404316866b066a4cd43138e2b07520e7c163862b0aa2157c3a6837b0a064edc7198e490ece4aea324c5130c4217d4004931b0bfa07fc00b81df074a157c33d83350c911cae1d4839f00d60b2c105467b8bfa144c31085f5001207fc00b805d1a02077c1d4839f074a157c335806b04160b2c32785e50e321c2a335c66b233e3832335c21d044238d2324c70b0bca19ac4e1462180861ff2289c05d033a18b42898d0d1a0a4ac402e82271a221d346998cff0ab20e7c2a8855f0e8a1474697877b0a22270c36e8d1d0b5a349c2d4876719c9144e02e819d0ab2157c2898de925a64ac46c9874d0e8a147470385111c1215642a88feb0b5a11e42d48ca68a2708b41148e350cf618843a685128c430ea41cf9297274e46c2289c39f0ab219ec3be8e591c9a4ac46ca81d70c5a07842fe83a50abe395c310874b0c3a1d9c71e85231ca61c2c20c85130dfa17e4324467b8c5a07846a8944c8c931cac4c686490bc9188672c85590e96395c9588d950aa2157c210807328ce17d428e8045008239044a085110b5216b427f8cce833b3a647068de9042e3432011cdcd033a008c310867b1b42085c6d3467b8bfa09f4375946b0cf5008e3108022838713ac608402380ba15442af8d090ffe33fc0118cfd02f2070c6888dd5032e08541a493f9108a1ecc28084ed13c9070e67f8cfd02f234242ac855f0e8a147469783550a22064c4f3402380ba1ffc67f8d090dd60ea42ac839f0abe221c6ea87450a3a34bc31183550a22313c01188791cf6349c3bf8c530d0a2e6407282ce804701743a28d2f0046)))) (q (q (ReplayFast.packedGroup 6 0x48961ed922506c150e617f8365287155263b0830b075d46ce8b0915d236553ae2c594ea9533046454c554786ca315aaa2c3f90fca5482aa1c373295e35829cfc3e5273d55062e586aeaa7f054ca9a552daa5a20d2a9ec729100554ee1e783d518b10b3e8b0915d238a50040618683059d54e631585e49a1b4f6c8fa8d0ca97752ec5cd83db17b954de18b826485831e443bd425585820952a9ac3db0e52489c67c425984b20e3aa99c28b2a631824158552f851a34be0218d2ea43b1c5c90e552da2c24712158c03d03fd0ab6158838b055954ae301828e9ee308b47b855298b32496aa93c673263154969c89437a86e0fcaa91c71b0ead54861dd8571023e06c2a8fc3cf07ed46ce1f091b2aa3b00ec0a04d9787b2365a924c4d92491546e314873aa623012c98855198fce206c19053af82ae16341ad93af038d103617783e30819545e40d87f2aa2b54545f3837513d154561b7836713bd544ea898be706e230baa89c36706d62fcaa88c71b0bc94ca6148828d00864ca2a54d4a920495326021804106751c56a26926d1ab91c46a6488348b7b1c542de8710aa1f0ed41334dbf8d4636fa135c3b504d5543632884c2aa1700240a1550987b607560ea87e2aa0f163c1f081c6aa0b0f840ea51c587c24712a81c3c729fd5406a76803d067553fe097934127f9527e356949ea6e70fdc8b1944c93eb4dcc617836f13e9527ea4f82cea9fb1a7c93c54fb84463bea640c52f190153e630185ff0681510e2cc9442a9ef054c0a78b14a9eb1a0c06182c8a80b50141644e578082395aa79cd9d0ed953c6243922ca9df4ebc1ab5377a8020f842c79376a9db0ceca6981fca9d71ca43b754e9a9721db2352c6a50d561792a71d15d29c6539e3419400a9c71d641ec81a122c245748e294db0186538c41354e5824a0cfaa71c2430595538607394dfa38601bc16254dd8af64592a6dc3db0b1e33f41a981c69c571d8471554a78082010c1a051c3a94e0b2a7a0c57b23853cde7688ec704323b12757cf371e8208947574255811e09529c2d38529ad0e1e2bf83c7070d53662708564a9af0ed41fc5393897e12f42439392827b1c7c2be813ca683534c9a0833aa9ab1a0c98154d38676183419f54d18cfa4052a67c7250a455336038816c827b04f48b254cb8fee0e3a419c7f30fc2061a24ec8330939437e86c90df0d7a436aa64d15d19f9531e8fa826aa98b1e0443c435187be203c1a854c380d205a23cac3e70f2953061228264a97f15ec25254bd8b4249e2a5dc3d707be3162a5cc7b711a552de8fa8264a96b08bc85354b387ba0f7c5904edb9dde3b6c1178ef4a96315742a785008f2b1e549385477a8ee3b2c7fd8225204952be3f283f6a95715c4a55549f90de130a9d1c15f258141d6a4f907527463c12a4fd49f044a08c483254ad8ae20edca55c117036152a610c8ffaa94f1aac10782c4865b0e8c196828ca94b0f1419c8289037d528e9b7840ca9433c24857821720f9527e76e82191dd946161e281f12309007e007801f028552761f2840e8c6718cc357549b954e1a145285499846608dc10e90b2a92f086c778549581be4b02a49c4df0e621c647ae5491a7a6523e73d85e4a91b1ab4167533387c2163c9999400a91716344a054898a9e361a8afc3e122bd521e0a98fc0a02f074403491669ec33fe47b082a7202d5216a418d13046a348aa41cd0f1c6e08e472344f9897648f427c54819c6e38441108d0ea8ff166425c542d87460a2a75ad42d1df539862cc8e609d67081462a4eb19d623acc1178eb4a8fb233467c47c38b3e21343e1877ca8f716341f08cf902ae4ccaa3cd479045a08847f154799d8e08547625477a8ee088c1108ed0a8ef400411c8ec6a8eb42ec77d822d20dd51c61178fe2a8db0dbc7fd518580720a2a8afc24d058a4614061868322be4712a34c1f310b1519e9d59463a52e1de2a2fc065041d457e8af9400a8bb13ac88c54578b1635aa6bec6711af90d66407881d05561d9c1ac5453829a07426e1c57d1b85513e9d5943ea89b163c8f354478afe4a72a21d2190a35510694b91bf041201bc28f543fa37e502c25e542d9dd6086479754238f1a49c29b9d37306d627a29b9c36d18ad4db69b98c568ccf1c9467e46658d064db22ddc6670b761992a0cc599114d505e38f813706814f5e317873aa79713f42544d91878a364419d52bb87da4aea9e0d161106a4ee61b583f2a76319cc147435fa3d21a4c1af4661912e1982730ce610a354e9e24386a10cad4e168f8941885530aa42a081c8a7071d7c67852718d3649c29bac59f24f14dce1028bdaa6db030c93c5365808a14029aac171032d36766ce88d4a67b21bc28f5333a2be071a98ac83707f14c2e0f28e76a6130bac12683eb0d3a1ecc71c8637230946cea0091b323894bf60b080e6a5bf15249dc52dd8ec609441d752d3878a07cc38e833c855306848b0880f0552209a1a8c35105554afe1cd8391067d4ab60af92aca57b091413352bb81be4b7a734c0bf1cd14ade0f980e38e3a0d0206fc0e301bd4a963c0920ea50b055c2c683f322c6071a93bc36b242149c62cf877c916f136445b40e587ba0722070c0e501c145e60d3830722f149ae38e8752a46f07c40998340870f04e41c35211840a3fea900d41923eb20243f451dd80de46ba8ebc5810ac946568ca8662a37b) (ReplayFast.packedGroup 6 0x7941d1948eabaf1964011531f89c24c7aaeac5d908761e943058340aba73c0c11090a4aba317fc301833ca933526421e55cf8dd212949dac601238d0d861ed93b506c15736ae68a0b0a5a3342ae6c5332b97149450755c98ada15ac2b48a8c9c4f012c713432d878a0cb2ae3c3bd05be3422a4cc3c7027201140db4ef5a9323bd410f82351ddd3bd6a4c8ef504363c42ae2c37d03350ca61e3930b067e0cf40ef91bc811f0f1c0d1806d084206dc0de83290a9e0ebc8bf808f237937468cf8e72920b084428c4025804600946d68da11ba22412ae1c39b068557061de9574ab7f532406055bd95de2acc6ae8a22ab7702c401055b9a0263fe4111900ca8b3174ca2c55b78c124d2298fc307263d4d9663584c518e922762e5889c827f030409f9364ab6b0f4c1fc55b18bb256c2acac3332b2956ce2b6856b152552a6a548fe6ab63140419c84fe922b0f1448a55af833606640928170ab5b15b42b48a9cab570e443bf55a9807203daad3cc331b2e32128b7c04122dd56963d08d5cab47131457f55a1801a0302acfc607087555fe01d916f01014b8e7fd821d1d953eee7dd957ea33f0edc1da8a448fdf1fbc0e3506987a6467a6e4c32f1b913b6e834959f25c608641188edaab3f41a411c82231db54b8e76f822520cd41a683492e3042a08b476d52e3a166085c7885069a10641a41108ee49c4f0f1402280491c4d3ece80d8fb325c64032776d59f213e429c11c8eecab3f567c78282231df9567e112822121b55676183959c8a2b1454259559d824a042aacdc2151fc956662b58b08ab2f0ed448f55958bb20cd428255938ad631d2ac8c3c7034639de8bf8e77075d563e150829d2009563642f85aa8f9b02d43e6557f958a0b4c5595575aaea2d9aabccbbb0a6e275aabac537139554562c483d32a2316ac3f781c893772ca429b89baa9770f5c9c8549b8ad615a465e51e1816603ea80bc54b02153eee16c82df155d3ace2ad84c28033004400c4d0d8afa34e266ad52124da365a62ac0db28612e6e1ee81a1202d072e2c6815703952e3e38b95109643120405b91ce960b35743f294d6900f4f6c4038d6a86230f442c787850eb20b8c1d982451ad6233446a91932aca1ee4a87831107e92b9e1ea83d31641294606d88aa9287027432e8d0c900b307c40283e7128620148d0859f11fa0f9ca338a510ef60b34573837f160a2c761b38c56960b4684a33936d1ff52b9e392951502d626cc5c782db15ce3ed42018fb295cf1c942078745136605ac7d88b9b1f764fac10c8fae959f0f744c54abd9fce4d3c8124a51900a46845ec859f23c223f458e83dd07ce1dec392868318aa3acc1b382ff2722208c4098a411706250e1e0894294830b4c5284805983e33c452083c32936335452083c311fa46449b494bb159e2af41708804959f2f6c0d08c572ae62e12402cabd159e2b9c58281e9077229c4122865d100955ce1ed82e107721d64aba552985e6467266ac75914820f0c47e9191163a4da40d083e117b2315417f8cd5293702cc17981b7233a0e7414594078522011c9cb4cd5aafe2e0c1dc82d3048a557c9fa4aa7a89a1fd4409868505b608146f291c89483290460f4a7185c21a14a034a51848a0aaa520ccf1155229049c488fd2a2a315c50992ed163d290667888fd05a20bcc17694bb14561d645538a7114822944a4d83b92ae52a9e1768bdb11fa0b4417982ed154e28aca5d8b850d0a0eec3ac8245102a315a553d4bb145633bc5538b1d17062f6462a87590776163c122836705fe559441387f1103e1f8c6cb81c727225484670814d0e4a54a466a55179a424faca7bd23f095120164028266a93b07a45c254278d9a3faa976c2ff022a4bb48e482172af14bb617f83bb022a5134a8b8320a3930f840a791c884e309c497648fd8b420f9447e51c9a9de513280bd161103a209c0e282a306ad3ef630294270ced3d9617f9564983b48fc9a881b6973726cc60e8fc31f761b1c7de4b8f971e2b3c5cd958b17a126ce4d98f649ac715f46b14f798afa06f2186c30d075d26cea7b89b2983b284460e8c55163a338417f8369275d3ace7598bd89ee302e42d1c12d036d09c645f83c3293a0fb42d181d1202e22ac8f481a30ebe0c341d7825504e206dc16691c89edf08547f54eb19d6208e47b847079ede3de41188eb080bb0174149430d820e1c1c186558b85fe4ebe1ec93aea6bb0eec2b8935cab1308246f7806f032128ae0cf81a11455561e2149130817715fc09680ba907f20fc67c53878e3e4e1aac2c1572a6939a61e48e68ab070dc464554eb87b653aa54cc115153156061b39210aaff07a45c1557d994e19e2abdc1e91fed55e61ed858f029e20ce41981c6aaef07a47f255758d0a55ce1228814864b0ecc1925571808e0a2aab7c5991a2902ee05d81b8aadb468c58f5547aa8e307a03ac45100e955ae398873727a555a614c8356a747037c9d18020aacf138408583a70ac91c1631a8704aacb09141dc87a8a5db0f0c976556386d20c92ab0c67d20b6557e6638b850cba33b2aaec3731c6a3582aadc3651bed55660ab8fb2aaaf182433b40ab81560a4aaaac73524b5554e1eb9362aa330eec08a95191ac155461c98290aa9f1c24270830ca6e70f849b9432385fe0c8a955c549255553ce1ea94f2aa9b138c385554b87b653ac3948153244d)) (q (ReplayFast.packedGroup 6 0x20522dcc58f2855169e1e49398866311642dc4275877a342209fc1a3066652246e440258bbe0f1c8de930b0685007e00f879905ee03ec00b878d004a036c06e83ef027e1b8c1618274827f1e3400b8799003e0bdc01280dd01b60fbc07d874d287e09d2012c66f003f007c17886ef0dda1b9c1688799002e0d8c07a878d0f021d243a1943f027e030c06d80eb004a4a74254857b1a4226ec7268f370cd20fec2d38479106a45840e48afe804b50fc0618363061e2694273959522923abc2d380250cd20fec41a91610392568c57c8537135d00960128f3708f2318404e8b52827f007c37382f1287e005c3cc80f50e921bbc37682d106c61e343c092ab25f65884079809313fa0fbc09f848124f24f646c085831a42512c198919f0cd20fec19791e3106a458479b8479144a2a14b1289a28663393479b847913da14b4632413f86c62694281813f066222324fec5a126aa246425f839b0722122472b80c0934b26ec8cf866913fa14dc29889a5138a342450149fd93fa14cc64a8b61160a2a0a4fec9c1134634044fe49bb9376318c29989ec937714dc29889f0804b29d429b89a0803f007c012496385b20b7c4dd496187b62e4a197c3b72c59009607d801701f203743a6940b2bc2005c3cc80f901ba502c3c683ef0e9a034406b80fb0dea022c8fc832f004910961158213218509d68fc945b2bba09d46e48d03046e372a012c3271a42010c69e83af0182153c9ec4017804a0bdc909802505ee005c37186990d3e58c200fc0db01f1005e01282f723c2009407a82f70f3203ec05280af0f1a258c1e28fb30dd23d7432287410e8e190caf480db01ba035c42c82751cf6007cafa833f07360e941d391ad2616005c7308960803f09d405280af078a0fbc8d595db084a050c00f8e192a9252427d9c02505ee03ec37a8289248119be17b80f88bff17fca344025804a1b9c37195f901f1009601286ef28ee009433782f1281519be01282f1097a46fcb13466987aa0f441e78ba0865331ac29b89f8804b03e406880d701f63ecc2108025078e02b405a832926161d1c37a94b92681009607c80d101ae037407d8fb301ea009437494e9018219a433795e31dd9009621086f50c8a1d1c32191d1294e523c22b80c1004a07f47559493232e0d041cc8e7b0ac6179400e8142a6ab168406d92789f6703ec7d986e926a9177e2e885df0cfd53a602192409f6703ec25e80d701ba036c07a86f50c8a1d043a391d1294e07f41a091ab1cc23ecca3c8ecb04523f9aa5cd459237a56fa8c0c46b1d991096ad884252301512e2b68a73155a2a8ca3d8a2ea6ab188492052e3877a06ca07ac37d01e91eaea5c914e841b53a40d940f5841a57ec07a420d81ea1b9c07c40f586fa03d437782f105ee4b8c06b80d1033604cc092820d0336049409987aaa5c703d417886ef097a46fc1be9476917b0ef45ae40f5917a03d44b1c0b70ce6108e254828f164213f207ac8bd06fa258c374864501ea036c06b93550c86037406b91af0c8a1ba42cc9493084657641ca8e7b0bca077ca3c92e320194d563a3848106fa472c9aa92292896573a07ad2ab25f603d49ec88870162471a4b1c96301f125de4bb8ca90a4a328a4bbc52b0a6233424b1c0dd06fa58ca45ec8bd2c6a1ba4ad78f5c92c325dc4b1852512c156be06880d701b60f14af4837d01f6066caf895aeac6b22f41be80f901ba035c06880fb033602bc092820d1dd9114e09981f10675005e2108e771c56114c00b5633a8163bb245ec37d117a1ba444e80f901ba035cb18d1af1dd9505e1be9416ac5f004400480c0917b0df437a874701f603e40cd8089294e22f24bbc52b0a6225da9aac00b02664d52a25c1371152580c25c47ab9db61eac0cd8edb0266512ab16d4af03654c7e092931e9e073c0c10b90a4abe357c48b75497a92e42c410e8f0aa92f08cca4b562b9dfe428411090d4ac53161c2c485851635589e3779476ac4b0f4c4c551fd87a647f2b0fc8a7097945d62108d8108a245d27aec3c50dd2587c97d95e9084218ac32287410e8e3d72b11c3ef075d58862ab8561097d587e37184bc8a37166428d4eb38aa63acab0ec07108ad1fbe3f785aaac3718e42f25619979a14945ea561798fa58562928c84ac271494588548f83ca523ab08cd8108ad523e1d18309291d583e29b8531098a280a88dd2b30a3143c6785845d1e19117e875845f21e1445688a845f2235583638e960c9ebb3d74a484e279c4e10f2b06c1f30c2152462f282512921582e2c391e2ac130edc8f156079e0a3bfc22e8f00ac0b172c22b56038ab615342815601877a06c2ac6d58d11a523be47785aaaba7574c86c55ff87360e4419e4f3f892e3cfaafec21304523bcaafdc6e70dc657e61618eecabd3077caf455f7a0ea37247238d0f044a3842a42c3d50e59520ea429482abeb21642ec8504abe7155c2b084b8abc70784af15215877e4852af8c5990845370e1e38dc2a29341148238ecf2086412c82485f108fa1cac37e91489a030ef468055ef89fa09ec2545485a90a08cc11b8e629deb46f41fe4eed9dea3bb2af6c5870b5557ae1db81b2abd3078c14655e78ad615a463755e58c1219faaf1c4210c72229ca4985e4abc318848fc55dfa01a3b241108ff8abbb3b2480982251ff1576e2a585492452147422b55d98c8619143a386e91d56) (q (ReplayFast.packedGroup 6 0x21477186010bfa180c2f387450e7e1d04326843303de1fec35a8a85098e092c9908cc684972a0c5018cbd05d2092c8df8eae950b444c2398f0e84972a14366824a8ff70dac62b8a0318922a143c287fb0e6a149c62841ef8f1214c40f744338e821cfc3a286030bfa180477180850ba219342f3932101de10cc2da8b6106d6315c26587891eb644c424b8d3c96c32d8466384c72226125c7a94b6189961e248904a859e3e2a141168e6c8ff70dac62f47afa8f23f9c7fd82171d951ad67ae8eb083df38642398eeb1e323ccc01b83710b7a1fec0f7464d8c9a2de429885b5170919365018b8509961e246939575282e2d122e8cee305ca021450886010bfa191430187450e7e1d0412b864d16c207ac17d85d10cba098c73087af09961e24890822d1e5603bc7ad45d188663abc15d8ed30ba21ad2769c22d1da539865418a0319791ebe66b8e61198d10ce07785b509523b8482241eb810a3b8c30085fd0bce1d1439f874103d643b486e845b042a43cc43790a883d707ac0f4865d08661b3423590ee886743fc87484330f5e16f25b0cf0b284e2d848474f0ba1222d862358fea8c9b3b8c04286010bfa1914301873f0e8219347f482e508e613ac77490991e1641e2542d09109d64272326cee305ca021430085fd0c8a180c3a2873f0e8219341168a8516c239b4785910d09d643ba785c25701de16d425485312abd39b670c84eb1e652a163a0873f0e8a17f43008ee3010a0b94326822d150a403c27590189cd73bfc2758f06950b2a1423584eb20912a1681a82630d9a3d640778f1a8c9b3c7c12586cd08d6445a2e8c473222d092e88f84eb222502165088c6b187a1d04314873f0e8a180c2fe86011dc617441b882e50766179c39283cf05fe2a143c483f52232449c8448e6b1cda439441a8f1f006e07a440e882708624e4432688430496021c0428f7b01d63d5a542c5cf06e232bc785873b196a1e1478f8a8519453c2e65783710e6a4e9465785752702328c08f8f0b1f5613ac7d64f0b995e15d46518fdb195216542948f0b029a055c57f83ed03a117462e985d121161e143c48cb5187a2ffc1b58735068232bc6548a03194614a4500812502663f6c785815725762bfa7edd08709d641fa785cfdb0abe3c2c10b8029256642dc68490b09fb73f6c2758fdea117179c845836b1879422e894911921123c7c01b85bd0f5e10c27d9c37107e93de68dd914e9e4b18042fe874115053c7ea2e91289e2f56349e84f158f0e3092785cf0b09d63c5a771c7410e7e1d1432286011422323c7718cb10c063c5466d85310a4e33b46738c5b06d64d842bb8cc90852407a78ad4171846280c1b88ced0a56339c81687351e1b1e1c6794ee39962285c29b852f0a6a33b46738a8519b5284630085fd0c8a180c3a2873f0e8218ec50846b59e323c4c35a8f149d633c2c22d8f0c972732bc3c18cb4957b16243c185ab23b633f2508cb93142232c45b38ee308260bb45dd8b5317fe07a455e8a011d62197464d9191150639845448caf12ee067c39a8c3d2ae632d255ec37515793b8e2da8caf08262e4c5b380ef09522d4c64d8bff099207ea508ca111ef13b8626584c7198d284650885b51726104c5a980ef09523b84265852b1fd641147718b4516fe349c39a878317193b865c28c1f198e07a46e4c4c71fd528465c98ee11e3e284420982ed1b923c9403c8ec49e4b3c945098a831406281c505865d0852423a792c52b0f06283c39a8a18942307a45a989e11dc6284278fc9cb2aea14d45c28a0316f13b865c98b531d6206649458f5d1dc23b8c5a28f1f08b63c9418d8f0c9e3f3c7c18d8f0a9dc719740f48c091506398460f853118213b86770845b1dc53de65c985b5171233b47bc8cdb0a6e285ca0b8c5b18460d9c0f48abc9ef316d42988cec9c3338647904f5d88e6119c888822d21153bd61e18f789dcf156c2a684fe96c32d848a24eb183324acc757ceaf1dce3c4c10a8ef69d5f3abc116822120d53abe8428217216928467698185204d28265048a110a6227fa477c58711dd39862bd84ff0ab652fa72bc57b09fd37266e484731c33424411691189b933c847758f1908b6085479391bf1df52e4e1798b929a7b3fac89891411a4e00dc275918f0865349e7f5914106364482684c4eb254d3416009950a97270f04a514b6189d644d25a9c3bf2bfe103a542c57526e1280e2ba8a02950715dc93085ac940713fc2a985b093fb15d48b249afa4da071a4d2cd6124da262a4b3d52d07f5258e17194d690630b8c1fa470786ca0fd222fc3eb0ef107ee0f48fea827f1d6412288311ad503d603591d0811f584425e408b9d621c1a012c45f08ea11a4873401f83f207ec00485cb041d005e00f878d01ea005c1e3802508121bbc17886e7287e022c05680a3016a03ac69992ab097a0ff42108333011e16840e780711dea3934b078966811f0f1c95583fd025212f4b108d3303460fbc8bf91752b99022e1e380f3037a036c91483ef011d009600f801701ea1e343cc874d004a1a7c9d580fb0166022c07c80db07de34cc09f8962804b005c3a68749003e1bd407d80b3015a028c05a862128b203e406b802492c726ec4b19074917b0edc45e41cb87b2072a4d1c5751a0922361e08d26902b0eeca1a466f861655321d4c3a9004619641cb8290885b105c21645df87ae) (ReplayFast.packedGroup 6 0xafc2228201111e0b0c6b292591086211c8fd886700be13443648e28800335347368d75000218846938d571dc2359469b40019aea1ac46a682bf040233ec3738f0b1d4a391c6ab80011ada0b0c712821d01d2348a000c5f300b21344198886510c6000c44b919923f61f2400080cb0b820b4c3314f0b9a9a33ec3738d751d0f11142b08557097635961618d451aca384411b80e91a153596112821f01d2343a6a2cd49043e351267dcd751a9a11142b085570df63c2c7438ee119f603ac6a2822501da33da67dcd651a6e08940778cfa9dc311142b0855728c93a1e22285610aae355c6c4c0eb097535d63588d4d057e111410085610aae36247858d751d4a38942f98e7fa4de37226bac2bf040235d26c4c2bf0d6225bc6a68e6d040218246938d751c8e36246b682c31c49362615f8e6d0a9e157410e821b1a46398c20a86911d52141c6c484f1197935d630c85ed231125be02c8d74888f1d8caab42bf9cda11143b184471cf2180c15f8ee11cf90afe2238e791cea11143b185610aae1d7c4b786b10d6e1b4473f8e3b0c4e1abc15f84ba92df25bc6a6c4452be525be6b48659088e39e43018e751cda1d8c1d587610732077c31385e5001e07f47438d4d05221254372896e9d0f111c73c86030586386c6cc8e3b043a03a468b4d69888a223e2b09222888f39d473682010c32111c6b48f1f10ae22544478e3b1a4e4b9473e4d278ec6182413e867e911f080411a82370daa397468b84151a4e1902223c6191cea08047908e3b046a08dc10f86d51cba345c70d8061082a46c46938e870c82223c8fd850d088d3c8622280ed1a2e089470d82c32be53c7e02c92929e170b0c25d4ef38c4e57ca771d20b2be537260188dc89dc319dc36e95f29d630cd4a58872290ab05fc42a4e5b9a4e186492e4d03a4de350a319c7630ebe0aec3194691808e1a42439d4810e9a396a100c873040237042338d029cdb15842a784a70c421292439c87300c2155c10085610975179e2f385d890e700f404082010a9e157423d9311110e13f223dc47b08d6116c744447b9ce2118473a42018ac2153c23d8eb11cc2080469d80ef0956176443942019cda36f423d8eb11cc200f403380811cb210843b18561075a155c2a7855d03be183c9888d350a42176472087050c6204dc281841508ee080223dce6d1cb211ec73c85d90bce3b7672c81df0c1e3904769ce25043a391a2f3c5610a9e21142f384aa88f739b423d82251cea077c3078e411c413ac672c8d2308ee347a741cd0b043e343a736ce61084e21ca735ce5f04463882730cdcb1cb3077c3018e089c831d8c3b084212c35386636a8d1e9c131d8c3b084212a71372624b842e90e711c423b8e7484030eac1d082c71d42390c7108e5f1d3a0d2c35f829f173a21cc8e682009a7b1cdc28c4d358ec61d840ef841f0c1e17922f8c5f109d612442154d278bda17ac7414b618c1627f2542c78727a110363cc837b081911661e181b68003116424885f3089600042174a838c4e1b8c3234a119e6e08c41128fe294070f4c1d982ff07e62e6c41a48b38d0a1cb2435c3d30b12478a042c0850c52191a160c3e705811ad624088b28a73215428785c30a721c4c456886a8a13018c01d85088c9b1d0432686b5007e28444378a0294231d040f7864d0d6a00fc3a2804b0ff5280e501846708f244e2501cf2b08c23c9a3fdd47504422842326c7410c9a1fec5018f2108d63caa501c47908e644c23fdc7410c9a1fec501847903de1d0489c8ea30bea08848644a0383d6471c21f857b03de1d0469a8f270bea3bec5019473253a179c508c2151dd5280e3a08d350bea3bec0f7821b1e111fee23084671e55193632686b58e8240ec235904c8c9b07ac314864703de1d048e3843f0af619343fd8a1126961ad494e86eb044e280a508c67316411fee32687fa940743dc72c8e5b0cd51fee0f5843f0c5207bc3a080ef016e517c9a586b5044e1b3e10a90ae8d6b382c704866b212519363a084612099179e13d8d208ba309ec720424b8c4a48320f7c7410e8a40b20f5c0851dc6284430085fd0e8a1d040f781eb04961744542424b83d607bc0428ee3142218042fe86030e82092c2e8c4cb098e322c5418c7484973fac11682151e363bcc22d886f1e4507ae0f586010bfa092c07784a8849707bc5088c751dc6021426381ef03d6092c50886010bfa180c31487411fd608542e882e901de16d46458329208a01f48d78f4d092e42f22e8cb5d08671974822424b810a3b8c50886010bfa1d14077824b095231d2125c4c7223a444c24b80ef1ea507ae0f780851dc628442fe86030e8a1cfc3a081eb04960b845ae8859051e2fdc05b8c75098e349c367911c83d707bc0428ee3142217f430181eb05c2089c5ae828f016e372463a41eb83de28442fe86030e8a1cfc0f58b5d10b2179a0f5c6030c02021450881ef0ba207ac21985e797ee0d9c61941eb8c02180c39f8edd1cd607aa2e8c22d08e641ca219c7450e7e180caff9197068207bc0428ee3142218042fe803b08660204a0b8c7d0ba214c463a8f251915174632e842921d910ce030806700ca0b145d78c33040a428c22d90a083df3b8c2fe87450e820b942e881ef0866092c1b58b4e886707bc77185fd0c061d1439f874110b20b94125837106d62faa125d0e521ba1b3486c41ef8ba2))))) (q (q (q (ReplayFast.packedGroup 6 0xafe15f8f8d09d63e4215fc4ef09da40da15cc2b92086119481e42b988ee118481f42018aea16ba02cc64f2a8219da007c037086100060008dc680074c4438f84fc8003000469a80030c6a10aa001c0590006003c31d8001239a4c42001c0010c1e480c001400f800639840009311009613f402c85610aae080409b800e84030e641d3871f067d016600084fd0bb2000c307855d0087105402c400fa40a0202001c0030002003c10080430572396476e88451d490ae60008d351d1e3a34422862d1c7e087470e404384020004007800300863a3c4228330808700042f38001262208040ef860f1c8218ec02142018002003c001860f03be349468d88451cb2133a007c2b9088a1d8c000841f0ec2183c77180011a6a08040078d0f1c321b1469186271a51003e100844b0daa1b1415f8001001e34d2225c201000234d4988844b0086391a225c6271ca21b044394201800208042258e1100be214c43385f109a1112e0008d350b8617a4225800f8c4e003a225c053000234d43098201043a38b4225885310ce51542f8c48b0bb117a62228ef31a45170e31d80012622010c74144cf9a1e348c72085f0888f348405b85d8885718bcaf942bf9ca2087471642b98bce000202cc6912511010e03b83ab075a0e84a4182372bed000e32c80011a4215842a785d9016e12aa000c5c310de00042e18e5900063b4c1128daa801f087471240038006170c72c8001008608040078e791c4a00ac2f98491085e211c43382211cc61d7c26784d10b4a1ac43668ead08121e72007c001001e089470d400f8086000c0008e6d0922089411c8e150cc20162001c5c31cb2000473685610006349c75282251c5246fc31c807311760ae404740038006170c72c800103be391c72582250c12390470840038b86396421080011cda1d840ef8237043a3a947128447057e18e49e94001808639b4000820103be003c3018e591ce2000c74784912be61d8c3b0862712be1792001c0011cb239c430180431cda08043b187610ebe077c31084470006353c3748e9109263a544af85e50c52248c749400f8002370400785e9085517c610f8d0a8bd317a46e784211cda1d8c3b081df0c12349c72085e50c621aca2f4ce6d03be17a473e86091a4e390471d821f1c3517a6100861500861af42f686411122466492c8e6d03be373c31086091a4e39046a2442b801e10840218e6d04021d8c1d587610742077c7528e790c4218246938d571c82179472384931c4a18c475382c7053e2eca007c00f0c96372c6de886f0855170615c96208857010c24886c90bd219642108e6d04021d8c3b0854f0aba077c21586b30c62179430687051c2238bc27f85f109d6197c4238cbb0b82226437d87990cc60b7c63747058c36087c72a865f8cbe17c2359ce2d043e3942215cdd30086124436485e9085636aa02cc0591c5d10ae30d81df0ec21d8c21086310bca1834021820108564bbc8f7442b840200c49778201085613ac0778d5e8c97010c1008d231a2e1b24248864b25ca224c43384d08c97348c30d86171a1634c403991b0801f010c100800f1a46345c30a864b1a1e1acc67b865f24b11ace34180eb2c41192e021800f1a2e124435b86830cb21aca007cdbd001e192c021465fa3321c12325c4910bd21adc32582010e56197c448470591224b92007c03d00861adc3258659040239e42f984910e0a391c44781fd1b32095c0078d56911f183475480431cf2124473680598a9e157402c47058d061ace736820105a21bd464c46618ec2183499d8eb08b8700046e04331846e38fa161c21f1b55010e00081df1cda3a2472c8e9700863a6c3048d271c82390c10f8e208087010c12b8e7500023a2472c8e970bda080433083311cbe00047448e5905863a5a198c0011d120cc44378e20866300047448e591d2e0cc474f804304ae39d42f682010b86172c38286619d3a192c359872b0cc22242382ce591d2e17b41008705112246646e48d5304f6087c72147058c361d8c3af86410d621b2c35782e91c85170e72c8e970c3607642f68417084208043b185610ec20eb42ab854f03be1c1434885e51d42361431886fd1a86456474e433180023a2472c8e970ec2077c306933b1c823ac473540439cda08040218d53057e3a6c73a849719350b0e11a82390446390c68f92c91c410afe3b195e480b313fc2758cbc808700047448e591d2e39d41008621008648fc74d81fd061e183474f80590666361470982bf0dfa1b1c75087431d4501660008e891cb2016474b42bf8bda350c70991990b864be202cce5f047208d468f80ef1c85003e8ca8dc88003371c15f8e6d088a08043b185610ec2155c3af81df1a9a000430186270bca003c98d800300b21abc06e84ba80b30eac1cc86e505220164248895e80b31b947258d69058638a410e80e91a49000e3b1944880030afc00084910926000c75286211aad000e0018d4d057e00042498e868007353415f80010922124c00186b11cda08046938ea51ab63664075860d1ade396c78f40039cda11142b08557088e3a946ad8d891d0d00066a682bf1cda000422380031d4a016472386d1199101662238ea50be608043198e251ad203ac73f8d568007000473682011932353400080030c6639b422384450ac2155c3648e29044a349407684ba800739b400084471a9a) (ReplayFast.packedGroup 6 0x1cae1db872b0be1386e0a68e15a2c24532463c59b0eed107e2cb88c7083e0742143c6a70d42179213bc277050e0eba1a6c34d069242b26c6cfd706963f22266c59f23c9118e33b8679050646da218c6190bda11743204031806210c2044c463099a363494940418112010420f4e11a2ce17ee1c881bc801f17ec276800e9c13193c31885e49aab163c6aa4e03821253326aac3e122c245748e2876d01861a0c6aa4dfb8b3e121c35084be883f107c8b44915883e24526f8c41f292137ae20f930a9baf107c73b4dcb883e56426dfc41f22dd36de20f957e9b57107c8de4b8f883e2e3a6d2c41f2745362e20f92ac9aff107cab54d79883e5252352c41f0d4935de20f8dbe9ad3107c9c94d3f883e362a3e1c41f0f85038620f80e081bf107c06f435f883e0d7a1c4c41f071134b620f8dfa9a2f107c9e94d13883e50ca09ac41f0269343e20f943c8277107c09d4d0b883e4efa683c41f1aed2fee20f92168bcb107c2f24021883e00823fec59b0ff92426231929f1e3d170601f806708ae14842b0c563087d157607581bc874f00fc21e4147828e170472c822f1b6d070e1b2951e828f17046f08dcb0e8e051c72c8d7f1b6d051e6e581471bc2070c2b0854f074e4b642ae80ef095515762ab854f0dde18043b1875f1b5616bc179879c874f372c6f081c30b821d1c98e89090aba153c27f8001074e0e6419e8c10921335a448484eb1cce085471749099cba085470d447b98122d1432e8c228387372c6f081470dde170400083990a9e0e9c2ae847b1a26341c3a3833d1a5a0c6c484862d0c8e180427f81c31a2d24260008d071a260854685447b8b8200046d2822d1b6d051e6e581471bc2170423d87470a9e1574484860109fe34fc72a8d791a1e38ec275847317f534fe0008d3f1a26089c6834909800224240f08dd71c2234fc6834dd783c25202484ce09121134fe0008229046637c2484ca832be511ee0008399074e0eaa0a3cdcb0b8237840008399074e051c1d5c7470679051e6f085c11b9624243a383990a9e15740a38601007e4b648e3850303121f343404147883e0e841cc840b0ec2051c0008763075615842a7875f1bae1e7437486450c860a34252847b0a12179469f83fd003656826ebc54f23d924266f085c107420e6420585570a9e1d7c3a0890886330db49b94147861e1d1c18c803b0732153c2ae87411bae06240808681028e1f3496c84fe9baf0e841cc840b0aae153c3af8909921216bc3ce4d7f8636375a6bcc0011c6e37ac18d8e54921315742ab851d258a158437184b88633000418c8df11c060c746bc447b96762424704847a86330c6418d831f1afd35262fe8daa9a7f000469f8deb1a92098c7254e11844e084c70a4dab8dd219e22e0ce110b8200046d582191b4938467288dca9b63559441b46339bd6086470845c19cb637842e08db10dce18ca2e0ce5b1b6257cc2e091be9ab708ac1098e249a7f00046ad8d3f1bfd356e12f825d1ab5398600083ab07320a2c2508d229cb7394472d8dca9cbf00041d585610732153c25394509cb708ac72cc0011b4939463a68de09a7f098469f4e4386e6326227ac4ab09ea46da720c44f253138fe1d18395067518a63148e2d83d6191a134c1e904d1388620f80a72b75232e20f80ad119538767da8ecb02ea3e2a70cc41f0c1237ea709d5dd1c263b4410e90009c2708dc10f8ec69bef0dc416f83fa9beb0ecc9e14dc9849a37226e9c24d05d20b2a6e7c3b306e60fda6e4c3e92351371e2ce86169b8716543bb45f1876e17c22d9c54f0aae16ca6cac0c31b29370633b828e91671e0c4594dbd8b0e35aa459c3df11653656ac78f609b1302cc1454d85821a06c26bdc3bd2955355e75a821704624332381c7031fed230e4618d57044e08ac10990b29aaf355c10a94b4827f0f7c09f47fb8ff640b26bac0dd059135be32e8d7a9adb3cac10b90c89ad300046fa84eb1c05348e1d58d229acb3facafe8f029abf419c838821d1dbd355e84f821921b510ae3cc842a9aa71e1ca424d4f840a3ec26a6c3790c9535166fb96249a6f41f469ad097043e41ba698c0c326ed185e06c86169a53124c2488f429a4f0f4c4b14d25a0623cfc8224d2380020a320d7c10d012606ba4a1c3bd1285347e1e193ff0e9a4da268dc3c3081533ee0a6863499ef03644554c99ac4a458c7394bb38ada0edc4354a8587ce1e449f0484187d621024d2c2df29ad25aead2887c92bf0fb41664923842e3faa451d09d221a084c869489787ba2692449c36f03d20bfca8c488f8b3e1abc25e48738e3e3652429c1e905be41c223ac475222a3c42423c2f926fd211605a8dc290831a7416547ef8afe504a23ad0f108d211d488847e5a0423b2c23490248f9f41e4836821d1dd11cae3f281b08e0b0f949f847039db2085c80546cd8b0e2a12360c57723d91ace3918756883f107c4b54663873a102a330c2f92715192e17c84128b63228c3e780ca8843165c2bc85b0883f107c210845b08d640f220fc421083e40c4230902e8c6b16241ec87ee8c2f0fa48b3461383b607743d442eb85d64c8a206c3bf081918361df84108be30f541fb45e9892a40d22f3d4972c55084638182110e761cf48d045c3a4b211b497744cf8c2e11c4420444b80ca49fa215c3c327bd0096012960686630cc47db851120810cc6287850d1f81)) (q (ReplayFast.packedGroup 6 0x5243914ee385ba45b4a01432586ca0bfc1924ee1876e047c7bc464983c2078c3244e5383c2077c7298f349dbb0f8c1738ea09dab0edc7bc4e9b8ab612c428c4e8987aa3a6a499ce89126a0dac4994ed383c2077c7a38f4b042a3d4274dc7872c150a0e1c881e303be0a0c14980ef0f2523e60f081df200a3fc410c905085070a0c47c85e10bb61dcc1d0839f0ba612f495580f30b82118a747c18d0a3936b61db8573036127f63429332930f4b042ed801501e612f422b800d002a058404048f981da1e4e0f081df14221d343d7464987d636b219ec1e503be0f1419d425f84be23c41db897f127654843d0883713fa0fdc1b2894684bf07544c8825f0f0223c43678789130e25fc49d8995067a21e447f433d99aa251a12fc78104be1b3c3c48735241e265212fc99103ab23e40ea87930b2223c400681df00363a5c73b839707320f1474789fd123e0cf43c092e712e20304a2c809d128e0db47aa827504be3d2219ec91f13fa16441db8e9b07f22c1441b89710f42192419e4e9b85be247a747c1d511c527f61e7894691f30d8c47883b7128e0f3c47c83f305ca4ecc4ca48f99d2e075447187930a1623c41db8835106e45843d0833d0aea1c7c4fe921f11fd0cf64bf94ad11c507563c985e10bb6078474b837d03aa3a3ca17816107d24ecc357892f1336251c4ca868520523efc1a4900483ab3a5c1be81df282e23c49d98e97277a23e41f881d507220f1419e899b132a247c74d87851609075647c83b703ca077c19d810d133623fc4bf8947132a15c43c2872b03aa06c2762c2f701ed1e4e74b89871d8a23c43c983c5082223fc7698ed50fc645846cb89469dab25c42b983b70bc2174c0f181df0366024c149828b05ee19da769cec50f260f1420888ff07a6261c47883b703c6077c05b828b05a2251c768d3c11b2d1e4e9e28ec5123e1e4c2ca88f10f1e251c1e78b0525ce25c23c9c2e305aa26543c9892e9d8f0ddc471433d83c2078c16893cd06793b167638ec49d93036c4604ec786d6251a762cec51d2e0df42ed85e30e7640ac4a389870e52266a762c5db0bc61cec00e801502da251c4c3899b11c61ca4a4347938b2a1e4a75dc83522c245746fc4eb19fb20d548874ea9863e24ea130c7a11029097612e8f4304c23cd412f8f389d4f16248f34ea385aa0fca208c1a50821391e1db94af295937e68e294f5280123e61e983cf11f136b634e82c693fb251c478898723ce27f429e8d849b1b0a9c15090a49ab707840f183e91d4d249e2c3876c8fd71d64122868506a11b3e3c3899a88231d7c1f6917e867b0cf4481892705c624aa19ec33d121a0b7448e433d85aa0b5c4ab419d88220dec209819d072210440f281df06f60cf40f0874711850d36367834d1b1a3f321a6c355069a427a367d0e3069a3f5a319c1e103be41f436790e485374574413829b0ed910460ce83e511fe06741f3899b033a0f8c4978411128e07840ce858f119a0f343f881c90c661e049c4944d11c518ce1e6876d0d063652208c759034206741e6893b123e3d944a342c38fd64d7a0cec19d07321044319819d0e9a0b0a319c19d0732102a161c1e103be0b0c3198e46858707840ef82c31ab637e26d0cea3123d10161bd840a833b06742028d49801a005404044059d52352420293889a93247c6a481e303ca0ebc0ef8da104be36b2756c00d003a063c0a048a383c2077c4514ea988261e640ef81e11d3a230a751c9950cba25c20cec19d1d460f0c1df8ea88f9f07840ef87cf0e962842754cea9271224ec478811511c53aa6006801d2712050448f81e103be24ec0f48f991f2e087475d4ea3882206760f081e303ca077c751819d075d3a8e20281e103be1eba3e7c7cf1d4642ac10b8f069d4f03641624d3783c2077c69b4ea59dfa085c84f4d4983c2003400a8d491d4a3fe473a821706fe02047644ea583c2003400a8213044e08a47638ffb06fe02026a4c1df03c247e42f0800d002a3f8c7f78fe5043a3524762938901013a860f181e5078257a4aeb83ae8e47174c2f187231d413a8e11482131df13a8675081df1d4613bc7f94ea383c213bc80382171da93a860f081df1f0e3e1410b8eb891b748ec46d4e9f83c2077c5084e9d8bb6174c3234a1194223cdc80082171fd93a6e360897092a34ecc2ed85d3001a191c9198957129618fc2c986c10402253c21f8951098e10a48964e978ba6003400e85e323da16dc2ba85790e4625fc0a482be9d2b366ca834e938b224f2246dce7d11b53a4639493ae9d1f1e3c4af4e8d86ea4bb2744c36706e224fa73ece771cfa24ea743c7a923e539f64718e7d003a003473b814111e204547c54e838776550a73fc59b2aa939f673e836911c539f649d8e77801a00740f281df067a0cec38f81429ceb39d473b42cf859e20d273cd06907f509761308fef04ba4052130c26304c23f9273bc1e103be3f9c7fd8213201939d60f081df2b363fe2738c3652b151ce639c88c69cdb1a743bf4e6b80d201c49504d2d859634b41624e67a8c2071a731c8730bb2505a72ec3d105aa2c1272dc3d507a2317467b8b9c9cb3036c9604e5582020ff2728c79d2039392e1f4841e9c77345441a41c5829a071271bc2d523fd38be27081650a3916b62c9851d0a9616b2712c7871b9d386612682c522e63864145468d86fa06522d8c5b10d19) (q (ReplayFast.packedGroup 6 0x12e01b902b005240240288027207200ac10b821d1fea406c99a87c11f260cd40c09061240e350a01bc7bf00534c7476b904b006e40ac07a80291f26009c81c931d1dae412c2378037205608b47fa804b006a49cc2e88f6b1e8a0134041849300f61ef48cc87c7085e027c2df842c806f4c7476b92b11f82013c013903908de012c0148f93006a01ec3de91991a8600da025d31d1dae00a47c9817525623f02014c62d0052517c76b4029a096009c81c802b08de4ac47e0804f00523fd499a933b205641840bd85f700f61ef48cc842f0922124c82c86211e8900a6825822d005240aa01bc74b20c100a6013903908de00dc9588fc10e9a418c3a585a920c205f4684402780523b5c0259053004e4c7480440278096414c0148ed7004e406c07684d4804f009c025905304263fd499a8f508053009c025905300523fd499a902b04424024934806b0d6a03d6119901a8053009c024804b20a6376c01490410bea213a014c0290096414c2338229042e406c804927325623dac7e0817d08923d6a030c2371176406a025c027009640ac0308ff50462086476b844b2011018630786908097009c0248239045e088c76b8ff520123d2c30784fd026e07fa021c61900964102013c02720a6018476b8043208201ce43782252011012e30d86152012417403988ba8087018476b802720a6010c11c902a8087009c82986191f26018476b847d0086406c6ec82311fea012c99b906109de4c1c1128fc1201201bc159406180c23fd42239041004e414c30c80f50bde010c80d822f205613cc42b88950c82086480492c920ba1af482544f3804e414c30c803f089a0a547e0444780c23fd401390530086406c01f8447045e40aa223c06701da020410c90092592506445392fb1d1d03d6013905308ee412a030c043203634ec3078d9909fa4c642ec4043804e03d43358ff50c1e012c27e85d900c2010c8e681fe80c319ac7fa84fd09ce16ec820802720a611942238f6b01ea0184307804b09e641842f58753052a07fc0408fc1061e05cc29c45bb81ea19ac7fa860f004e414c6ec8ddb0b8218e42dd40f581ea3b5a223c4471fea19ae013822b20a5111e06182d1088e03da2ddc21f201103d6013823720a5009e6ec8ddb004e406c07a90410cd63b5c7ab8ddb1bb219ac76b80731eb208a47fa40f5804e406c30088670c4e03d401f92d9238e122c273931d2012084c7fa934b0562191c7378257061e1c7c358905920c216f42dd8899115d03d607a802701f1219e07a92f28f7f0884804402781ea009c76b84d59bb637643358880804f03d47c9802703023d547b5804d209611e403d87bf10ce3d6c8208d470d621bbc26a85a920c53d6e026807b0f7647ec02f932b2012499482e4f559f26060401380f51ed601347aa8fc100e201bc820900908ce499a7aacf930302009c07a814d0d6a3fd4224884f842e4022224cf6b009a01cc820833108ce112235ac0770ba203ca07acf9301ea01a4030806d00d63f0476b9041201205d401386b508ce3d6c427824a81eb376c6ec80f51fea3d64820926920123e4c7aa8ed7004e060423392e11eb7014403d4f598096472c96b856309f93d5e10e90089eab49a4804804b01da02041588f53a0360df47a8c21b205503d67a8900901ba03d27a8c213203603b410b8ed68d6b01a4036833089b7136c35a4f4d83d6548a326c7510c9a1d5a2fdc1cf039a15242fd4f4b807a4a6a7a3c1a71a160ea27a1c78713f13cfe98884a89e730edc41a883722c21e848a6817903613cde16a8f368b4f314c2d34eef85a23bba74dc5551d3509de00082769c870ecc7214705877e1c12108c6370421238e17b88e29b7b1e0c6de4e2f8b3a38ba736c3eb1cd90ac630182b09a470e646914da78cda369a6ffc0011bfd382e0008e0a86b30f6c1ac4aa787ae2a9a1a8c75906a110b601a842c862306841884d698b3235a279bc3d12709389eacf8e269be334fc6f84f3584fa57ba538c3d714e13cce1d99438856700041594f2b9a6652622ffc5fd0bfd3b761be938686bf1e341af4ebb8ac64bdc0d481a708a23884010843723ed39de1f38791059924960a3856291eb505c690887291c702dc9d8451387222462163c8f5058e24941e082d103c6077c14580b30a26238a6c4c1e303ca1d7c1f383ae8a270b441e085131ab70f049c6837b1ced238e49788f112760b441e081e1001a0074289938d0f32238c0a08115128e08147d24925858e24764ac82d9125d0b1e163895911ea051c76e42c7858e23d247fc3eb075d0b1e0f181df05a2242c16383b711e10b1e1688d5b11fe4f1c163899a92170f246c442c785ca07840ef82d1058e34c41c8836306d6086c11395e911862514374906e91eb0784168819d121a0b9416c891d1206356c32488f5124a565c698836b121534c675d8e72858f07840f182c7058a1a0c6984f27a38a0a84a004f2583c2402c0ef8ff7053e0a9c80e8f6d01da085c76c4f2383aa2562790c3e72441144e2f085d303c6077c14585132bd13c7e2f085db03c2402c3b990049e23115c25e4f0b85fe56126cacd951ec23da414f8f5e9e0f15cc1974723801a00743914d3783c234dc78190af0432441a781c2130456433277cc1e103be1d348fc4eef83c2077c6af821304523bba750cea103393bce1e9955b1b2d3ba63928e708e47) (ReplayFast.packedGroup 6 0xbdc12f805d0f02176c2e9800d002a00740f280610d36167c938920f10f25074378839102e21cfc3a28eab08ae48a425e84b901da03ac7738199037a052446d43ff9a523cf219ac3712b8d01ce12f805d0f0201cc2408d5100d64f64a5f84a9069208c42a880ef1b120efc391897e80e7097c02e834905da0bcc19a83bf0786100c48f8397125624e44a281e900e50e5e4b8892f128623c21a4c7810b6a092a19ac05d0f0217842ed81e103be0bb41798da11b9a362435782310b6622248bf92ab07fe03b4757423184622642125c24b1321097e12f82f705e601742f085d3069219dc12585771321097e12f80ef03c2077ca2c84a3066a0d262f085d308c5097e2f085d3069203b412f867e869317842e981e103be19e419ac6eb14210a0e04e92011ab9097e2f085d3236e4aac3708678846f17842ed888f2479087e05a857f0b4203d606d8e1080d702d4a23405d80d617842e981e1066a10bc077823700ba0bcc20384010cf2087c94e8da11b9a03d48bf405d885e03bc12f805d0505097e0358335085e08dc12f82828567349469485e8850710bc076806b05f60acc19a823701de17842ed85d303c219e43ce8e971a96368407a82830ee62302141c00d03c6005400d8dcb1e45097e07685e10bb6174c2f181e505060ba412f86af0f3a588448a8e9684bf0a0c0f285db0ba6178c3af89150bb6174c0f081df1266191ca544237885e03bc076833500d6176c2e981e1001a178c0f281df08121d3411b842d0ebe0acc2cf834905f601748bf891505023ab43a48e971c9a097c2e092a1243248f4281844284bf4c84282825f088d01760f181df072e0172216c06b066a10bc0768237081210b2223c95712aa13244a7442d9e461e7211bc409085a1d7c1598349046e0bea1a4c401069110be3c98334885b4fdc3ce434985060bea19ac06b03c2077c74e8ff720aa08648054263a34623f417d406b85e224bc03581e103be402c7fb8f250432417c372905480d70cd41a482f905ee0bc416881e103be1b9c37686ef2556588497d84bd085a03bc94e8e5311f23934724842f0862111c224844b00d60a9c24a8fe304c6244a225c903160a24a2224c3d107a623da223c2f111da23a424a806a88632434475809d129d10be2ed85d303c2003400e81df034606f40dc85c1078e10c444584ff0e9210ba218c1e103be063c217c933295110b63778e9e866b24641a481df066a03bc4c386830dce1b9478f8ff70432415220acd571d6a41bc1129096869303b419ac1e103be1c0c3778a10856707840f183eb2919092e4ac8789132908de0d183c922fd018603089908463266c3c18994843f153c2a8917e842f1a6c9ba417b83460f0c6c44175829a533a07acdff1c520854732409f86f63a5a039c1e103be08141b3906680d707840ef8fef20063d9c10c82a7209e1b9482b40618d9e256202fc1e103be357c7778ea4809b0bc40264037971e00da028cd21008f011c282404d8d3e166406e84d9059221bc01a9394809713642cc844f1a79010e709874d203a3b6410e900a806f15f409d9164806b21bc88d4031a7564a5c3bb402b8df2193c37d402981fa01543cf402780aa020c3d3400f804e40e40079053005211b4825402980523b5c825800f20a608c47fa8225201208dc80d802b0d7a1b2482e905900c200249fc402b806e41040079053046e406c0188027207200ac2f685c308623d1444880352332462c82c4037801e01cc8294035801e414c11886211fe900c6007804320a500a60189041005240240079053004e40e401b8ff5045600d480d4037806241040149009001e414c013803d006e406c11a902b082a0a5422583310a0a0afc28f8c9e806f003c8298027207200d696480ef01da41747a28f6b20961af44b74031805221bc804402f8076142401081050a3900a60079053004e40e430d80291fea088c10f902b2036105469d906120b2197c8254029801e0864829400f804e40e40149009006e3b5c02680311fea084c80d800f1f2600d493f806701de412c8208f4500be498c01740358062012c7fa400f805240240188ff5001e0854815400f809a00c47fa80272072003c42488b109da1d2c830831f0b7900c601b8ed7009e41049a581df009a00a48048027207200d47c99335267601ac830850b0a3e17dc275824b00c604044288d0b233200c201ac09f006a0144313905d006e3b5c0279041009a009c81c84ed0052402431293071f82027c8158063021a4d2c15883c5007a418419f85f71a860c1c6f5918d1086142c8fd81710c3e03347b5409f806e3b5c0279041009a00a480480272072105404f403180623d1204fcd0320c100d68158183209600a480480350436406a01ac027207213b401a80371dae01342e88d3b1a5214ec2d4874720c501ae8158029201200dc76b804f20821894026802720724cec83084eb10aa157c7e040518052402401b8ed7009e410431282b1061e180c02680272072191c02880631f820cc428f844d10a21f4c9418f93266a40ac1a48c3880a300dc76b82b1269600f4014900901020bdc7a9404f85624d2c30181df258a18ac32394931be10136013903908d6412a025d02b005208548044037804e40e42398029201200dc815804b266a085c7fa404b805240240139039009641642f98f93268601440158181240d)))) (q (q (ReplayFast.packedGroup 6 0x16f6125827e8b7703d44c9452180ce581429045b780ce4ae22d9c7990e0913ae3c383f689ab0be48ce435d840a0d7224dc37b0c9503d691980f512b51266240922d09b206a40d3849902c611449ca4499813e006c21b850088ff10dc00d40f58d8203d220cc4d50807144467e40f581ea25ca200c363255108c603b847e81eb4ecc4cb80f509164fdc27540f5883223cc48080f5093214f44b484c704624e844904231a34624c432e86d914a2267207ac901083223cc2bc859710ba21848ae880d0462248432e83b501ea248404993db234624c2118c5790792454405483fd0172100c2008931079a0fb44ce87850d0a515c3b489890e4a04d47178230893325a426384170836126424d865d01264544490453b8eb2107420d858b26d633e220cc419098e25a220cc9010a7616dc1db84190b6626741e683e9129224c416e868507f220d406d8351207a3d8c8df82a31ffd16de3c2899c8b672464480453b94a22402275d3c509d513ce1db8373252a3582275c97325d213ac2c793bd133913ae27588f30ae60edc1e98417130213cc29d9161038e05342d988370f4206c4a56810d11ca36ec0c9807f087916ce1db83d31a4e0fe449082dd278e24c229dc3b70a7320d417283f889e70edc1e981a1083a106c416882f09aa20f43f1814d1ce606c4a568363021a065447244eb933a23cc3ac8573076e0f4c0d0841d083620b441784d511a620f43f1885d029a39cc1fc81b106c613ac08681772802065447344eb882e106c35c86c5093113560d0841d0836151c3fc81c68943019c00d449f87aa1d6412283b51d0d124e8928f2f04424332237d16122ba3c9a236c2dd0f122eca231c04b0afa068c2314467809616642be81a309b21464231c451028e48b4243848900190ffe36d88a5280101b603691ca85670acc1ff444d876a20c2225c5870b122c4a224c3b51d11111e7848221215d10c6077842f84a60242216c64f2a1900de3028651004100360068036805f00340174421801a3d1a20fc00d1d7501060068040882300347044287801a0a1a201c00d1c951006006841e875700344654397801a38821c4c00d1be10d7e0068dbe869300346db433d801a36aa163c00d171d0ade0068da4849700346c54237801a35fa118c00d1af1079600686a483c700346bb41e1801a35a20efc00d1a7d075600687c281c3003407040df801a037a0cec00d06bd050e00683888277003468b4135801a344a04fc00d026901860068d0e80bf003409d405d801a342a02dc00d1a0d00ce0068876804300342f2401b801a008200ac3eb0415003602e8033001a1e0400a801b1ce9005602e81e103be00cc461800d0bc2174c02d8015033a0e5caf480b71ab10056030805b00ba07840ef8033118600342ed85d303c6005449a895112aa017c541864712961ba4146890d03d23fac262894f0902023c074840280bf0174499805e80c3016c02e81e103be00cc461800d03ca0eaa02dc39100ba0e6475089588067003402e8ef8803b06dc0dc83910a92074200dc2df058d003602e801b2712352402e801b033a0f04af4865900463624019805b128e08c41cb81e1001a078c00e81df121639f46ad8d6502821f3c38684a10a0a16a411b405b8036027c02e8413003500ce02e801b033a095c163901c8037256402d803305be0b1c0308e9703aa0d2400681e3002a006c3af83eb1b95018602e840100c1016e48e80338066050c15b805b06fa3a5c12542b780ba39d20a1c05d001a00540a182b70102017a15bcec7056e24fa0a1c033001a007402d824b25d247b42bc8142849700cc02e81e1002a077c030824b241e1d1493f9074856f0dbc46e405b80ba078400a81df24fe5282019c05d03c2005400e81df0066016c15b824b00c20cf41c882cd02e205b445f8411031a1d1483a441180ba07840ef88c30e7e0d044999071085a3e9a19ec015003a1044a0e8170856f016c00a801d1d2e0adc1be816908423c8a15bce9700b6005400e81e503be0cec19e83c703aa0adc97385970b2205c215bc05d001a006c06084311da5016e0ef81e100ba47e402e8f8900ba077c15b8fc5085e016c3a5907880b705e407e874503be01740f0906500b64b6c83d86230dfa212a217c1df00ba41c4217834120f20c7449d42b7856e10bc216c1df06823aa4216442f80ba078439f834d128d10b602e81e12156085487042b78066176c2e986470e8a4ecc9078060806701740f0800d002a077c7d4907d1a6e18cca50874b0e8a228c887831f09de17e437e8713116a0adc040829502e63f6407e8032880f0ecc744440380ba077c12e44018c92092a1cbc05d03c6077c940819c869316d4030425f87de375a11bc72312f106f61e387cc82f7479c8b1914a82930ecc7794073873e15643be405d8bc2174c02e814900e619e4179834880e7052437082f905ee01cc02e87810bc2174c33f849f02f62224030417b890200543af859f24e2483c10b84b9073e333c259414980e601742e9800d029205ec17c81bd00c2471c10b80eb263106f603985d3001a10fa0bdc14900ba092c11882ed05e605ec48f81bd072e26520dec05d0292092c11882ed0bb600540de929d01d608dc73b8456837b01cc2e9800d0af6471a0a4c07300ba1e042e9800d0b6e2222039c05d0f0201cc17c814927ce3c8a0a4c07305f2) (ReplayFast.packedGroup 6 0x3c3239cc6a70e7123c66498783191d23b626c92ea91d7132445948e98b365052473c6f90dee190c09d482f8e3a19143ab460ba4a247aa21dc43b0c16389a390c721105d239626c851900e2496a46fcde11bba158a46ec04b0711236e1ea83cf15d5232e6de8b24916f28a42988a24916b15b42b48a789163161c78b48af8f1a257a452cc6314ea54845f648a38a6232d244cd16122ba19968e286652801225657d85331359224650c84398a6e32d2055c15d02c602e45fd80aa817b215405e84b70952369c21c8020911f069ca6c488b98022a2c08f8ca4910326d42998b0e90ef13f49db829290e31d7c12688fe90cf219c734406980d246aa436c5892a21219e0d1857f017e13d624084f490c30f5443d88852a0a1ee4275485790ae358a42ec54b264d195e32b802090af4eb445b432b87460caa42ac6750cda0082367d3970d9d1ad635a849290a30f2467a8e26909f1cf43a1833e90970f541ef8960909314c45dd484382ce04d45fd8090896712cc28d41f583ea0a3a418c44f0e6e147a417c4351cad20ae2a68090901b137c38547f99d66146a3d1c36b040a42c20e1c3b30385118e26c84630a3502e60b187a2815302a405c47eda9261f6c39b86991c811f6e09d83890c8a58322f2c4d90bc91f4e2c487cf8b5617cc43d47c78a62326a3e1cc110a622ffa3e0cc7d0f7f14c463547bd8ad215ac58147b1840a0d5a3d6c4d90af6221a3d3c69d1d011e8e0ae801a8f3f2c943c18b228f3728643c18a168f27464c1d983d1048a54dcab240b98172006a3b9c1590e7f1f6c00347238ad6330a38cc6c119851c4e1dd81b28c9b173c93e40858ea2193404287568dfb1a141ff463387aa18ca374c3c91ee11b9e537836714c11b967fd932d20491b3e98884ac8d6b08e4a7d427984de09e41d7412d825a02e422c46af820a21b2352c65d1e6d1a5e085801a8c470f541e98b1a81eb0f4c311402981ea00a2013c0f5004d001e07a80068cd703d43d8466781ea21c22e4c0f50b91197e07a87ac8c9703d43d1464987a60f4456642b385663492320c7190e3a077a319c3d117ad189e2b68aa28c4b0db47034623879e2b92310cb0d18a114ee3c6853a8c3f0f9c3c893f08c3714dc65446198f06339a30ad40b041201bc96845fba2ba199a2f5c791271117a63f887f30f522084ab445db840a0dac16c909e83ab167c3bd872f03a916ee1be92b68b471e6c6a8456187aa0b748ab8d6a8a8f0b741e891e28a77483c34d872f109a04ec1c486450de110763c791a088370f843ac81a122c24574a6d882680a307e499f8050883321ec688441792d63442173c2e707070dec90a42f58ae60f8478395092bd507de1d585a281eb03d417a899c81c707dc07142f594a2240417a85eb0b750bd620c898907061d7c2dd858905ea105c73f85db029a17ec8a6916110f606a46888972883317a42dd4383933a03d62dd85eb083215841bf838301ea106c48040f58ac2106407a85bb0ada0bd40cf8d19131214ec4a4441b8a8e1fb407a85bb0ada06c40868561083a106c41587f11d290e0e20c856106fe03d42dd856d083a106c17a819f0b0e20ac466838307761dac49e8725115221cc38f91cd0ea225243cc853b1a8e4abc4c4456191ca15842dd44198b76106430a88df0a6e253230ac5bb05ea03d420e841b1056151c3f68837076e0f541fb914f0306239220cc6150c3216ec2c382f501ea15b420e841b10561d643f888cd11f6500420c91c52a0e33f434189530186053439285ec8c3316ec07a841d083620ac3f88619029a45344804619883a106c2dd80f510560bd41ea85470fda453c0868837076e0fdc1b181948c2b16ec2c382f501ea15b420e841b1056151c3f688cd0b42396406d8919079a1db434184bf0912092c03f8975012602bcaf592e3121d0bd630c899d0b76186c4c086150f021e0c4cb86610a8e1fb407a819f083610742dd856d0eb2161c41688e5102a24f41df837b0e3e103449883df05ea24841de82450362363c1c7461b8b76186c29988e48c3716ec30d8783132e198430a461b8c3226722a3c0f50b7615b40cf841d08361d642c385468c2b18544ad46198c2a176c3c086150b76256c296852511ca26041bf83e7099b167c26681d51e9a1dea30ac615079e252230ac5bb0f121e1c30a85bb0c32260429289888c3316ec3c3899d0f0216ec3c387890c3203d41db8997131223944a4836b0c1e24f417f92a50e4a39c448089e712620b64a92460f86fa21cca0b871f0c1e1d440a18e630d26369c69046198c2a16ec29689888c2b26742fdd41d132d17de39b8731004117d60498659253917ce26c956e89330edc0ab858d1ccd0e662bd849881eb03d41cc8992837f0f2405981be87330e6447945ed84da36021ccc3990bd7260429889688bd314ac4b44399873223942b0c53712d10e660d181bb28420e644b4852b1312358c45b860b008a15822f2c46708c6493c28d45138a2606ea20cc41d083606849b583e10831178e097931f27fa0eac0b1807d0325007600e9431025a048c06f408d8b3a13642be81a3039e459c7088135074202322f0c3c9271d00760b0942f286200741cd839101a60ff480b83aa8bb7262473b895a825313840b28129259911fe34b87fc8353158c20f81a9034e36e406b847e8ba7037420f45c381ba4c0a2dfc0df0bf5)) (q (ReplayFast.packedGroup 6 0xf2405f46cb8dc61b2a22ac73708a902a65fd80a891631e1c4584aeb834e559a275c3d509d515863c2856095cb1e14771449987b212620fbc00b03ed2b362b68f38808f122c0234971a4be25c235cc6d10d7123ee1dd88fa86570f14195460f8f1a183a26dc76109b52a9e47891de91ff0ecc47f48db87a6236a23fc78d08fd187e1df861e94070d9450149e787a6399a220c36f154d101e64e84cb199502361e883d31591011e02384c9098a101c04687871962507465a408d808e1314203808d13ca27bc22089e71776568c2f988351311279e02389ef098a2b32220d41d15050236023840713ce38cc4f78a8307aa38cc54184c501b62b342208ae5011a2eec72e8a8895cb13145b3444181b6161c0d281470b320bdc686844122f61a0c3b694f3119a0db40c187a1229e29a2566c53319452a0e2628cb493df131450049e7808e279626489cf898a32c24d6c3d107aa0f4c56a499587a20f4c5684991879e396a4c0c3b7152524361b689808bdb23343f88cfd2802541c8e287250d0617b2203cc75008e0ca62628c6a808f011c194878711221e24203941d10a314dc6584407a83a285a023c047080e275c569890d0b1216ac43d916123ce2e7a3f6c2e51b25101e4c88047080e15acacc95b32936179466644078fda101c4288587132923de2f8836d15d121463f684071322011c5928589132905de1db914f02ee39ca3f6c991008e1fb42b6856b2bce2bbc63b85e514ed1fb6023899115ee16ac43d91610fda0f7c39688ef0d061c9447b886d2a0e17b6061814d0bd91fb64c88c92880f264402389ad125e0f444db85892a2a16ac061887b110a45843dc81c7130e053450c89cb116611bc50b8407176627844d4813d10a21fb24d6c991008e2bdc4f789fb135616642b583df0e5a16ac43689978d0621ec06192fb1a2926464c889970b1226b448685ab10f645844eb8b0d173d26b64cb8991135a281c39a89cf2b66119ca4d49cf8b1216ac43d9161161a31124d6c991132e26b42c4856b132b26542d549ad93d616242b585ab110a1ee4a0e8a1705ba27924d3c0fd004d265e0238993136d265644287b91311264e29b8afe932323dcac985890b5621ec8b089f912e7479c61947d58faa001a47bc04715e9176607c904724123ffa023c0470bb2265419448f382ca059c1d545d98f02257a023c973008e24345288669173e2f8c4eb836d0b0e16ac44287b90be226440948a54808f1764528804712e6036c479812924860234a4d899713cd23cead9919f132e2e3436fcccd0d2b397455645d994a225cc49785d8808f269c528899312e60f4406d859d034a273c17b88f309b234340258915135a051c22086830d2a1b7c6a982c7155a011c74188f7184d23ce4c980db11e6279c6a989970d060ecc1db92ab1a7229924f3c53319bd273e4d38a51132625cc1e889cf19e6316c2c3836d0b5622143dc8e250be2308c0948aaa939f22cc21c49a794a2264c2ec897291ef005c4a48080808f02bc023828e8883012c26c8d812556121c16384ff2c0611049a986f491e7036ca4988f7097a113c47948f7a92623da2ecc0db143227ac2c385ab110a1ee44cb81c3076e278409489a8808f17640234973975e564c06d8a51134e246472c8f63079a059c64989730e5a0a9c7ff49a7ab26269a4d6cf7f21920a7488049a7992622cc647499d822e3b524cdc2d51391265e6a98e890d060a7c15084bd237e3dca161c245058526563c38890932756cc686949a9323373c5c8498985b2364a4c3c3d105aa535a4c0c3b72a3d25fe1da8e3682730174762408d8afa167404680ad1c2104a62ce8129027202b405180df026a073a09cc59d025204e42df813501be20aa161c3bd033e0bfc1614139878e04e40db482ba2ce0e744158e1092f3524c38e802092e746fc8d78699097925c691a841092df1d0c28f496b8e86147248ac599120b46fc482851a888f00f401d8e3f230908ce11990e52176087478c4233888e08cc48a49698b3600c210cc2191fd5258601f844291d715ac475495b899622ca482d1bf120925663b194f092af132c43646918bb233fc14640bf9cd202fc34844258ec204ec6914219884a429410c90f892ab479c61f49538bfa54aa4a8c3a302162fea4a7cfff1ede408a4a6c24f0121252e01f803b0a012526031806727290e662cc83988ee3166425e84bb24f6121c3178770928f269c2998a9a8057136437c802b0c6234f24a2d52f052100ae37d802b046e0b1c3a7493fa15e441c10c907c927b17dc1638750927716945c98cb092731cdc71646b5a9521ad411194708d6b3fb410a90008927124c35a8f19044a42ea48fc91f19b505be0b78eb903063b2a49ac5cb25e124ce2998ca0926314c457f46cba46a2a0a35fd0fb0d7244ec35f913e8d731ae4365913c8faf069c3eb46518ca23602497c56b140d24ae3a286fa925314cc29b8ca28d67495c359492393a214c44e74921a76e46da48fc78319bd10b64878291085a19da48ecfff12463b3a22ac45500c6147a48ac21b1df5244e2a5885d26f61462348c28b0d22243e1488609051502a600d80a9012124362b58bc49207553c28c851d08a246b2480d1bf0e8218b48ee851e91ff0eec53f48fb85fe0454ab1468180761a0247cc47d08e23c6a451c8a319bd23de34c88f388761f6a478c8f10f12) (q (ReplayFast.packedGroup 6 0x131463249b981b2039c9ef839529bd269e45889a18a5a186a4cfd1e718a122c601588b1140d25ce1e9862492bf1e1c66648b180562c6a440c4cb18c121461da83b714751e9e01689a68cff1e0c66445e58132009a243c2e12aed119e3c0895f154d0d6e1ad8b8c82eb19741718174885b1974647404d85c62c12015c02b234601320bac3b5160a0e2c22c404d82ea01344db417785c207a483b4175805605d46f4804d02ea05dc73b867f085a15ac2c485ab110a1ee44fc8a171a4e272a216c175278e00aa0bbc02b0f4e05d60268a1902ea01343cd8175009a00ac216878102ee00aa216c8511e8505d60268a19009a10b423388850f720f842438175110222c44b989630bca27c429889ec92e717944e28531138122c644287b910fa1e841f088b1137e267c1db8861137922c66ae89631341220644287b907c227244d289f682eb0134216846710f645848e280c300564574a00868305d205d41644487885a01342438a188cff131426489fe890f119c43d84870055183608d8111004d121e8ae8cfd0e4a0bb409544678b1215ac2d58d11098a27fa216c04d143201344f7802b0ad60f84396868308cd0d6e3c38b5c84c3316c3c18c5e825745748b095071bf2053499e404d805601343c09425009a04ac2d2860d154d05de17885990d3e4f5437c86f7090e191433f404d82ee00ac130835b1102506c2b5804d085a22c426284c915f922c639288b1137101362b5804c91030d6c130860d110a1ee43f68b228c9f1a7c233c2f101ba5012216c467110214cc225404d885a13140268894885b16ac29b858716010d6e566826182ee04ac2c48261085a344462d91e7029e0f643f98821186e0db4312838506b61c9464f442d84c216240bb856b005621ec44291610f72479c62d84c912e6349ca8a8b4f079202cc1749173049a243c06186770c9e0b242cc886f085925ce0958972993f119c50449738b1221ec8b0897282ef05dc0958c9e994b2bd43c38b24993f00ac3068781284a23c261bc53718d123de3d08d5d16b905de015860d02ee23dca0d8b250b0e344459148f78056506c0bb8c37164a28bc44287b911ed30de0bb8acd82562bd20bbc60d025616240bb8d11132714dc6348a8707a614dc2c483b70c4a30ea4a4c3b712922b3473987e302fe38520bbc58910f621f444291610f421ee48f38c33229a05dc5394949a29e0edc56681831ce524ce51a8d2714c5183601582f101ba1a7c07c80f72852387a095c02b07c60bb4095919d1a361e043cc87430c1a119c29b88948c1b162423389331a2221ec8b091e70a6e14cc61b412b805639dc09582610f3e39dc3068715955a1e0c555460d85da16241f187810c1a39dc38a85890f0218343c18c23102a327c3f14715984e20543f1916123ce317a130c02b009a24a2095ce7700560bb40958715164a0bb438a8a2f0b0e0982440cd111101098659189931a220b9c43e826115c11c5673b8715155a16242b58cf3082e34445c6887d05ce1e846b08c268e2b1c544a4417590de05d24a4c5891556344443d916123ce29ca38ac58907c61c548b091b323ce09344a447158b1215ac3f1887b1ac235746888c2305ce2e22095c02b025614cc0268b10825704ac38a802a994314dc54447159942093438a4ca187c6507a64fd161193b479c62d4a418d0635d24c9cb23082e2b024a4cb4f082e316a485c0f701f200e4060485187c60934a0f47d387ae0814520476f97c61e0c5ef402b805655e226ac65d155511666ae809d298d011e16995768057011c73b802b143204ae73b843880572e4c01587d30f06285c3c18850805700ac02382f926fe1f4c3c084d5073a116409589291396280426282d3202104ae2cc83c31dea04ac1d580d7129203e222cc3c30166242ca0384588057011c47e87d3008e264c4d4802b0bb3282c1a9c531140100ae4db878113de13640cf83df0b0e1d6417c802b13d624544e595c1048a35743f1916122ba209c8e2950701860d4c2ec876e9327011c3e98c9d13261c5629b8a8916ce1c5461e4c9d8f020bcc01589288fb7524c21d88e70d321f6a015c59900550d761b7835c960f0f7c3ac8f648dc72c1c37188b2987f22cc5dec4cb19351f4e3e98b939636281a481c82f03bd1f4e5c987d3008e0be4481879905a640723e9c7d3098a2eea481c903172727943e949038fa613140238e77196a011c3e984c511fa1e6417c8b6707822e4c8ce937f073a240a5c9c799187a2a2457f8a01029e17b499987a10d062054473949317fd240e059890b101b0a44a9880fa805700ac32288dd29261cc438b8903101925562c38b24853b4044150829c8fa71f4c023895511fa2b4a3e9c04712aa39dc49187d313b214dc5de47d38ad61f4a4aac0471cee15ac61f8955172623f44dc4b93916623f45c949558ad616242d5887b22c2327450c85890a6e255264ec5890b5621ec45985f3141126e64dc8537160130fe3cc904c987319c4706429d81860a748084b8f971e17666c68f75053e3dca14ec29d0bb12fee32e89ca97af19745604923924614dc2998bb49413169450489338a6e24ca5c9cafd0a6e26d22dcc4c5099232ca0bad15d22c216642dc950719fa156c0ba4b8fa1fa431c14e8f7c8dc72c1c2658af8808f011c3718b1b8a6e326a586c78919912bee54884cb15011b8e0238a06817f) (ReplayFast.packedGroup 6 0xb9458f8aa9076e06e662a81b918ae0c1467143c99a720f2437480b30a9a06dc0918b1f015302cc06f85bf02be02a22fdc5fb0099123e026848f19da1d943ce8aa70cce0ba4172901c8ccf1d943ce8aa72ac1123e026841d19da163c3b28aa70bf6123c629865f87aa2f6c60f940322aa37d231ec0d7003517ee3b2879d154e19f4aaf8808891f2aa41db856117b50e362c783df02ae1ca4a75922511a20e349bc448d90de3acc2cc80350ff10ffe246848f0db10d4648c8e59073a056c0af824b00ba4eea156c81d101e45743428d6b040a0d442c182ad071a030c1ab814d039d0c161ea883e8257068409542a79cb2036c0ad815f047b0174078423b8c7e0ffa0f6c2df160904ae1db878507aa1d642f888370c2636e204bc5fb025501ee1db8d88800f0b641db858f07aa1d641fc846f106a20dc41d8d5b1b5a45848ae8801012e026ca8381c9280233f407e805500521a2434382a5054e197c00387bb0f52106c37f8667060a07b41b8823d047618f403d4db98b1e0edc2b983d50be20cbc4f3872b106a026c07e87b7a2c2009c0e442598ae6027497187e710361edc1b282ff0642096413a404d809a322a24cc0eb2555094612893a6809b1074026849919e127261f489c8893333b49e38db905ca0f4c24c878117b606e462b936d1b762aa41db8d8f106a167c8b080311b2e3fec671837d0506307a6ddc3c900b61ba405981b7024636de1278cf7803627fe06b80f289330f4c1728bdb0372315c9b689ff106a207467b8aa90932338c1419441183e36c61be8ffa99ef34e46298c1f05fe52ec1ab8725029a055c42e8ce293ff47fc6fa83b7183e314c554404d99e233b46d891a11b6233dc58f8b85083a01346d841b986d6315a026d55f0f020f4c0dc80dd0d5a0132134c07d0035013660f804d255645da0dcc2e3076a0c3ca89844d106e464c40c826913fe07a4049809d021a099c55481b9048615242a683eb01ba527a6d8cbdb05ba36c433e955f109a0bec9b6820b215136c65ed841d2abe1e046d88c1f1b6e315a6dcca51163d36de1be955f0cfa0dac813404d838201326d8c3b305ba38c45c28c57048a0d946d88837232607a4a874db1889a0fd416e8b3090130bec172910a8fd300c4506407581ae01d2135c2e30fd21e84404883704d60e2c22641c5818607140c94dab824a04cc00d42a9a2c20aa25c1c2e506e20fea141c3b706ca0fcc41a883722c21e84a908cd71b5639fa026cc8b2abe2aa41418cf1009a4682141cdb117060a0c5ec4db1970a250c5ed404d8f0239145c2804d19d9093e12793ba9b5705340e38541140507760ed81dd104d369e72c80db1cd627de95592b9254125fe4bf93da937f0e5472a499b937e266c4fb49bf85ba0b5c4df43118cba0c424bfd1f112fd369604e88068e671a743d987331c7136860b58fd89b3b1e44402414b8296050a6ccc6450ce21bea6c7c3d105b24ee2473c1df11cd11be1ea87e30f4211bc98a4d8d85fe3a4220eca13276610726c5c36b04e93626a9083712529361e3948e709aff0274a5b8d5c9af3259c152841a9aef0f441b282ff1b6234a224fc2d506ca0bfc24f4d699b3a4f426b2c2d5029135861b284989abf0b8c0a44d5b8ae657aa6acd44124210cb619693289aaf113c0104915a02611c480748e1a25a11cc7944877883620d220eca13246610722d6c3630ea110764708d5711c221dc5098a17140e1e042d689cb27ce10744d4894313ad16b64fc88e110ee284c50b87810b5a0b749e389d68b5b281c50b8d590b5a131c50045ad93ae4e844d483b7038227ac5038d5b27ca16b45059251274a280421e854b0852245410290bc9ab727ac1e78ed1141d35660e089eb05d25094507816b2ab121de4708a1310ee355e52889b690ef285c50388770cfa2fec6ab48778382285c4fc89eb079e281c9d089a90ae60edc9e389d705ba0fe441a883722c21e846cb81b3141e024c3c785ad059a4f949288a0107220e7443b8a0a8b5b1e3c39a85ac90ef131c43b95869aaf1e3c82d48e191c2285c5098a07274219f45fd8a01098e4112470c8e11432285c3c289f891c3281c50c88e1142e27e44d48a1307aa0edc2b9935b13ae39742b082dd1396162c1fc8a0f106e1e8492681b11416047c4f08e5902ce059402e924d26b63b2402c843b0565238650388e1136d34fe69f8a189a9326dc6a1ca19141e34fea3d89ea91c327ac50b8a1913f226a4470858f076e0bd42b0809b06d60b944f3896702aa009a586cb0d18e90d761b682d9286e0d7269ed4ad197934ee129801a9a6f1e246734d29876a0f447514d25a3462f8a690c5a514a22a9a68bc3c326d1345634187d28c3318646754d1385fe1ec22aed2710722483c34d859f097a451c91481430c8a157437c4d0f85a6530200cc0db1cb24aac25e80191b0e01c419e4d0b9d4e3142684c1e92579341e4c38ad29a072dfc4c38bd499ff0ed467ac4c905c621aa310d1610c422c62667cad105c62aba64fc78d261130de06182ac91ef23dc53f47b187ae1ec25d0c26f1c7d2d46174875f07d645e412683c510824ea4067842100ba360c6eb4b1b87824df257ecb51130e2e82566c36d18a127fe1d982df03d2543c1c683208f630dbc3d8426985c209a23e5c64b0f9527c62968ce693df23f464949ed8d064aaa4e4c0d929c127062968c84937b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e140f4804d0eca005417b86591ab63fac358848b0f16236443484d2809b544c17882f705a2322c5c28bdb248607a41228267232620dc694401581d600541798b84802b307c075801505d22e1200ac053009a13ec044801505a2322c0a5953b07661fe441a8cf119da2f6c1568c56829733c46768c8b163e2b945ed40eb8112014c00a82570cfa557c07582ed0296307c12b955f0cfa07a458e81b882974c149a68805269e10240a541b9a136102484240eb84ae557c33e804d0f3a05cc27d8381224d022602980150f022014553405385ee014c17b801505f20bc4044934f183e2e14321951305a2082c075408985ee0224029cb85183e0b4417b82f905e2005402981b90772322c1b887f9106e2f6c6788c571b662c1a0dccc8b24860e04045c1b919e1022617c8c1f2b0600546638c1f05ee2e141dc82f105a2022c0448d1d27d648fc982934d061a052a044c08b002a307c17b8b85077207a417882d11bda33c45ed83df0111022e00a82f9198e307c17b8b8507720bc4168808b1a3a4fac91f933f26a24d34120830d99e22f6c1228bdb07be315c9b686671a82125c70b4241998e2e141c0936d1e9e3e8c86090cf013a13c4554942119ad022e17c82f7170a0bc41688c8b17b6091467883df077207a462b808b0cce4a5c9d58e050ece3802075cc8b01170ee40f4953b26da378c6788bdb01131bac62b405385ee014c9a7824105f2307c5c281e92b063f9a029c2f92a26014c07782f7260a0c341208c1f293a42247a486ed0b7e331a029c2f92a26090417b830d183e527402981f926a2066c20e92511c39014e1788edb237e1ac484490831dbe3fac27b90810dda022c02980eb1e9216fc044430d85e20be417b801504ab0b44a89825484830bc417c82f7002a0b441b1830d00ee1bbc31d86e5183e322c573924307ea20ec400949d04811bbe17b8b8505ee0c3460f930503d23fac9438cae861b0d8c17882f905ee0054168830d0dde1b9460f8c8b15ce490c1fa883b10024d3c31d83630c8632bc10587751ada07a45988b4b040a11e411f47759fd611e477546e586c60952186c2f7061a34740328cae861b0bdc60f8caf293a3fac23c86e484ab307c18688db24862e146788b1f17b6095462b46eb848a199a186cb5907720c32372c4771dc91746005800902e10c365ac8bab191a2fcc5788c2f2966095612281a10ccd08961028f3284470954186422181da22aa00aca51002901ce17c8d9c802b00543c88072829708940a5822304723bda0a5d0cb04423cb2039c01505f2201200ac14b009a13ec00a82e90cfa557c0399026802b005437285d102960134077932d02e60e043d746e58296013427d8173002a1b94174867d2abe0e0481346e5809a05cc07782fb04f60e0492046b38f1a37ec0a1920e80cb019447c88e080cb11ac23b84791e3900de34d8036802b052c026801509f6019435982e92abe409a359c0650296013427d86b30c764db437246e1a5b20aca359c0650296013427d8015204e3cec81290230d9212546624225a2463c4c11290b48caf3e040be8eb880cb01940a5c6570dde0054322814b241d195e00a869b0f1a1bc227bc4f71fd500de3c686f10e961d1432186450ef21ddc1cd839d0aa615543858656802b00dc00a82f700cb01cc0264015806e19f444e86e105e21bb400a806500e705cc1c04015802a518a032c41d0cfa1bb4370889d0ffa01cc33e86eb00c9194e06b845680cb4fac5084037806e0bdc49a89c3006e0bdc49a806489f70dd41bb8bf280cb0ba413e84fb235e019492044fb84fa1ad201bc67d113a1b8417886ed006e1ff44fa820b02d626cc9b68fca89ef420c4849080806f19f437686e1113a00dc3fe819b00e701f40768f10806f19f437686e100e61bac44e875f0d6604c41e587550eae495c9a384fb058e13dc01b86530aca1dd41d746b38eae18143594c81849e006a633cc8118cd37360578dd49b9751047fc4cd9876e15823e5c7cb05ca0b645ec4c899c8e1cac66c47cb97560b6c644414180120502064c0dd03ca0b2202bc0570f9603226dfc5731d05148e2cc80b90a450d7e16e82aa80eb4c7c03a807d00b901d6052931f0172510403a805c83a301bc0cc41cfa8624c7c06f410b8496152c2a481d1039e0e6c06980df06be042a6dcc07f049536be1de8245130e20d420d8571077a20d441b91610f424714a8395eb0362015404c80950ee53626a8081909aeb0bc434f8d749ab73474a7b47118e2217c2538ca7122d6500a696c3e102ae1ca491394ea93930bec07b497f877a502241fc2d7268920a65ee820518b1096e12d8826901321dc4c344a781b6168425345f581b6168494e84a7a4f225c491e4437886e129a256cd1d27d612b2132d50f0bea09923fcc3f523fe0f545ee41cd8b4207323c9c2fb1b5d07360d2848101b607342b28e03243114fea498410835b1e8497181ad0a7e1e4a3b9c1130ee51ab62cf80dd0d5913d62cc80b5034613d2356c6ad24f109660cf83b5022a09623ddc245130e47c4a8746ff876a25fa153c35100fe0a9a36cc3a3061234b2343c80f0fa5199e17f87590bbe20a43b38821297517ee16a83b7033e1e843c981b48b7f3fac24a9084809b0134663448f85d209342d3404d9916123cab6804c87930ba412689c8809b33b4247804d0eca2a9c20e85fb0792) (ReplayFast.packedGroup 6 0x197c3ce84a7246a12a42e083811a8e124a32fc0b70ce64f2c47141cd93ae045c5e640198032073432f86871cc65862343c9a713ad197e0e788b0839b043c0e644db91ea0f1424b41cd803207340de8a54839b006432f84db039a1a1a2d6c78917bd136e34b86870e3e15ec2b683f1034a169406d85a1247a136c2fa92790c621cec04986690f3a23c42d6832e8d0f1a1c296853317911a5e0d280db0b4252f433395cc8d0f274429289d28ccf1a6424084db03be018421a94be8cbf006434386670ebe069432f46678cce1e243c38be08ccf069433346878032069445786670cf31e1c5f14667828e197e2b1892280af025402b401994a20062329c789142d0fb616a82dd171107361f6875f0af60732071c19d06fa038a326c4c90b0a0edc16e91e28b7f0ed416a94c080330fc40d280190b7e1e043c388f105ee194c326837d18be0b64742465385ee02dc3398c391b9a1bec96f84a90c8602248e345bf8032194c2df4453878a24641a8839b08a5194e1e2891906a20e6c09981f106fa0cea326c9a7143116fe44880190b7e19340de89a70a7919364d489a7034a036c2d09279247a18c404485d58a662a722dfc019076e16fc45889a7141e12bc4f545bf8b0e0edc2b083d1016e0edc06d85a124f203dc34182f709a6285a087cc5501b6168472c815f021d14f64d481291a66572c505401987e200643c3835b0a7a0df472c8c5f27da49da29ec787143214f44d344f786c634a427b8c5e8a7b036ca5e868318be0db469484f78d0e20d200cc01909ee042e8bb93fd015a028c08544f789ee00620e7c1cf0266073c0b0807f032513de62a84f7171a467c5bf84af169d13de06d85a118aa39640af810f07a2261c41a915d09ee1b7a27dce5d199913de06d85a11cb2057c4938683097e12246d5824b00fe5712087d23d257249e200cc10f02520f1c69987cd09ee1a0c094801889ef269c27b89c70a4a271227bc9a707a2261c41a915d124e2862087c10f09f6036c2d084f724f113ee4d389a889ef291434183d1130e20d48ae892715590abe2d080db07a20fc40e081a5090212fc34180ff055e266c16e84d3171503fe2b683d105aa09144c38ed5106a20dc40780ff0f4248e4af58083005a015a087d19f01b6043c27b89a7139513de8cf80db021e0f444e580db297a1a0c8cf84d3171913c60a3841e89a7161ca79892703061eaa157c3f91daa20d48ae8927139a14b408b8b7b124a2e02087c56d07a2070416a82451cba261c76a8835106e203c3d095eb005a025407f80570d0652f45c9405785560abc0ec805681ff067c07f810f104e1d6450c44af85b20dac18244ad8f0e309a24bc37d0e3e3b743ab87510612546a204c2d907f10d862958cb086b31c7ca6e430d816e19cc79f88e285070f4c6a24223834a1d7c1f691e9117e22ac111827e84ab163c0ab872906c1090617f83d72aca12ba0dcc3e50f3226e2075c3c31839022e1e9807a80e701fc0c7869680474fac9a786f2802b307c01188fd00460bcc5c28023002a01cc045919114560bb45ed8cf12ae6315a045c02305f233b2039c0730047008c64540899642136c42a4053890215ec8e7922f236d00de17f82051b2e055ca774023983e0dc401b8ced0766014c00a82d100460224174915317b62aa48ff883522ba29440458cf1142635ac29e955c8113008c8d18023002a087c1d9805305a22f6c8ff8837170a008c554819f14a233c45838c56804700dc67683b300a600541688b1f07a60fd441a8837107645843d087b501120ba432f8cf12706167c0118cd72a42454c5544023890202dc2bd8b21236e32bc32c84270c7e008c0d486d70aca338c341948b25f50226168805307662c7c1e983f5106a457401b8ced002a2e1404480b50afe06e45ed81e901d61e7467894010d06120406e91b7097a12b46a38feb0d7a425a075c015006e014c58f83d305a20ecc1fa883522ba022407581b98afe02d40d18ced280633c49c1848100d6167c8db864d0aca48bc93c80d701a21fbc02f84f52671052e9dd8cf681132e14168805307662c7c1e983f5106e1e8401b80151552548466b808917b607a40a5879d1c16174c671814918ad052e1688015006e014c58f8aa9011203ae3568bda81130ecc1e983f5106e1e84a908cd70af62e140d08ced15ca06b467893830126120494e91b7194e167c213922f0cf212e40d492790baa194a029cc1f006e2a9c3c082d100a6022413f91e9117e05343418725170a315c174880317b64db44118813186e22aa044c053006e2a9c00a82d1170a2c7c1748bdb18ae0f4c3af814919c60a0c5548e690afe13d2029c037154e1e0412b804da3420bea01bcc1f19160bdc5c282f72486013401b82f1002a0b440298cf117b60f541b881e9048a1fe441b91930116343c1338a130126196410f826526322aa42b38a991911014e17b9243006e0bc400a82d119e22f6c12283d103d20dc462b805305fe199c40b8321033e04343f78aa880a733c45ed936d18ae0bfc1ac404d99160bdc921803705e200541688371009a1fe441a883722c245748c98cf1170a2f6c58f81e9048a09942a48664809b00dc17b82f104a900de60f8c8b0f1a014c17b8b8503d20dc4026801505ee356c01b908880a70dc417b9243009a0bc416886591c620fd441b9193170a34245ed404d85ee)) (q (ReplayFast.packedGroup 6 0x339c3c0949309ea524c3c088f10ebe0b343fe839f0ac60d4c50444098f1232143c09493081213d6458837d11e2065e0cb87fc8813524c3c4878111e21d7c16687fd073e158c63e853313f20d4e1be819788121ffa055c0ab19ce02ac2558019032e2c6427a8c8506a62a8a27acc8507da314c9fe80930d2d0fb64d38a0e86a711b426484cb192d09b6264846c832f02ac255801916320f7464282dd032e09b41be8aa3076e3b541fc810d106a45846cd914c84db2a8c4a48a0e832f211497f95cc815712ac00c826d191e02ac5918777032e0b64458858906fa4c7c1e88353106a45840e4914d01860534a218e6308a212ec02e8ed5049e04343504197803212ac13680ab191e1ddc59183ed233e56cc2c488b106fa4c7c1e88353106a20dc8b087a103924534061814d2886398c22884bb1daa06cc0868093032e01fc00d93bb07460e54a7644bb953614c454340bd80fe006a055c019095609b46479493164613d425d87a7263e02ac05e86830ff20b641a947f9906a4574a008cf28f4f13fc50444bba9261e9c98f87ad09760b543bccb770a622d9225dc4810b3216241e88353106a45848ae81c9229a030c0a68d8109761a0c2289401072e1de467947a78b4a1d9c504435387a20fe41db8aaa84db12ac00c826d06a61e9c3bb88b11cc61fe41db917b0a622a723fcd5b305ba21ac3d5c4c917791e9e4588e630e091dde2f188b08df74574465435385ba524c37d858906a64c7c3d685e32b5a1e9c05587770a621dd23d3c5890b320b741e8919f10d60fe42b084cb106a45840e4914d01860534981923d08a20e5c65a87798e6a0a1c42e8ca686a71bec16e85a50ece13d41a987779946132c5d98a9c8eeb45ec2b08cb48ecf2494377879d1bb90d4e29983528df71d9c37d47738a622c023b3c7ad0e0b2bfc2988b108df70b741e886fb09ea13fc31d86a48df71bbc27a8b1105ba0f4431dc9b7133a28ba136c4ab00322bd413695930c76324c36f88b28c77564c458837d263e0f742c487350dbe16ac43d887f22c21ed40e3814d1062147c228863b00ba093c6d586a1803601fc0cb463b8e6a0df433e86fb0d061a844bc87530c760b6c36d46fb8e6a16641be94930efe0e6c1c8839d1cf625e401095d10ea509b6255826d09fe26ec2f188b50f7e31fc4ad8c6289ff1c7c26c857b09fe051c379c427035113d61e384f5117109b637787c08157524c1be931f0dde0f1405e86a70d420a1c4bc885503e648dc055826c817b02dc1278481260650a4a3f801b089e02f2377c7350ebe1664a49871f09b2012c2b1887511ca1c84a3780208ddb14cc63e46eb816e0a3a372c14707311b7e26488808d4b28a4589844b19b11a662cc940e8d2f2dfc3528cc289eb15fc0a384f48ccf199c16e82d5157d199e57982d7156512ae2558b9089cb28443a6870289b701542d044abaaf2006426d84ab0cc213922f0c37d2926240c98144e595a617845f18bdf0ede15b41be84e50b1216ac811887b2a0a2e7a2f0ca551a5616ca255c61f09b509b61be87350ea609b442e84ab094a529c9da44dbaaf2199c5d785e109b61a6433c45e1aaf20064569869717c6314c52a856d0bc11a5eabc869717be1a6630785b28d2f55e46298a55076e15b400c8ad307a616244968b9f05ca0dac76a832f1cf21e9c4f3468785ca2eca333d57911ea16ca326c37d08fe1ffc3fe85f58d2625e22f0c3d3125a2e7c269883506d647f22d9c849179916b6a80917089a716248b09505229a0724197872b02aa134a2d0c3bd25c602540d8802d0ee514f627a8e6889cb132c5dd44db8b5a2eba269c02d004d08362658ac68033006410688fd175d083647e820d00322fda253cc230f06309a229c8c3260a3bb2106ca510419102638e828687430b6c31f86da855f4c6c3d7420d841a23f415785a50f3a0abc0e7837d021606942d284db01b6168448c8e5908a6043c1cd83910742056c24994c90182122425f925f09ca475a15bc3df14fa28dc53b8783043f0b5c10f42af86fa042c06d85a112323964229810f07360e4424994c901824d042448189097e005c41786411d55083600c820d11fa14f44d381bd14fd083600c820d0f021c1415b8f43055d0ade3c0870511e2269c07f8c7d0a6a31aa106c019041a269c47e89f8855f23f44fd420d803208342d980ff137508364f788fd13760f7c2c3856d0af6129c9aa85f516421a0c04988bd041903fe0d285a10cce4d5200cc01901fe2e42111cc051cba2d0207fca5101fd04e61e5822281ff03fc00c82af0272134c2048a6503ef036c2d089191cb20e440ad815f075607dc41582b689a71e2478a44098ada0f4462a8409184a302c3268c1a881331541db85870ac2305c2578be88273006425680ff0032102409c40a98bc234e437481230a9a02a209cc3f101b6315472c815b02be124c09c83ab248a299c53084af14b1102607f856d076e0f4424980932bd61e8441b8408892724641ce8e5912ea4eec6dc42af821e03fe528801901fe070210fc5870d0a19749fd40ff81fe006410f8a6481ff006407f81c1934e278207fc019095a006407f83d101b6168493c86830382309c1db84d313b614944ee41c18b42036c91e92790c620edc0d2866701120aba07fc59d076e00641f881c1034a169406d923d24f2113c8df81470d06158c07f8b45016e) (q (ReplayFast.packedGroup 6 0x2b0417185a50eca0f543ce863b11be2c4221ac435142e10d44f88721086a2c8c2c48aab171232743f887a11af61cec2ed8cda886b1c8430f8435087226dc30f8d428873187c21a8721136e28643718589140214c426587cf141510d64d084350a6e2d9a21ac435087224a41ac810d0be61f8c39d8ca0886b1c8421a85638a5a2c6221ac5630de615ec21a88ec8de71c842998b108ac71c8441587630ac615ec37988ec905f1c84592482ba9260084187861b0902113c2cc81e501ba130a329c65313e51b6602589ba84a75894067d1631a4d029e4d388b1141d024612980cf090a029c04840d581aa1b6231bcaa31b2e29ca28fc6370a3d1ffe49f87ff1a69208e63587871969205e556878714fd20263c38cde90073d0c50c47ff9e0624fa3fcc74312551f6e1f494e08f4f34ec8e14777a02208ac821473b877a15b40d841a581b20fa40d282e9049a0f146e480b71c563862397c2e9049a0f146c14721861e468c30d46f98b9e172c39d4459877a1162371c56d135110de2bd848101ae03441cb8437003513063af859f098119fe00c89b68ca7278ca3d89fa8c37005c29684338a5628021bccd9713d50a7663584cb191d04f632989f880eb2c8c3c48af4802f005c42384ab002e00ac09e8075077e0bcc8ad839b1dba25da03ac07509160fb203acce700ea4644313861f19d622cc2658ca8827b00ac09e848b0cfa339c5bf84c9086504f600c84ab002e00ac58c813d053a1e04a0683e70c310a766618ce716fe46441bc83bf0c3e2a8c67583bd0ada16240d086851b7a04fc99988cd05fa05343d08d851b1104f6015861b141d018602984be8057005c030813d0916198401541e78a622d9a09ec01700c2122c0158379095604f43c086e3035250341f3871528820a745c4837908260b44a06839b077e09141de8d7f03ce2d4c19d86b50f5e1c7428484ff9062191a14ec7830cfd04f6255813d002e0184245802b077e13fc37c82f322b60e6c76e868d07ba15ac264829d10d91be6245802b06f206a437c8aab171209146ae83bd19e61f8c20d8c5a8df323ac556867f92862e3227fce77002d04f600b80610956006473b8b2511d62c8a05ec0d701a202f2030c061002e04f43c08d4d09fd16b633f8ccc89ff1e04a0683e7077e0de420982f3073616b448f8531127504f600b80610cc2005c030813d095639dc27f8cc906f206a473b84ff2b6630fc66644ff8f5a4c7c34a84ff0d1b32c42988cda89ff0de40d495ad09fe228c34288b30bda4ccc26587a1029a1a3408681b1077a2d9a27fcaad11660d4e2658a8883bf4eec05c41a9a63e04bc9fe80a3015a0eac05c807d03210186458801703520be41bd94930f3220bc0ef8060835322c41a98e7709fe13642bd949325d6012c390842700421d8c0d446e385e6104a27fc79b08721e0c5044353916213fc2ec88b109fe24a209ec017095600641a9813c8b5b04dc2d643539cee19841a995990dc62c2a1a9c5e30cc239dc3d683530c991a5617980b701f6093c349c07f04d119365918b2512b62bfa307c041033104f600b84ab003204f2030c6f70df2190c03045db821a0d6209ec37b136e2ba41b78d588157166c3af84810af606a420f8925111e109c06b839723ed005e2558019015604f400b8c850bb62c641f6860f0c9a1a543c386928d2b19340b981a1130a2a8c00386938a7633aa326d19f16fe2a8c6ae87a1106e363c628460f87da17864c689768bb704f400b8cc289eb39745514075934e281200bc13d015612ac00c88b106fa13d403a85e1002e1e1c2f18aad18be183c1ad82f72882176a307c3d105aa362a00bc5e100ea183c00b877703420f4445884f502e6467c32687590bda184c349800714891a4e12289871cba21dc539464d8d2a2e32307c0171162178c5178e5d1581178603a88b109ea0df4a498af70bc21e04652882f0bc6005c53f83dd06b635743f181df22c225040f045e189ea01d457a87770ad2005e45882f71cc64c7c00b4569992623dc2f6407589ea31d44af8c75116213d498f8b090eee398c2b482f7002f1f6c00b807f00fa01d46404569930206841e888b102e613dc66687590bda184c5b88daf197913de51d8a9514d60914404413d815612ac2b4813d190a13dc3c3838719d513de27b8c84870f1e341c344f792ee21143138aa312920edc50788a90c1e33ac2378899036620d404995271a050e1e24082170d36167c907884d01ae12e439791cb070d04f62b480ab09561a4c3c09493027a1e1ca0e864d0cbe0d6c2f080c326061a0c0ef84f7105d17861ee858903921fd440987a718bd04f609e8a7f0c9a31f432f85e08c9b12042cc949309b215ec025872100c200840ef88828bc350743c0835b117a324c32680c3260617843418f4329561f8c40787d3186519363c088bd29260f742c481c90fe21e84a5589f906fa20bc0ef864c8f4f091416993e8870f0184378413d827a0e1c350c57f00d602d44904693815612ac2b4869309fe197c2cc941d1146226441a89870d2f2d9c2988b788d2713fc3e04569815600642b48b19283a32922b4c0190ad22c62326c59906fa4c7c93c942901a236ac05e819a8ad313fc00c87048ac722542988537136113d6a49878d0e6a11fc3fe869312f20084322874e88131e34326439f8ada28ba1a9c56d0ad228a2055c0ab0812) (ReplayFast.packedGroup 6 0x57c8d1832f160e23343b58725249213d2197cc5517a9057e2b6819f07b60d9406f849f065e34040498bc101b2057c07944fb856e05842898c551545127615b849d18aa2e0224ec161056e151427d8d25093a198464944fb82c20adc2a280ad09f6043c1e783651a0233322a2c51318aa2a9227dc0191b8e306a15bc633052e006427d8cf911aa1ee415b81c311fa2d7215bc4fb19f223343ac81610a2618cc14b801905fe0f5c1dc95650de6067c15b866114fd0ade0b085130c660f5c14b801905fe13ec67c88cd0eb255940cf83b90de6043c47e82b689f72e340b08633021e1d9c24e866109f6324a24ec29700320ee417f83d7021e1e4c47e856d033e31dc648809d0cba13244bf883f1016151424e4793833e0a5c1f882d50f2635da3b3c513155918ce6928cf911aa1ee434b81c3234623f431946ef96fe34645ae46d98ac22da2354c3b30ddd18ce2958ba282c307dc0b044f5990a1b64661425b87aa1d641db819f10f621f4442915d0f421ee436681b30be2535c1a3825a85870f441ea8a5682c3294431991a3058623f462a84f481bf50bc1cd8161286215b4395810d2822037c0c944f5833e006408784f519a6311c5ba8bc9093e31e227ac19f09ea1aa463f44f589ea1c845a4875b972e3974620472199f245540e14633a34600641618a9f14da18cc62a8a968c6733e446a87b903861c8227acb7b189632fc1e783651a010b0e8d1801909ea54841dd87e30f42457441b810f0586149400c875b0c661d8e1b883f68eb750bc1e68161286200640e183f715fa0d8c2c393d10e4a38bc0cc80df80fe037a27ac8fd2346043c62a852514f6293c51f84f5151d1aa68d18ba718561aa4a3e472191fa29e2379c2d50ddf0d9418242c391fa0b0a36ccbd516fe0f7c330821f19cd0b0e05685250db21d6437791a3123231541e68c7116ae2ea41618c2c8ddf006497e8bf08db3149462a8c868d532d545838c2a8d472c8c2648b0881831744b1791a501811a5e8d180188ca7069c26e84c08c7721f444287a10f72261cade45e3992651ec61940ad861e02b400b80bf0a1623d44bb45bf930e47c42df44c3914e130a206cc8502ae30ca056c30f017e23d405643c795d22c9467c8b18832322143dc8b2312c60f3c57441718f1a5052056c30f017e468c206837d025e0f1c9fe85e3014602b4a7f83071bd601f40b881908c2716242d58d1109962d7a269c56d07a6134c0ed841a8bcb15b41e9858905c6258c76a8835106e45843d0914d03924b8c02a80fd0132025409080cb0f921f42206c40d0d2d147e4cc84438eb2184a0f1c37d29261cd474086a90d46078c4bc94f90ea5103620691a30e0910361f485892b5a0ef4221851f081a179463e8cdf12ee328c62488610b56131465e85c38d3e170a2f2c4430a3e56b414b85310bca0f4c65a8965187a134c312c835134917962068c6a8a3f36d4221c5892b5a0a5c221851f18fa25f466d83d31a4e0b8c41a88371daa45843d0914d03924b8c07e85e48a3f162414b8531196231ac1e98d2705c620d441b8ed522c21e8408e8113229a07249718965004d110e18793dd017d10e6638852518dd10c62988a3887d32a742988a8886b317b463642e7aa0e009c8e242af82ae279a129c86f0a3e083a0b8c17104a601bc1574253a48251dc0378171041e002c992415f81ce057c0ad86170aaa03641f4807f049610c43d340d58df2110a05fc61b04a602fc06a82e7027a2d4440140d584a60c3c30d80d516a21c8412683c50eb622c405f8d4881ab094c187861b278e02fc39080d51162352206ac253061e186c17485a501aa1e7405f8721203a0d6421c8653061e186c129824d078a0ba405b829129261b6442a443985ca285a1acc9b505ca26aa06ac253061e0b9c30d40bf84a60c3c30d80bf06b2269c1e2824d0eb603544784359817e1e04129830f26ce186a05fc253061e186c4d380bf01ab1d7c1f59179078a0ba405b80d5075221c206ac3c5049a0ba405b80910e5e0a4448780d5003502fe4d38253078a0c3c30d824d0eb610e42d2830f0c36094c173879d05d20d644a480bf1a66407429b82e5150d02fe1ac8253134e0c3c30d82e9078a093405b8291051610e42d282e70f3a18942bf80bf294a0212312c9490b4a1e7480e82e5128d0d66129830f0c360ba41e2824d134e02dc14585a505ce1e74312871f13820d6419980848c4b094c187861b05ce26ea21cc625061e186c12982e90b4a0b9c3ce901d05ca10e2312c253061e186c173872115e9176ea8288348ac7202463e425384a60c3c327861a88330c3c206861a84a71c841298419134e04f40538585125e285c4db89cb13f2281c1da82e307a613248f1441984a6269c50b830f0c36094c4d3841927c61e6a20cc2530e42029c21a8585134e281c1bcc379083110d64d389b684a706f41294379a2c20de2129c30f0c36094c3c08435234223c221ac3bf27e5094e1298a1704a610d44c984398e422c8a129c253086a1c844db89f91352272c1718bb309962802129c563087210d42ed8a7f1546094c52245db886a25244e0456388721c842b14439887216242ed863b233e25241e986248c7710d44dd86ef1925176e21c8589086a0f842ed8a7f233e18963128a728bb710e421a85a512921d9c4dd4439861e186c21c941b105d10e621a872115ea)))) (q (q (ReplayFast.packedGroup 6 0x31e12d8759076e15b41e985890342261c16a846f106a3b540d9916122ba077408d8111012a45340e4876b0a22031c39f928c84930764062824884b7068424f81ec849307b462442238a22091a0f6c3b70386134c41a41d9818a085c66f415986e2214a062c3d30975001604380ad000a304405685310a4a03145fc8d5d013a1e8417a85ed17c9031605680c509563974111941d181503161e980ad049207b46054005810e02b4608848b076e1ac41e985890a621494002898705aa091441a8bb31daa13448b0880f022604744328863229a07243ec889f00aa0314946864b083607642e385c50d160aaa002c0ad0a4a14c4245856d0d620f4c2c48173095609240ac825b0b5618941db916109a6001212dc759076e15b41e98589034221ec43e825b22c207743d0914d09b60722124c69d1d0230620acc0ad184d021e04384311479021e0438a9c81970d9415740878dde0ed404383d30b1206840b98159130e091441a916122ba14c4292914d039201541808a8b0eb2127c3b6876b0196209c344824886030ed4ae482d510d61e341808a6b062f07a4181c2d50b7e12543dd43018342377c6bb41598dde0c048b0815886031bbc0ac8a55229a16241e981c90dde0ed435881730a4a14c41238db51515091e8ae805503421d643b6876b0c3a091c41380cb0836092618187dc848f091c12485b0810f2914ad68317010e05641e9858922c245748a68217153e1dac33285110b322a5a043c317010e056641a8df6800b0f4c2c4914d000a0722043c589069e14c424586b10b56134443187d90a4a0c5c1da83d302e645848a681c900aa021c12280cb042e2a2a065c1a10eb2106c413830102b1021e02a848b0d621344431889f0f920ed40b9800501960d7c043841b0d1d0d7e1e981a122ba500452483b505be0bc455688410d3a29cc1218e4f26c50d3e319831787a602b452f862522c2457410b8a670a4a19942cc8a60840f015c10395c9062e0d3c2218779076e16242748b6b122e3444264887b10fa545423691610f420d7c8a644e987a6047c1728ed48887015c10395c9062e0d3c1e9844309d20cd465d44e987a60c5cae4834f0977047c16f8ed488870d3c1e9817505c62ecc76a84cb023e32521a7c3b7015a0d3c59e8b4309921a94435434f8b1202b43e885ab184605d42658bf8862f572418b83b3069e28ec52184c907d30b94435434fab920c5c31984bb2b9216242d58d1115f50c5e0568a6314ba33fc51a420780ae0fa41038317069e2de21aac3d30b1245848ae914d0d9a1db4288868326062dd21a7c3b72a421e8441b849c862f015c1f4820702e60d3c18b8cdb076e15b469388370f4206cc04986ad13910c5e0b9805707d2081c1a783b707a616240d0835519ba1d6422183171795110e4bd83b70ada0f4c2c482971bee20d441b91610f4245340e4835f836218340d9435582e6015c1f48207069e0edc2b683d30b1206840568d2705c620d441b8bb31daa45843d084cb023604448a681c903660d54415802686ab110c4c1434f8ada122c1e985892a42047c29285310fc61e8476a9161106e21f416a82e3229a07240e185ab000b015426888630f921f640024207815a081c59f85311675081e056880b182205cc2988bfd0a6214941db856d07a616240d08d2705c6202441a883710761ee476a824522c2203c3d087b509de044c08e84e9229a072402a80c50b3e49e4341835f03b216843358355040e0d3c38087a90eba172432d87bb0bde1b5a405c3b70b1205cc056880b1826303c2b085e4901716241db83d3015a14c440582e310123b54415c5611115202e29880ad17f920261db856d07a6162469382e3106a20dc76a91610f42044c08e914d039206cc49b80268fa30f4c05688850f72535c352c2df05ca2d0a319c88502e31ee46fb405781be015c35286970c661f44588852502e11f4631980df0f9e2ae45818b1307aa0cd23e7c0df126105c6a9087a102e220dc5698987283a2aea352c0570d4a037c5608b0902ea2c8a352c0df116d199e56f8ab115b205d450f405781be02b402b8217116e067c1db87d1164a1d642c383d50cce2ae43528acb062f261c16a8245106a20dc76a882722ba464c18b876d13da0992352d4fd1aea1a7c2cc961e8ccf0f542c395210a4a1f8c8ae876d0d064c0c58c417182e2166c58c405781be20241d9880b0cce22dc0cf86a50b3e49e434187cf15722b2c4c3824507a220d441b8ed5101e06b408d811100ad1a964d68ed5023e2c3c3528aca9017037c40486ad116e2c441d980df2a4214c43d088370ec60f545804809815a1f4656d853115ad1f3e08f8ed50f4f0f4456946678cce333a3c9c79316aa548459c47939aba1cec637811f17dd099e16982451a1e099c049849501e64c147f54767815a2d12377c0ad14c91a5e06f8a2e8c67037c2fdc0ad15c11516a908c7c89f71e84a908b10893b0dc473943db9bee0dc46e884eb15850cbe17f83652a690ade2958b6682c314ac544415f87721d641ea844924ea13aa06fca5101be2d3c08780df02be058415b91a3188a2e7c1ef821f18b6198461942b78ada1d648d18019173e261c41b85fb0126124a0b0c1610a2629ca0afcc5f01bf0adc24e815f0dde0cbc34b836501be2dfa197c1610a26315451f415f821e0adc24e85870d2e0f6c0b084fb033e) (ReplayFast.packedGroup 6 0x441038a7f02ab324c5ae8c751aba1f8c8b0915d0be6541c67e851109e9004608d801100a5046e06f800500aa2bd437280c78bc6321202ac053000a015404ac69b25564bec3c686b30c8a50ec378405580a6046c02a8005012a031c0aa815f035a39741db856b034205cc0b084c51222001a0d6ce5d1719057e59a84ab076e162406f89ad0d6205cc6ae87e322c245741118be282ab29540aa815f02aa0ecc2b58a47147213140b0d51510d60a846a9415f876615ac16a831710d505562b580ad14b628d426283b505aa21aa063c85102aa057c06f80ad181233340638b5f0a562db42f9883507b5057e2558b2b178e096c5ca415590a213dc52540958236037c4d680550492057c0b083b702aa39745618ab50b0e131404a415589562b545578ac70b0e13140aa41618492289450d8a1d1462131431d95ec82bf037c0568ac9144e2b6455b8b0b033e1d646bb8ae282ab16ac43e88850f721e84af5914f033e35740af8b0a8237014c02a801185e235d434f890b097a00442448639011d01560298217000a015408d81550dca05840d681d703b6031c5bf41db815a30620ebc5890a560bd41b880ad17fd06b63728cb50a5633aa0b0c6e517aa14ac5dd4155800a046c3728aad154651ec539411b81be0014088c6e515fe14ac58c409581be3eec8f140558c9e014e0298c8f02220154029811b012904460298005028e0e64088411b96ba162420b8c748223321407ec52b18d503162958c6d28f630a204dcb5b1aba31ca04cc87b22c2541c43e87a10ada0ef439d92e3013203f48b081a10eb20f840ee82e6812b014c53f405581be2bd4029c09b17120014155805501362aac1e980ad018a014c04a8355022239744c38cc103b620d2088cbc31a020d945ce4095876e0f4c2c481a1015a14ac5ef82d51cba261c5d98ed5180e25b441a883709a2046c8b081ad10c645340e480950051014e3af83b7034202b4088859f083e49e45e98c1705aa261c41b81ad0126014a088c0ad184635842958c3a818b03140888be1178635743f1916122ba17cc8a686cd0a222f4a088ce5d1996031c60340c5818a13c45e98c17018e33a2062c52b184632cc0638bb881370154155800501360314088815503ae05842b68589099611b42d58b2f10f6076e70d8e7e83af14ac0b0cb5f04da2ca20aac3b70ada16240aa84c91a2211b443d8b3722c22af42f9914d0a222cba0aacb2b0ac22dca088c111056e05540558b6282ab132c2368b34822305541db8589028e0444265846d083e2cba0aac3b70b1214ac088c6d91651031600282ab00aa026c17181751766132c64d8d27106a45841718bb309960edc2c4817303ae15840a380c5022202ac6544111873232aa062cd971879026e2c480ad013628d451983b3018a15846888a47147602ac51f852b1471026e693883522c245340a683b50b12058404d8e7f1545026e04d85611559026e52b85f3149d015615583d30b120014056829700aa076c08883b703da2d0c48d8b6f169a0d940e189e71e0e20d40aa809b0f6d07b6132835503da316c1db83d30b120d944f38d01029a39fc66041ed86aa0a5c62d83d306ca07b46808cca86ab15b42c480ad180e1f442d584c517f909960568265069f358462d42f5876e0d3a132c3d3180e1a9458241db80aa00140a383610ba6339a088caab00ab0aac00284e702e6076c132856d0222015417a941b251e2dfc3928e71169d0bd627381110ada0bd45bf861310f617cc5c642f58a560bd21a7c9e70a221c4217acb6928f62d1a02ac589015a2cf42648d112a2a21ec43e888522c21e843dc8055229904462b6829707a616240b985e505c605d46938bb31daa20d441b84cb023604448b087a1229a0724af5895d004d09962c480ad04ca28ec51a80c51a2109962c48d27107a217c6888a9283b70a5c155800502e6169417a81d70d5a1e7446f8b7f02e60adc0ebc3b70ada15ec1e9858909ce17941718d271daa20d441b811b022245843d09193229a0724af5802703b6075c13242f5855600145228d27106a45848ae914d0d5a2ab42f986cd0a222a8a155c00501be0aac59180df05ea0d3c560817516110d3e05680df0cce0ecc1248a1b144e287426485470a82150c6bb8a2085eb037c34b8ac10ada0bd42cf927900a6024caf587a1060320dc68342f5935a258c41a86fb15a50aae06f8b2305561a5c157817501be2c22155c0df0d2e0aac157c0df15810aae2b686ad05c62c9422484cb15fd0a7656b852b15b909262b6856b144d04863af8398818b0f4c44287b91be9015602a80ad1266241c8a795eb005a03f409080830fa900160028c7d000a031410385310a4a092414e8c75190a50742b4429d815a2fb4a9087a1042e0d6464242498a62001453a420781be2bd20ecca2315662bcc57789431589031600280df18fa14c45768589116a02b445287a110fa0a742d54087a2c24574201950680af4d7c8fa897e800b05cc02b81a1040e021c1db80050ece03140d9891703b22cb41b8800709d62dac1aa883483b306cc14b81ed169106ce2b6811f06e21caa062c1e716f61e34a0e920f16ea3ba45a44005810e001406281b303b2031c12d83b70d620f4c2c48173188235743f1916122ba088e8a681c904461daa0ecc1d90eb60f4c1b28d01197907666da83d3066a32fa0d9c1d90492)) (q (ReplayFast.packedGroup 6 0x6445b88b89010a037c00280c71a5606445608b8d07c2076c47584c90e5a21b434180c301322cd20edc56d0ad628ea0c8c0c7010a051c1cc8b670a562dfa04cc3e305da46d40b84085800a198400280c701320f9c1bf8791010a1c6c0ea4099815a031c04c8bff000a01440f4837f1fce0d9c61e40998322088c1de856d000a16240d080c702e602b41bf8051013207a46d18fe71fee0d9c295825b18ba0f840ed82650e8e3fcc18e83151f0a06c40c487e31f5e458441391c5048a091a132d2871fd5096e0f484cb1fd50266611856d0b12132c2d58099184d064606380ad00a200140638d2b044602b45328aab06fe06840c88aac8447088c12d800501be02b41bf8e770f22087cabd829c84b7096c06f8b2284b700140638d2b01be02b41bf821f073e2b8424382ed049319345694061890215ec329843700c1079e1f3837f0f221332063c0c703ce2de2111c6610009079e06381e6843f4d44982819a818f001433080c68387183c0cd40c7838600141e1837f27fe2a148c880df0446336c06f800503862a148c883c306fe4ffc11180c711460f8465e821f1799088e2988cb10446228c1f08bbb043e326a111caf9160223ac563421797f212ac5fe88eb1801076e2c4819b033204340a689af0e75070e0e181db12ee001473b95ad153a336c65185890996337c2d58099916602620e1c1db12ee070c0028e77042d064653981e905c206441b382ed20e1085e2988cb5151254843d085ec840f16244d7952083b7037c3e78b1083b337f49fa41c3815a1f0a063cb09164a161c063419194e655cc52a417186fe4ffa098c5851631031e2458b250d462c8c6b78ad281772a8c2928a9c810f2fac60c8c2317fe055c2658634800b021c5ae8087018e001405d815f18fa021c3df40bb82e2001404380df015a064457a8bf7190a31f409892530bc648fc05d4191810e58520b8c005010e031c0b8815f0f8105c60438171085a031c33e8005015a070c0989253247e3fbc0c881e917e9070e0439616832313240fd8bf682e3021c0638c7481cb0ee40f480e4810f070c0c88171010e2d9c2b580ad2486162426285ab110a1ee424e41c3815a021c5a24191810e031c5b8417181be2b04043c171010e0014056819103b20ed42c481db038615ac1da8cf507a61624285817305be07a41b88df710d60c0c4f38e79106a091c2628bbb2836228a0edc14d06e2279a0ecc56b076a076416f886a83b313145ff41c3826213640dd9253032a064c1c980a300fa01ca0c8c005010e037c0c884630e09064606f8087000a05740b183ab28421c120b8c087018e00140af80c70f8e32f20afc1311ac6494c0228856810f00140b88087018e02b40af81910ad6076c0dd81d907220e543c68c190386081a0edc15f032200140438171015a076c2b583b519ea06ec1c8942303db2f7c62d8d651845076e04383eb032215ac1da815f19ea16240028171015a06ec1ca81c318b6032c6114191818e330c0af8005010e05c406380ad03760e44a118c091992357c622415f81be2c6406f8005010e05c42c280c703760e44a1195990322057a0e1c78d05e21cca0b8c171010e0ed405681c30ad633d40ed81ed1832339c3c682079bbe06845ea8d7718a107b62b583b519ea36d467341db815a076c0f685250ad60ed467a8cdb0f1a377c0d08bcd1aee31220f6c5251b6a15ac1da8cf519b5076e2928c108387031c66180c703b905c606380df16122c6406380df0f7a02b4ad185850b5622140b88ae082ab0f3c383408792ee00140dd8391076a031c05681550342021c39181d919d6306462881c3093e20d45ea82f129c507661da81da810f055406f800503760e541c89629018e02b404383b503da51ec0ec941f173d07b661380cb18bd021e1da80ad0b4a1e7433e905b08f6021c0f6856b19e907b662d8d8719e5021e666947b010e310c41a8d2682ab037c056815483b307644c341dd8a4a32f20edccc319ea339a0ecc0871069075eb098b1882bf1a8c2d54155878e23543dc83b5164a2b841ea82df1f65044641a81c281cb0d9c19140c780a6001205dc1e90f1a3fda04dd2c304d203ca029c0bb17321a82002c0e5000a030c02981110136031c0eb85890f1a49c41e681c90fe22d743d08d5d18e9039600280c300a6044404d80c701ba075c0aa8589015a1e4c3f1916103920f34a11815e818f026c0888053000a075c072857b0dca10dc32980c681cb03940088c9281cb030c05691c50fe21e842a28bf68137044402980050186037c07280dd03b216240ed83dd03921fc43d0809b000a037c029811101ca03740ec85890186076c1ee856d0dbe21b20edcba5164e105c5d640e580a6323c0eb80df000a014c08880e50af615b406180dd086e194c0af895718d5075e06f805315e903960568af5018603742c48bf718fa54843f18baf22c203920d6c5890ada21b42d583dd10fa1e8408d415f87c20f745d8411b895654845d3411194fe014e02980050222162406183d30392458441a91fd076e03741b883d322c220d41fc82d90955044615780df00a6044400280dd15a63974584411181be2b0406f8053023617ec08884fb0601046e06e800480a7001434b858901860f4c0e49161106a0374522898714a90046a0e8386800b001402980950021015617f94cb1b2d004600280550236) (q (ReplayFast.packedGroup 6 0xa400381310b12000c0439161081a541a043c0870871021636f8c73098a31a2014c0070262000c2b680850dbe00a40508c93186633ec73f40a1800604c400380850dbe16242b685ab10f64584ad340298b1215b42d5887b22c217cc0149506810b001c0428c8f000e001404cc53b192502160018131000e162404285f318ea021e2b6887b065216aa042c7650b1215b404185ab018a26f4161408387c221ec8b0802d881a071a014c5890ada16ac43d915d28062af42888ba8800f0014003813105ea193c01487ab032100a60ad89cf1991001e01481310006001c1e985b305ba026476a8ca312ee047c0158bfe800f00a40028007033a1a32014c005000e067424581310b12000c0d585a504ca1e7446f8029005a132c3ba8bba805b32c42958ce68053000c0428028800f04c4003802d13ca2ef46644007800a14ec01680a1010600b400180870222001c0b081dd002d0586601853117f1001e001802d0106001c0434111800606cc0038cbc810f12ac0d98bb5098a2efa041c0050a7600b4041808701432a0c66640879cc6001c6048c9b0a56330c2f981111889001e2628003033e05cc4b2800681072eec2628bc4805b000c2c4856d176616ac050802d000616242b685ab10f645848a6814d07a6398c0418e7f0536021a050c0030b1215b42d58bb3000a14ec041802d85b200b2041c5890ada16ac1e983b71cc60a6c2558161184d00b643e87a1229e12ac08f8bcc80530f4c1db85890ada067ca8a85ab10f621f48b087a1229a57ac8a78083005a02843e2851f00510646343800282b71624001856d0b5621ec43e888522c21e843dc914d229e10048fe413183222bd40c8800502b60ba417b82d10006083418a80050006099411286a3026108961778e7f029a2b84569822515d109962cf80b70af62c841328ca70cda10dc0a192790d4e0a1c04483a5243904c63d3856d02625822106c00302b60b4400282f705d20644181856d0c9a0832181c3b70ada3a24592419184fe00120adc15b000a0a9c57a415b800a056c17a8191000a056c9e382a70606161c3b9844a860700140ad864f054e1a8c00180dd278e09342b685a50b5621f444287a10f7257ac049879d164a0f5439688ef0be21a0c39283630592374c1c8828b256a1d520c8c00502b60bd4002815b278e0a9c4aa800502b6193c15380030ada398c35185ab110a1ee41818b2282b700141538af502b6001415381910cbe000c18acb11062a149400b431595a62c8c5888ae107a20b747704191800600140ad80b707520a9c492819d02620642106c20d15a106465698aff1646132c0c8415b800a0a9c0ad8af486270f1476e415b80060014153815b06262b4c3518b2316220f440c882dd0b0a3b5400b811f15c10c4e00282a70a762c944d68ad31612161c57f80030ada131416c960882b7000c00282a702b62b4c58486a3164606444758585164a005c58c8ae11cfe2ba40a6822482b7000c002853b164a2b4c2c38b09076e15b40cf8aff1cc6131457085ab1d1221ec43e888502b61e843dc914f062617c2181cb8315c106461db856d03222c8a175c84b17620f5c61a42c398c214ac638429b876e22143dc876284ff0d4405784928133132c2364003800a026417b800303eb016c8f0419d8ce62c8432f415b87be1d6414d412d87660b649e74003800a026429d800282470bdc0ce88ab04fe034c066867102b6092c02e81f4800702643308a7f0132001417b82a70c9e000c55682c302462a2452a84c505b24042091ca4b13022a0451382d907f214ac2988835151e17cc54640038ce6238c134865f016e4c848e78003026e580a05dc67311c609a405b82ea8133001404c82f30782048c5558099000a0f0417980bb0247016c05981b7025a03c409182ac86030bcc8ce839d0b4d0ab6052863c817729cc002809901760dfc1798301055a0b6c1b38205289e427a180c2ad14a902ee532800501320bcc1bf83c108160e6c76e82ad005602ea156c00501320f040b84099813236ec002409994fe2aac04c83b3055a16241e983012b5a56cc1818a5505ba15841fc8aad106a02ac18a4303800a0264156830105ea56ca180c35307660fa2156c301055a294451742ad800a0b0c51782a718aa0b441564301800a0f24517409995560264180856b09922994181802b062d0c0e2c48d1110f615ac2648005278e0014174915d22c254540618aad1aa637e4341848d0c6d0c065328099060200ac1818005078a167c18e85672b5a56cc4438265026e3b745908709086e16ec27c841124f10c761a983178b1216ac43d8315a2c218da181c005078a16943ce849701750c060028a9305eb02dc17a4099800a026451742ad800a02641d9830f01520f241808aa514de293c3738155055a20d2180c52b14d22a2c52482dd0d510bd617492a285df1eb473140e38266038a0dcc2ef03710b9e1e983f2856f0f4c19a42af87460cb2155c78d0ab90a861de8d7e853b16e42034279827a284a0aac3b302a9057e5cc815e84db000413c4269861a545a132c57b0ca5096e057872e8057142c015424f81ae1a62042c2570109091e187861a817f0c3c05f4017861e005a111c48b134d0296052824e83cf05cc4d341db87ae17a20c8c7890a8d037e2a48912818f0594421409987920062002c0050cc2031c00281e7010a) (ReplayFast.packedGroup 6 0x317c40b807b040a07a40cf80511bce35da03dc81700f6158a07ec787012a005c00e8ca5023619e462f835b034235dc1028da880971e0407580a701fa0bdc2cc8d99104614c42b184d9009623742ee87310e2e19bc49e88e500ba3a3c07d40fd814e025400b835b01fa032e08d85a9019503f604a8017014e046c1ad83b9175e09141758c7501fa205c0cf8d5d192630cc3f1875926c503f605380eb02be158c298882281d702540538c850f0e33aa053c781234250740538095141e088c08840a7814e025400b941d1831029ea0e80a701d6531404a8bd51546192407e81118022330a07ec09501fa14ec5bf40fd85aa09d41b28c5081d7531404a80a700a6507400b8cc30c922c645ea853b18a22dfc12282d507660d946948835106e0aa48c980c303d2099a053c095283a321204ac781014e03f4176938901d60254296879a81fb0444075cde9014f03ac0d28247012a129c04a80a701d61c542b681a50f361dbc07e889711fa1e7a075c1a5048e03ac5f580eb0a16069400c816b048e03f44f0815309560f9c3c094671a9d03ae0d280eb0a5a275a075c1ab01fa0f9c0d280a70f02519c0d689eb14e603ac57441ad8a1605ac10280371f62054c4db41a5835a069407e81b30f024e241798783012a06bc61341b381fa06b40d28783012a23f43b78b25006e317a0d6c78101fa0f9ca06938905e606b4255801915c22fac5a28d970fea4fbc4098d14835b03f43c0938905e60f9c1bf9467281a069405381ab036629545cf8ad3166a33541b381e9035a2f320d9c78107ce0dfc9c482f3281a029c0d981c1169e250c622859f03aa0b040f595170d6907061bf9580836728bc01b8a72835b01447f341a5834a03f404a81ad0f024e241798095184606be47a8525123d06b60d7876f035a1e7a0d7c37f0c2a1dbcac08c5a835723f407e41a581fa1e049c482f306fe025447e83e7281a029c0d581af173a12ac0d28b3306ce014446441af8f020f9ca0680951646308c0d6c03718b506ae5298a6318b600dc51641a595a22e742558cd5179503f604a80a702e206ac03a81911b2e458441a80fd0f120edc0d2403786ce00da0d5c0951a4106966c78bde8323316c3c48c3282e329fc3c48aaa81d715b444b409581d6198420c864f02e2025407586610a5a27ac4db89e106ce363401b89d882e323f4075403787ba00da0adc2d3040a419208dc4ad17ed03ae04a8110819709a40fd40c59b2e055c0d083b302920d9417f81da812b0044065811b0a161e042cf869b109a025406b80d1013e115c8a384b9058e580a053c15b018a029c8c8852d0279029e0ad80c5014e079c3cd40a7818a056c0b080a7048e1e041f382712a5203ac33e81c11726142c1118a17136e272c5fd81e902d627ac0ab8fc682c32c34111813c82b70314053878102b623c43b7919127c20c041bf93890b5a0e6c1e683e50cfa540c168879f01d606840b08783184e317c5c683b903d20bfc122865d03b105860d08cf318b6308c5c487590e52055c1b3824082b7014c542850b0bc2031458680a70236469c289867d00ea0bec02881310f1207b45c4413197ee2d7421681e902ee41dc1698bac8237142c4bb40c5818a046c09891910a5a200a098c1e70866046e33080c5022314ac41140c580220312078c9eb13ae27846b289ca818b0314065c1e708650316053850b0f021a6c938853b0556483c4268391237e491c22b80d70d664aac3229177183a2842053c78123421e0468b850b11e202866ba80dd0d3e587a04cc003013200644f08007034a02b204cca5111fa000c4fc8a190e4227aa043c011000f000c0f388b1141e079c0018a07010e001c00181e70b120de450b408781321e5404340998006029c003800303ce34fa043c00303ce27e400180bf03ce278400385890766000c05380cb03ce27aa015c00313f1001e00181e7136e23f401591a314a2000c0f3867f03ce22c472c814d000d00ae0018434800f27ac50c89f9065e283a001c005000e0bcc1e0837f02e2102c1cd839d000602dc1458291010e54c41878313005625da043c005000e0bcc0018083816e03ea014c57b05e60f041bf840b07360c4c1ce80b705161a54240800b0d9d000e002800705e60f042f5866102e2000c14e808319362eec4758cb08007021c003800505e602941e0837f08160f342f580030ada00a403e807f0036228c47787251ace25da014c0290b12000c2b68007000a0bcc2d5887d0f420f041bf840b079a21b4061819b035e03c2043c0290b12001c00282f307820dfc205839d014a0f341cd85eb0cc205c4001856d062600b40a681c70fe245843d0887b0b56020c10b8713012620341454083898a132c664402d832a066403e809e8053001c00282f3078217ac3308171273e000c2b68248800f001c3e0800500520bd400280290c9e4f1c00381310b12000c2b680850b56324c43d91610be6569a014c029000e1f02014c0050052001c0018131028e0e640ce8265192616242b680830b56031463284cb190500a600381310b12000c2b681ab000a00a4050802d0a16005c649853b010a16ac43e87a1114a14c463e402d8142001c002802d01320212016c003026216240038029010e45842b685ab10fa1e8408d83dd005902860148007000604c405093650b320f842c4856d0b5606b44cb872c8143))))) (q (q (q (ReplayFast.packedGroup 6 0x487a065d35b003209fc52340198032299205fd3b31555029e5518a2f2766299405383d315562ab43c280ad9bea20d48ae80dd280202ae34188c0814f4ecc5328aab155a006652a87850032515a04dc2f700ba03ea04cc003163d02560018cf0810f000c5c2408580062d640f48bf280eb000c2768491197101ae9ce930e80c3323c6358af50476324a02fc003195d015600190db1f4e35c486a40518006551a025cc6b0a4e31f201bc2cf07f100ae0018c1e802f000c00b401991aa1ee4096401783d22d2a008c0031915001e0018804800b0d9c7854003802e001c001852d0a6614dc651800d1951000e0018005002e0042001c01700061762002c017000602644db80170006001469f4011800e000c507800d924a069c1d68437083d001600b8087000a005c01b4005801a005c00c8003048e2b8400b8003048e00346118017002200342558003048e00ac4a48589000e0f4400282dd009649141fc883522c207240618a650afe02d46fd957d00d5012e00b8949001a299400b80070ebe167c433402b802e000c4f04011801a001400b8003048e2fda006c01103ce1ab40068011002e15b40158e8314a20142015c011002e14b40f380050096004400286ec801b294400680110056015400b81e70baa02ac5514055802e390c517402b801a001453f401194a2005c043800d002e000c00386e30d5a00441d989a913ae014450b82dd07f23b5441b811f0f42282c389809300c1004600280170055003600b80070022005c00380b500c2294402f8075002e001c2bf80b5000600340d1830f0d5a167c02a80511cd2373c04a88350e6a188203ac00d00be005c2858e4303ad017e00b8007016a018403a8017000e000c187805f141e166c39a809480eb005c0038003001a0c3c04c805f0d5a03c44db405f802e001c2bf80b50006068c1878055037d003600b800700ea021439a859b03461d7c26c8f410a32120c24288e5001a017c31895ab1171021600b8007002201d439a859b002e001c001830f010a02562bf80b5034601ac02a91b7117248bcad5408580ea005c003857f0ebe14f203ac017000e02d403a80618b3e0994008806080eb0014b0b4055a36e1abc260405187a61e9a025c0ab190900de3568006800b4f8c0028173048e00dc73b852d183100de01b800503ce46440258e771545012e40a87e322c239dc47e80a6806f14b4002c8fd000a091c4eb89b713c239dc507803713d500169cd88fd0f2239dc0288017000a02b402589e080a3005c00289d68097005c00289b7002e00140b583dd1396283c4f582450772055c6cf81a100a9011e2e881f8802f012c3c080850826012c023807500a2025400b40858096011c03a805106f6129a00bc2ed002e129a03dc07f01da026a023c30f00ea0144025807b23221c54042879b102a1f8c8b0881d04c201d4023805100963a9c3cf8dc707ca16743b794531a2502160258051008e01d4187878127120dfc17982ed043e1dbca20958118b624ec265894e80f701d4028804700961e0445885ad27120dfc17982ed043e19f4a2087af0d6a03bc37040758096198405f8047116209a417c80750b5240443bb82290426190c767945f1ffd01d62d48fea808f014404a8619012a01440258661141e079c8c88aa3017e306440a87e322c201d404a804b0cc2283c0f39191154602fc60c8047061a189c0dc807b18a101d6b14899f1631011e04a804b0cc2283c0f380bf061a0be413480470a6e2d8a028c075009639dc04a80bf183201440428b7e80a302540258e7700a246445518075141e02fc60c88150fc645843c0888d014f342c58c4085812a012c73b805123222a8c03a8a0f0c4e224c628407b91262cba03ac04b07ce39dc04a878127120dfca0682ed17aa519c6289581183101460258e77012a0fb402583e71cee02543c08661150a4e24a0682d105e60bb45518bd519862dfc122845908f609140f482a08097012c04a87810b4a2a9c028942500ea005c611878917ed01d602585a5012a014423380750b122a9c3c082cd0722064439a859b00f61e2404280cb027a479c29987f1014e336a065c0850f0216940258aa7012a0144a12807b0f122f7c1d982cd0722064409087cd19b605c4a9087a1106e363a042c7810b4a012c553809500a2509403d878917be119c0c8836500ea0ecc17f81a1161a32c4262853119b639fc0a6914d1b8a076c501407b8096169404a805108ce01d42c48aa70f020b341c881910e6a166c03d8085027a479c29987f118fa029e3d08e7f11ca20548d588b902e1021603d804b0f021694553809500a20b341e6839108ce01d43fe87350b36048463e87cd02e2081c0a6885d0a3a137c2708287049e0e5c653407b80961e042d28aa7012a0144a128baf08ce064417f830f00ea16240d082cd079a1ff439a859b00f623fc0428c6b0a6231f426c8e7f255e24140a684b7038e37147ff8f630fee0a8c1c7407b8096025402881610b4a2a9c3c082cd0722509403d82cd073a1cd469c80b30dd2077c42e407b961a19f417d8c1d0261014669b8c848097193c02580a701d622c404a8017061a032c1ad404b814e012c3c38be301d6014417b804b014e51043c38c5f05b208142d490a480a3029c04a80170236029c025878717c6029c1ad80a7009603ac04a8017288203f433482d50f0e) (ReplayFast.packedGroup 6 0x3f4461425f9272359a07ec0e9014a1a4c270807f017201f4210805b00520004697953126220a1412f9411024e160428d8565096204c4adc80f181e202b436886c508d644ca078c0f105b603f2098cb8f0d7e04c212fc39b08160924134900c8107029434984e100fe02e403e842100b600a407b808304be0004a98808928222544aa8408989c2022212fc0a50d26138403f80b900fa108402d8029051e0a9c30394111cbe0226093802f0b02145428d408383fe3702014c0a5016e020c03e807f0d2600a42e785dd0616022412f80b9282217dc017425f8902029404186930052138c3b080b704be0ea40ce82950112159403e830b00e617742eb805308ae48a405583c11e42102a044c69309c6173c03f8549236e471c09387170a0500a612f80b70052215496f80888053020c03f829504be02dc02985cb051646dc73091c7073200a405542a7872650b2039c18d00e50a2e0528481010601fc2a582a7016e097c14a85cb03fe014c05583c105160dfc33142a7889e148c317947e8107097c0414089816e0ea40448855016e0a9c254429584be02dc07d80a50d264c7c14a80a5016e097c07b80d700fe37ac189429583920a540ed42a98c7e017a14ac52700bd097e05b80a5002a097c09981250d2636da12fc01506fa005414a810f078a0bcc17480b7014a2e8415480f325ee48f403e807f0aae167c12f42a981da066a151c011289e077c114836b1b610a5614a827d05450a561548015078a029415b807d00fe03b434983491bd64becace829506750ade05b8015014a03cc06b8dab2b890aa600a80b7014a12dc079807d0d264c7c95c42a3854602dc0528b2109524b7c91e80f301ee1a4c290931f00290a8e15180b708450a9e27e86ea8547035c05280151b562c8405b8f3506fa3642150c30906fa226a14ec42710e6017c21481da853701f48d7427f9b5a081a138c73503be365c0e4422583060892001c003233509ae0018c6684d3000c3e54267800620a200ac00300290986001841c849f000c4d942498006544a123c0032abd0906001953a8477000c4fa423180063912114c00326d908960018d708447000c626421f8006263a10bc0031661083600189d4840f000c66341fb80062aa20f6c0030f1507ae0018be683cf000c61741df8006315a0eec00318b1076e0018cd683b3000c5be41d780062c520eac00319c107260018ce28383000c67241b980062bc20d9c00313bd06be0018c0c835b000c60a41ab80062fca0d2c0031841068e00189e88323000c50a41718006284a0b0c003169504f60018b588273000c5e8413180062f62096c0031755048e0018cee8243000c5ee411180062e1a07ec003195903c60018bb680c3163c1e9836d029e0c648f3838529dd012e0018c8b0b2616bc0018061190a322c2ba804a80c3000c64585b50006322c9d98003191616442d7878118d64f2463a80f118fa323c263853513f21e3c62a8c9315ea163c0308baf0d0a35ac46887b5074101860018af5192631d46358c8f098e10a464580dd11824a8434184450c7e500403088cf05a2216c11880f881e3000c9748c8a81970edc94a94ac818b0e4498640bf80062f6a056c00319d902ae00880198006006402b80ab183e338c58f8c5705ca0522055ca510006015c3588019002a2a9c60f8ce3155233c4055800319c633c42c583b30d62043c15391a3198e557c5c28da517b5015e001801900ae338c67680ad163e000c1e9878d183e014462b958b05fe055c6cb87250fe61ecc410936d06ad02b63c68123027102ae04e8b1e814f0b7c182409d8006307c0288d8d18ad015e0018057033e006400a809d183e338c678805118ae1d643948e59054e468c0a68b8504822f6a04ec003183e338c58f8cf119da1d640508bdb018a315a02bc003155200669de80370032029c05580ad184e2c949ad80eb18be2f8c666836500ae027432e8cdf0dfe1e044d140ad806e00640538c270d820adc66640aba76633ca053c0370032029c055878505c60f54582871881571e141da93b30b1602ac2c986c1040202b405f935b16122c4404e865d26be0dc413540bf85c61e143548c451892015c5cf40ad84ae2b84056847b26b602744038b9081571e14693883522c245748e29401018602aa056c6c11811029e9d98ce7076a4ecc05385b50f022c8c611935b18b61bcc5ef40a7a766308c9e280f080332ab455180a7017e006451740a78b6a1e041ea93b314ca2aac05686c114aa0c445494019a6b6006201bc0a7006e33ac06580fd16fe09fc58c40fd8f0a0edc2c7856117aa037407e88c105d21a0c5a0837129e5032e9d98ce6806f00dc5c680a7019600dc13f8111184e0edc4d685930b6a08043c08be319be0b74aa240378196029c01b811b9b4e47b201bc6c102362b043c2858b07aa0edc09080dd01fa230416882bd056a0aec01b4121876e158459a411b8222046c57092e923da159c58487850b161d640cf8ad31622515c26b88cd11a620b43d083ff26b9046e2c5811b02220edc2b08bc5076e15841b8812a8237162c1db85611722044617480fda3da037495088c101f201f495c40cb814e4ecc06580fd04fe2e2a07ed3c5076e09fc9ad93b3166612bc5a640cb814e4f1406593b3164603c69d9834e81974ecc61140a7814e032c13f8a3e8197032c05f40eb8aee)) (q (ReplayFast.packedGroup 6 0x1e3c54a405ba74204dc51782d105e604dc08386c10b6a1e0402582e9076e2c2456984c70c7e1e3c5928ae90d0a0dac02d86da820f4e8401082f305a204dc2da91ed0f02159c57f804b07a645ec1fc8835106e45843d08a89020b0f4caf581b1012604340e280f2820708c409683dd0371027e0e481df06d6026a02dce8b23fd00de01b8575004900de8f68024804308e401280ed01de01fc03e85b504aa25343498021013e15d426e85030a021d2438d8195087e041c6a5402181de03b4012823900fe0bdc174814700fe03bc0128d4b087a03b412a894d0d26093408092c70206041409281a70b6a08e411b805b05ee0ba417982d104ae0fbc1368253006e26b42c8851d0e4a24e439e87310e6e184401088c125ba1a0c1d8827322ae1da2139c2b31999094e179804a849b03b4012807d01de094c0ca807f04aa253405c824c84ab153496542538b6a01f43a1818d0496093645092b91181092e42e91ec828f4edc8dc80591181041e1408273046e051c07680ef00fe0ba4179824d0a9a15444a686930496041a126c28104e608dc0a3802501da03bc17482f3243e16bc2aa8559129a1a4c083c1072c4508e69de8024846f4f1401242258f1e16549ac4211a46a4adc96985ff09320caa0fac3d51ad1079617282e10279017602e89528327064c09e82dd042d075600882dd017d070e1df840483270b5c171812c826f03ac358813b11fa246452880251cb2043c0fb8c5507360e44553879d048e19f4055813706fa058a09bc1330abe04dc21e8f3108e644d20b1d501033505763a395fe81d7294402f816302ba03ac130415d8386064c65a878500be05741e882dd22fa07541fa8835187a1fac5b341d583aa064a0e1c193038607561b68c3c8387017c9d08a89032632d43c2805f02ba0f44723805f0b2e0804651419391fa31aa0b1cc550236017a0aec8fd02764d6c0ae816314a2070c5e789d1174e2f245cb878507aa0db467c88d50f72243422681931499070e2cb820083274e84596416382ba4d6c9268bcc82bb04ec0b1819302ba3a4c130415d80964d6c0e185b514aa52b43d0883702ba1e0448641c382c6064c2bc924a83274d6c5ea416382764d6c29489d682bb4d6c5cf413b98aa046a09cd45f03a2083a098c2ed017d049e1bd80068247172ca354121824206140c18eb682433b040c08f8281fb2e34679865d199903c65eb8b0881af290c26a8a90815f091ca68409b83f60edc1e79285013101ae00c8380805309a48724025804a00a401780f900ab070c07d402585d2005401282a2805b415481682391db100a60128029002a0ba4151402980aa01fc02d807d005a00940178029014a01aca22809b015609a41a48deb078a4b4c19f86470e8e2134553901c81374c7412680dd23860b241c886ab23a60a32035c05500b60294349807d005a0094017806b278e03743ce809b015e1d5c3aa925704224f5c16440afab3a02aa04dc0dd0aa6156c271809b0b96115c90c409b81ba03240f284c281130d340ef406b80b6009401682a3015501560528693034e01fc1a8805b00fa00b4012802f05ee028405583c5069237ac19d94d3067e14ec15086410712190c37a83ef04ed00b601780a50b32015403f8693263e138400a802d089e1cdc2914055805e066401780a5017201fc02a80150266066a02ac0a5017201fc05780fa804b00942cc82f3078200bc205839d014a01540ca8199106201f41a4802c80ab02e403f80af2ae2066a012c8fd0132077c1e082f3005e102c1f3839b08264ffc0528089001e00940908729027100960528029005e0bcc1e093ff0826102c1cd83e70cc20e743488089001e1e0402a91bf1bde082c316805f040a009423a82db068e026a02ac02907820bcc017840b0cc20f9c20993ff00aa3bb436594450336066498780411b2901561798661078200bc205839d0736104c01480a50d2601543a3944529ca251202ac0a50d2601fc03e8029005e0bcc1e093ff0826102c1cd83e70cc20e743488089001e230c02a806b03fe03a42e592351e210156102878102e6049406b8055216642c47ce82db099d035e102834701360b6c7cd90a7044a428204dc1d504aa048a044d2970df21d0477688c300fa01fc0ff8dab109d020e1be80aa805f006c017837d06fe07d405540758d721afc36286d52285006e00d8163031a057402e802f01f5006e00d802f86fa005200dc02f01f2035c00d809b09c2108407d80b30052064c28d8083089e109200dc02f0052029407d80f9015e02cc06b801b084201d46918193010713840938581096501d601780f901ba03ec14480af014a035c00d944104be2842017c599014a01f4349927f263e1384a08851b0a3a00541858253089e00bc12f80752a6214741bf873512d62a9c3ff4075814a1a4c98f807d24fe01fc27089510b32147400a941107260c2c28d844f005e097c014869104a60e6c02d82af052214140748581058a2bac258813101e20dfc39a896b154e43bc7d48075221500be09d87f8805b029403f80b9032a0294349807f017200a402d802d0b02020c270807d084200bc28d82371a46159425886f70e821bd2041c0a500fe02e434984e10a3621bc01480a500fe02e4016869309c2146c0ca805b0b02097c03e8421118600040ff85650112173425882c905360294349825f0106) (q (ReplayFast.packedGroup 6 0x1f4039412b8d863f82094c087015a19f41238176824b440c35b9104823f047c0929077046a4252092c22f044e440a08fd0dd224608ac842410991d21ecc0e4872505060e149d781de815f004405781c9015a0b941bb811f01320a0c1da808707a604244c59161106a1fb49e38aa6823f022c0564109815a02fc084811b81160262084c01107a202bc0e480ad05ca0ddc141898b02a20e143f988210f62077a057c0af002202b4084800105ca03fe1148dca815f042400880ad05ca03fc17d80ae821300440528099015a0b94a0d8095154e163c0bd81de81ff004404383b5015a0b941bb808b01320b9c41d8801106a457414181c90b32120402f80790c7e08fc11480dd283612fc04a8aa729cd036e1b6837303d5029604f8c55011623f400a804b01fe02b40ef81710056014445782ff0766031c06d81fb033e0454084820704fe15cc12c8dbf0fc61f9c8d184f3010e1e0440e8827103602fc052829911f6137c39883570e1a1c2c0a6839b260104262e1819d017e35dc04340ff91fa012c0458991115e090206dc0db1cb223cc07b409f94a2027c04580ad01fe041632780be81ff04a447e804b0482315404580ad03f6077c0b8808706da0b5413a80cb040e03fc0ed40c78eb20252052cd9911cd027e05280db0002246472c839d02ca059c09a9185047902361b881b28117468c02d88fd00221ac404581d50f0a1d94728408b80021ac413140778002460a02dca51012901660a89332806f2b9409540339fba05f478740219f7e05fc814400f8a964c5a001c0ed254216dc955400185e6012c00080ed0006230434185b50f02164c10086c12742008417b82e905a2003c0198981199202341fc8835106e45743d08037144e049452540379a7a0982019c5b50f021b041308593040200cc1bb83fb106e1e84a56878107f620dc3d08dad039a336c5888ae50f1e337a019c3770f020fec41d87b514aa2aac08d8a88801f000407680031182228431885b50f0247b42a8854f00421b041308593040209549d080ef00ee0bdc17482d10442396448c81d300b248d4334814d07360e7414985c1007a07fc06391eb109e0acc007898107f220e43f0803306ee061c08b8529151d00ce65b8c410e5232fa001c00105ee0ba41798003044237bc0824003800200dc01082e905e637bc001812d0372079c0a782051f62018c928808080070bcc17482f70006040c0008021047603b40778015021200dc1e282d1006607ec1db83f3106a20dc8b087a1295a09fc0868aa70b3e02640ed8271013e1c7c472925b26ae016a019c2f305ee2a9c13281db0a6a017a001c2e9017e0bcc0088021000203bc0768015021200dc4c4883522ba022c001803300ce07249818081007e12a433a853e806748f425e859f0b321a0c0eb94010381000e4c4883b0f6a20dc3d0883522ba0ba4001837701da0bdc0fd80991c8e09fc086811f097a4bdc95092190d0650040ed81c9012a140c28085990ee2146439c89590065047e010811f00ce076c0e484d91296020208fc2f701da4aac34180ad040e017c08dc4c7074104261e280a51a7206dc19e80672541022e1bb81fb076e326404c4037804205c2000c021000200b613086c102e1000601685b50f1e00b48f685b50d82046c17b82e900021d34365944524520844998400185d200b48f68001021200842c982011a0a00dc08d94770666284201bd1bf117648a2016c1090002046c01082f705d20bcc0168333066e022c3ce8aa7006e105494b874e806f2a9c3ce932d006d022e08d800105e60ba417b8021021200b4199859f01161d3442680310c8e180402f891d00f24602045c11b00020bcc17482f7004204240168333011646fc508408b8572017a016c02d14a2167c11d8ecb02fa3ed4305816b23562394228805f0c521f92016c79d154e047c38f83391a0a00b48e8808a823f1d4431487568213000408d80a5016627fc19e408b8f3a2a9c3fd405b868646b40b58e6b22c90006045816f02360f1401082e905e6016c000827b04fa09bc0f981f1064e03cc06d82ad034e04241d783ef02d6167c12881432926355c28c405b878a008417b82e905e6047c2da944f00b62a9c528859f14220d143a595c30ef5047e1e2802105ee0ba43a4834307360c1c48c94c30cf605a422887708237008417980152742164c1008145070205ba083c4e50f5d04163ce8aa70452402a045c657030205e475f405b9f2a3b648058181041a08140d1403786661c0a010c05b05ee0ba40108037004a1b0466482f3011631ec6348429274229f45d68105288230c41028107184610ec77884792179041e08f81071f3e3af48ea847d1f41041e3d28ffc820b016c17b803705e6022c63d8c690a4e320a045c05b006e0bdc66d80250116046c08382e90042016c01286c1046e0bdc66482d10209041e045805b05ee00949d08aa10a4e2a1a045c08b046e016c01293a1006e008417b82e905a216449e48cc90876336c0838a8714a610a41be94410f46316a083c1cf0b224f246648cdb020b265459183b70ade0412045c2d105e60bdc01b805b004a4e8400c8c5518462aac591808b19b5016e01282f30096016c8f685670b6a1e0408393a100420ba416883d3026e0edc082c3f9106a20dc8b087a1020904de3c086c115262954263863f0f1e1bf45564125a806) (ReplayFast.packedGroup 6 0x22c0b9816b049e00bc023c0470da604aa023cfd50d763f42017c6b10f0201ec553801b01661d146f9401b81661ac403d802f008e006c05440478f021ac403d8aa7005e077ca12826912d21a0c059808b05f6012c04c80af045202fc04381a104f2383c12283b506fa177c015402f818e0134023807b0d6202cc04581df0702032403581c905ca02640ab802f01ab00ac9a78087025207a43f7818b1f89031e03d86b1018e02ca023c0b3008e1ac403d80c786fa02a2026c07b0d621e0455380010099011e023807b0d621e0400a80c7154e0724a1294410452034e85380cd8c7e00da023c0b300f60e04358801503be031c045850b019201ac04c8157008e1b1c7e8802503161fbc123404783be1ac404580c7019202640ab802b016601ec1c0850b00d60054012808703d2011c3f7818b26a23f12023c02b0cfa04a40238fd2819301ec02540c78d621e0403d8aa7234201ec0ea40b381660094358878100f62a9c025808705c6031c2cf81df017e012c17d87e8818f1ac43c0807b23422a9a059c6b100f602a605782788127187c00a407b8d621e04093878108261e0400a837b077e04c420787810d62001c1f3837b073a0e6c16d83bf052e022c0ef8229012a0264342838d039251040548001010e1f4c40887a1232602cc0b888f5263e540c0b181db03f60434099857112fe0ef40da8207012601ec0a540b383be02540458441013102a63c09389213e0dbc0b840a78df249aa050c429006d0276358801c80bf07a40154037806e48cc02f403798d600dc9de805e806f00dc65a409784ea0e2c22c403781422d9c05980a90b1e029c04e83b7012e1e140008c3d28f60b941b5901d1a6200dc4f3900d10de325c0a6896e8167025c04e83b70152163c2b08bba8153025c0758afe814f025c0758aff00be02741db80970f0a0f546aa85388143028404b8785013a05d464d40a1812e03ac1ea878512c620d402f8d5515fd027602f93f71511025e65893b300bd01e675890ae80b70dd40d540358b22003c01a4057887e2d8421e402380de4b3c959845f27d9005e00b81ea803b02b403c878d018e02543c081df00b600441e7802302e20dac050802b002a0ecc17f801d00ae07ec0cf8c550132163c8fe94f3106a458404b8827238a0a9405f401d80560ecc0ef836b013a0264054801d010e029c0e4409d83be00ac17f83b3002a0dac78581c902be076c04e848f010e0b7c0f48155106e206407284ef064102760ef836b1e1602740e440a18022077c1b5809506fa193c05f82d90142042c0598098814302fc04a81df00220f3c0fd83b701420fd404c88350b1e35e4a7940b398a606a4a8181c905fa561203cc05b004605c405680790c9e004405992ff040e077c114836b25fe04bc1be829d2b123cac85840b3817e00440ef80b306fa08a41b582d901360724a208ffa8167028445580cd01c616f2050c0a1004a23d2050c09503be004448c8c55021e39641cd83910392081c24993ed0e5208a41b5837d053a42c485c94c901a901e602d8023015a01e40b881c90c9e004400a809d817e009404382d501fd01e60ef802b05fe016c0088051002a0f3c0118171015a142c00c81f70132055c03c809d0166142c0e580c30556483c92380f8813b142c050407982ae068417f83b3079e02540638d2d2a7a1a0c40f88250f521fdc02f82430396149c06182a503b602fc0dd83910595016e01181710cc202b2011c09d002201e404c80ad00b603240e4802310f202540fd81df0e520edc0a983cf0c9e0d7405f40238392008c06980148047072401180d39a6614a40ed40238392077c008836d02e600ac1c082ff01b2034c45580950a52552c0ed86831a1a008c0ac808681b3077c08280bf0c2e039c06c87db0a9226fc0b64105852e0b641048a0c819301e405dc0a50131016e04e80790132016c3c081df00220db405281c90b161ca4a9f838503e9027603c88fd013101e60568105013a01e2059c7f3104208a41ab409d83be126c015836905fe053c1ec8795012a51343f9882106ae08a4746842b03f501e608280ad0096077c04e8079079e50740e4898b0fe64584410883501660b6416f80bf193e021a059c14f06da0f3c08483f3017e0e143d8407983be053c025836d079e0254a2687f322c2208441a807907e60e141db83b51d220d5c0fd80870392080c0598001292630e4064822880f3012c03c82df010d01e602581df012a053c1b683cf05b202fc6be825b0176163c02f843f00f220cc08685352626076a04ec04b00560ecc0ef82ff029e0db41e78105015a02743b28115025a07b46e789e7026a20d42a08b9b017d04561b6810d022a04640fd81db0afa50740df81c9010e0524ac582d50e4a1ecc05f412d91ae22b401583b305fe053c1b683cf025a1f7c40f8837030e0d5c10e82e6825b00ac1d982ff06da206419283210bf204b4a0e81c8825b0db4294958b0e4e1c3a04ec04b00560ecc0ef82ff029e0db41e781a1012a031c2c7944d013a1fc43f99161039220643d48821106a0d5c173812d043a20ca096c10d022a04640fd81db0afa45940df870d1ae6021a082c12d0f0202b402581df029e1e3404a858f00c24ccc0bd829f020904d609a83b3076a00ac5a88086826b053c1b683cf12e60fdc2c188351cda20743928e3d1ae904b63cc80ac80e7)))) (q (q (ReplayFast.packedGroup 6 0x30604d87a500c9000e130811d0002000c0778199018203869fb800c8007000c07040f386920f2c3eb4003801a000c8f640a7a60a4d2c053934881c30984051800d2766036408e81990136174408080e101e5047600693b30146468c06c40d781ae291432e8a928237028c02541158caa0e9c07d404181d20102062c1150189046605f8171159e072208bc67d048e442a089c29702620e0a045c08b021f02640a781de817705c4054c02b03b6077c0fd83bb0a5252ac0e487e30052458404a944d017501a6054817080b701a402d4109882605748ad40c5821e40ca051d233001902866758c850f0a339a04bcdef03a20822049c65d012d01ce5918aab07a62c12013d13701be44ba00ac11b0039003604e8073009601cc013820703be02f41b58027000219f4123800d09ce00541be95d50142445a039c073000204c417c80ad01160264049808700b3077c5388094804f01cc00a8001010e029404c802702620be405681df14e2187c04a4027802a01640528099001a4bfc0fd85710002021c1de807305a2012cada80a3106e02fc3d082f1036257ac089811d03be02b4ada883522c2087c1b58d97039200a404a80272a0d0296045801c81470a5c04e80d880b300540b880a3037a012c0b8800d00e60b440fd837700b1028e0008087001a01cc09882f9232202b40fd808b0ae2045c04c96010fc645848ae8acf28060724014809480b338d4a56400d802a000402c8029001a0dec0ed88f502620be4056808b05da5104084819103ba099ca36400d80b2005400080a303b602940148095013201cc16885f3106a00341308d930021016600a8001013a031400a861f0262005404e80ad011601cc00081db11ea0162084c1df013211040b840598392025404c81710d0a0162062c1db11ea02f2051c8f503b501ce00d801c80bf0dfc00c4057873a54cc06240198032017c36092e9074d0066051805700e606340c792c50e9614141be87450662006415f8c788147015c02f818d01d6019c45384570b9601fc8f680a3000607fc08440eb81d640fc06f9032822b00dc06d9030821f0224821405780be06340c786c100ae4f1408787430495043e444810f0e8a2172087d03b006e415202bc03f00ad03ae0758037205d04363608cc8814701f48f6800f2b3a1a4c06889f680e7017c0c7857907fa0e4c46280a3001e01ca02fc37f00bd042e28284d925124b62084c21901b6022485f90eb04264232042d0a301be428202fc02500be0df49828015021204f40428fe505c2193c056410986fa00ac1be8015260a021c0f482df1fc9017e1be8def260a00540ef808700be056c05f403788e200da082c479006d040e297803681ff11a401b40eb88ca00da073c461006d039622e803681bf116c01b40db88ee00da02ec00100b900661f88018813f1b7497a408d8c02480a013cae5004e259a009c0130281002e005951c80632c5c0148aa1189e00c4641408988d600da014d3bd005101a606d808c8053506c73b80290067027401280bc805302fc014941d01a900a60148033248601a4043802b048a39dc0448103005209241fa88352882005404c822903be068470795528113022c45780ac80535074014406985be0b6410b402980520df49de8e77017900ce73b801080534ef404f8e77283609a439a8029118e166c3bf839100d20e6c19f87470e3e0ceca0d809f1cee00dc27e80d9122900a6a0d93bd013e022473b8029277a027c056941b011201a4a498e7701b20a1ca7c8033006d02f60578170813f01a43c687fd059a039495f40899cee4ef400893bd081202b473b806903c600940c9944101b202fc50681de80d3506c0344033804608ec31f90da805f00bc019406981ce1e3473b80d900d2027ca49828701ce02249de878d1cee02f49d588c2817b02b430482690476436486e86c921b5027e0348089277a039c3c680ad1cee0364134823b21bd01a69de809f0112039c3c694930b361cd405e877f07360e44ae881e100d213fa05ec747277a027c3c694931cee1cd474d82870c0217f430180d904d2216406f823b094a091c86e4089a77a039c3c680ad006e524c73b8735004a064c05e890101fe0a1c30080d901d6142404440ff8b361dfca14839b072236acae880d103c102f698f94930e6a1d4c38e84b5050e078405e806481d7179c23595d281cf524c0cb402981aa08ec06c802881cb11fc2fa40d980020bea018c0ad0f1e468401880ad0b2a1e3c9ac80e3179500c6056878f0b2a00c41db836d029e0f6406c82d906ba363c10280010e4a20d47078dc3101e2e6c3418de481b3036416a8b8881c714d401b40d9815a1e3c1b683d9019603645bb82751aa2332206cc2250159035600d80ac8193180c74c40c78a1e14347eb40b39f9e144487a40a98b46098203ac0750d7e049435f86bd0d924422020c04102dd026e0cd816f04c101ee70e817f0241002e0058013010100be0c2802e80cb019401b404d898e00da023c4dd09424862017c17f1d85008e358879d04d24f1c0f2401b80f6012c08d86b10f0201ec553801b03be1ff40e48157005e02cc1b1808b010e0b8c1da809b050609e41be801501aa011c0c680230ba207e483a402f8d621e04000807b154e006c3fe80b3005e09e41be80ab1a72169c2a4839d0ef900be3588781000201ec553801b0ffa) (ReplayFast.packedGroup 6 0x4854008400b813a003409180010012037400582c9265e12f2005c013013a02d400d80b1001a48c42518009012203740028173230e005c30280470016141a00dc0a90009005e06e8044801b000c04e800c802b026499980948027027433e8003001b02b4154904e800f0024003800527c600a41354009800e012c05f809d015a021c16b800502e60354000901d0f22010a003c009000e00a4043800502e6027406a80ad014a02640678118801300140b9809d01aa02b405280870012093c00a80930b1a0722004d41b000f0fc4008400582e200140298025000e000c04e80ad0002091c33e8031019a440a003c005232209841bf83c327fe02748c88025048e0032002c00702e2027406a80a50002002400980170bd600949ee801b003e026404a80050055007e001809d015a00040b081eb08a6007c243401b8006000400d801f08a5005e02880098012004e1bf808280130094001809d0002004c13480ab11ea08a4011886f041637bc10485cb001207f48e38067002e017a011c003013a02b400080d28027000c00085eb012e230c0538eec801b000c04e8001001a082c10485cb024600240fe811e801b000c04e80ad00020032003c00702e100364618eed2b6e033486591030436448a003c02900220dfc04e8011004a021c0ef80a50132000c06a80ad0002016417080cd017e436c9ee83670055000e003800300024cb41f18d1f0386000c316820f00de4c74006809d01aa02b400981710046022c7e140238e9a01ea010d3c70021005e1168fe4801b000c316800706fe04e2003c01100064cb401480508007008c00382b10066187c0198023000e0ac4000809d03860f8c0018025007a02941bd8413001a02048e992550d961154034824f013a02b401086c51f71003601980010046001c158837b08261d0404e8003004a013c01e808123a6495422a8016800f02740198039001a1d34003400d8072000c01983c100460274000807700ae003405b9444807300cc00081c306f6057420940338066000a00ec09d0179006e04e80ad0002076424381ac802f00041a680730445000e011934b013a03540008003003a01840f7806b1fca006c3a687470f22438c8708063021200e400b8729069a06247d3831f09de06b408581ae80c7008c9a58023013a02b400080631f9a0d3404581a280c70294031816b23560d0408580ba8037008c9a5800100d63f9404e80d500c207bc00e800321ca4e243a5837b003602ec00b810b0d0201e2035c09d015a0b84043406180c2089c011934b04363f8a030c023269600047f283630006027406a8215215e1d1c855831b00560efcaff840a803b000c011934b013a00048c882470cfa00741b184131a361d1c3a095ff20b201ac7f290a90696005a00ec09d0006464433e824700464d2c06a801d00c21d3486882132135018684282132169007604e80d50002442c3a690dc8007008c0088029258a4d2c000809d00623f9400e83630476092447a808d0005007604e8031000200743a6900c803b027406a801c80a3004404e80d5015a029404c804b03be07242c68157278e024c0434043813a035405680a5013205c4087809513fa02fa011c09d01aa041c00080430466577c05682db0002008c0289215017d01469a791d9017d008e04e80230159011600080f8803b000480e401b814a00041278da080230294000804b0132025412081a10b1e01140158011003a077c02886b100360bfc7858319039205c40128087089a04fc41a80bf22ba037404d94d5280101160258241012a029404c8001003a077c358801b0f3a01140b8837d004a021c17189630bb64392022c01d0036077c05280990b1e012c000810f02f6018499981d504062902001c003042a021201fc001007e0112050c60712c1026e06a879d0062045a049c3d3019e071a022c04501f501ce06380b280230ecc00840679dfe3c040728f0480bf435c77e80ff21b500e608881e90349009e0138067096e01cc01c809300be0202049c027009e026c050931d0125028688e8089222d026e84780891fd5024e10a90c501124302039c00101ed009e013808901ce44aa035c21b044e41aa026c00101f500c60f280ac80333ddc10a8f72801b0e449b74003a1aa037c86b4001801a164c100811b001a4ecc08e800300d6006405180e100020034168804d0b2a1e3c973803100e62a8c00c811d00d603d400182d1159a032a039cb75152e311c65b836d01250136035801919a2006408e806b0c460004070800301460b448cf80a107f220dc3d094ab1545006600693b3001a47b4000809b0cfa003400c80030aea01cc822804d01c632f2039c0290a96026c00693f700e600642c8811d0146000416880f101ae046c07e83d3117a38ec1fc409b9d260032039d3c500190066051804b001a4fdc555811d00322c8c3c0809b00060f4c168807319b50066000811d001a0b4400c810c81374f94006407386ee032a035c10300070034360800d27ee000a00cc0731711000e0358003001a098400c874d0b69006600680a32766036400c924d00ca1954711406b80060984051837d00d6012a01ac74d00c9000e130800301c2000400693b301460364926924b0a9e02e40cc809b018200d406487ae8173003412a80a3000203b4077807f00fa10bc460869301720af415a80f30329)) (q (ReplayFast.packedGroup 4 0x7c00694448057007c0068011002a5114010801f001a00ac05080c48057007c00680212b3e00aa018c74d002100ae0cd8035002100a602491c0804f006c0044003a456000a012d1b90005003e007800280474f240014021a49a000a00fd1ed000500762c880028037164c00140178aea000a00ac7970005004e3c78002802316d4001400d8aee000a004c00300124f24001800104020454005c00b207a037c818400b81ce0224817400980064ecc00180090b6a1e040078255258a493409d862b279201fc96b807d04be24e44e187470c8e1e3c349851d00ba03440a68189011e0afc341802716224ccc07e400980064f240008201022a0312003d3b3000500161008003814a0264004800d07c6002c0038003000a027406a8001005602540ef915f05fe0da410191c8801b02fc0058007000a027406a80ad014a026401580952806233c41081df021e344a005c00300022c6c00193c7005200140b9800700b602940b5824f013a000413483811f99002600281730039001e04e8007015e0012003c61f000e00140b98042800f044c0108003800602740568001000e196412380750d060024356800501aa02940458014800f001c00480dd00060004009800b00220deca8b94050d5603e4a2f91f88017002406e800101ee001c00080090016) (q (ReplayFast.packedGroup 3 0xacc5b540138186000407c800f00260054013802d1f1e060c0189022802b003c818800f006e410a007c00f0027002c01d802725a9003e06d80892066009c016800f0112060c7c6400f811200c480f4009808a009c00095a92535000e00a80030012006c01480c5001e1d0428e80168013004c49a800300525874062874d0bfa002406e801c801324d4000801f12e24aac33e801b000a587400482610a2e01c402080fb00423ef4a228752800700a400180ea805300fc90d4003813e000a010c4470101007633b92910ca1005e00092c500da03e2006c017003d002600f8021005600a400e800d00120192006c011002a) (ReplayFast.packedGroup 2 0x6c0018001000a008c08a4003818a000c315800a8007001c008800f005a038c00680c500261d3400a91d31fd6002c001800900310056008800f005a0034022804d008200ba007c0c50002009c022874d00a900360448105001e3b32001c01101d2009400180c50002013c006828f04ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34457 : (runProg 6 (evenMask 217) (s34457,get4 s34457 0) p34457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R (R Z7417 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z934,(R (R (R Z5019 u62 62) u100 100) u126 126),Z934,Z934⟩,⟨Z1641,(R Z5616 u100 100),Z1641,Z1641⟩,⟨(R u113 Z2551 113),Z6385,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3762,Z7513,(R (R Z191 u84 84) u100 100)⟩,⟨Z1136,(R Z5148 u100 100),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5738,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2786 u126 126),Z6558,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4247 u62 62) u126 126),(R Z7666 u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),(R Z5276 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2184 u108 108),(R (R Z5970 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2916,Z6820,Z2916,Z2916⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4667 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5498,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R Z2381 u126 126),Z6194,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3264,(R (R Z7173 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z7435 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z997 20),(R Z5061 u91 91),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5646,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6420 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,Z7568,(R Z270 u8 8)⟩,⟨Z1158,Z5179,Z1158,Z1158⟩,⟨Z1969,(R Z5770 u100 100),Z1969,Z1969⟩,⟨(R u103 Z2827 103),(R Z6624 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z483,(R (R Z4363 u62 62) u126 126),(R Z7711 u104 104),Z483⟩,⟨Z1328,Z5306,Z1328,Z1328⟩,⟨(R Z2240 u108 108),Z6006,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2992,Z6847,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4910,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5531 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3318,Z7221,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7459 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1015 20),Z5097,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1762 u100 100),(R Z5673 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2649 u60 60),(R Z6462 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z298,Z3861,Z7592,Z298⟩,⟨Z1190,(R (R Z5220 u62 62) u126 126),Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),Z5803,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2848,Z6768,Z2848,Z2848⟩⟩,⟨⟨Z506,(R Z4490 u91 91),(R Z7816 u104 104),Z506⟩,⟨Z1357,Z5437,Z1357,Z1357⟩,⟨(R u45 Z2304 45),Z6049,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3083 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z724,(R Z4956 u100 100),Z724,Z724⟩,⟨(R u93 Z1528 93),Z5553,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3355,(R (R Z7305 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R (R Z7486 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1111,Z5121,Z1111,Z1111⟩,⟨(R u44 Z1823 44),(R Z5708 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2756 u62 62),Z6510,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4113 u62 62) u126 126),Z7640,(R u103 Z342 103)⟩,⟨(R u20 Z1214 20),(R (R Z5245 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2122 109),Z5853,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,Z6796,Z2870,Z2870⟩⟩,⟨⟨Z545,(R Z4564 u100 100),Z545,Z545⟩,⟨Z1386,(R Z5466 u100 100),Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6094,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7070 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4989 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5583,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R (R Z6348 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z7384,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R Z7421 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z5038,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1650,(R (R Z5623 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2555 113),Z6398,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7521,(R u65 Z221 65)⟩,⟨Z1140,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5743,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2805,(R Z6572 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7678,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z5978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),Z6828,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z593,(R (R Z4687 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1473 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3284,(R (R Z7190 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7440 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z1001 20),Z5066,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1723,(R (R Z5653 u91 91) u100 100),Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z3830,Z7573,Z281⟩,⟨Z1169,(R (R Z5185 u62 62) u126 126),Z1169,Z1169⟩,⟨(R Z1973 u104 104),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨Z491,Z4386,Z7731,Z491⟩,⟨Z1336,(R Z5421 u100 100),Z1336,Z1336⟩,⟨(R u44 Z2246 44),Z6016,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3018,(R Z6857 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4919 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2452 44),(R (R Z6299 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3323,Z7237,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),(R Z5105 u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1787 u39 39),(R (R (R Z5691 u62 62) u91 91) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2681,Z6474,Z2681,Z2681⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3880,(R Z7611 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1197,Z5226,Z1197,Z1197⟩,⟨Z2044,(R (R Z5812 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2852,(R (R Z6781 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z510,(R (R (R Z4507 u62 62) u91 91) u126 126),Z510,Z510⟩,⟨Z1368,(R Z5447 u91 91),Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6056,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3091 124),Z6948,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4962,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5566,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,Z7495,(R u65 Z125 65)⟩,⟨Z1118,(R (R Z5128 u91 91) u100 100),Z1118,Z1118⟩,⟨Z1828,(R Z5713 u100 100),Z1828,Z1828⟩,⟨Z2763,Z6526,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z380 72),Z4134,(R Z7644 u104 104),(R u72 Z380 72)⟩,⟨(R u72 Z1230 72),(R (R (R Z5256 u62 62) u91 91) u126 126),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2140 44),Z5859,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2877,Z6803,Z2877,Z2877⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4583 u62 62) u100 100) u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1416,(R Z5472 u100 100),Z1416,Z1416⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3233,(R (R Z7078 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R u20 Z894 20),(R Z4997 u91 91),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),(R Z5594 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6354,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R Z7401 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R (R Z7426 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R Z988 u91 91),Z5047,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1656 u80 80),(R (R Z5636 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2574,Z6404,Z2574,Z2574⟩⟩,⟨⟨Z244,Z3794,Z7530,Z244⟩,⟨Z1145,Z5161,Z1145,Z1145⟩,⟨Z1936,Z5749,Z1936,Z1936⟩,⟨(R Z2812 u39 39),Z6588,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z465,(R Z4329 u100 100),Z7688,Z465⟩,⟨Z1309,(R (R Z5296 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u44 Z2199 44),Z5986,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6833,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4702 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3297 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨(R u20 Z1005 20),Z5072,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1736,(R Z5659 u91 91),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3847,Z7578,(R u72 Z286 72)⟩,⟨Z1173,Z5209,Z1173,Z1173⟩,⟨(R u103 Z2015 103),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨Z498,(R (R Z4415 u62 62) u126 126),(R Z7747 u104 104),Z498⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨(R u44 Z2253 44),Z6024,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3028 124),Z6877,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4930,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5541,Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6304 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3327,(R (R Z7294 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R (R Z7475 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),(R (R (R Z5696 u62 62) u91 91) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),Z6480,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3884,Z7626,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1201,Z5231,Z1201,Z1201⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5841 u62 62) u126 126),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2856,(R (R Z6787 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z519,Z4526,Z519,Z519⟩,⟨Z1375,(R Z5453 u91 91),Z1375,Z1375⟩,⟨(R u109 Z2317 109),(R Z6070 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6971,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4972,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3412,Z7337,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7501,(R u65 Z129 65)⟩,⟨Z1124,(R Z5133 u91 91),Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z5719,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2773,Z6536,Z2773,Z2773⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4182 u62 62) u126 126),Z7654,(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1237 72),Z5263,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2156,(R (R Z5868 u62 62) u126 126),Z2156,Z2156⟩,⟨(R Z2887 u104 104),Z6808,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4614 u62 62) u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u20 Z1424 20),(R (R Z5479 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2336 45),Z6158,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z7089,Z3242,Z3242⟩⟩,⟨⟨Z926,Z5005,Z926,Z926⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6360,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R (R Z7407 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7431 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),(R (R Z5056 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5641 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z264,Z3813,Z7558,Z264⟩,⟨Z1149,Z5173,Z1149,Z1149⟩,⟨Z1945,(R Z5757 u100 100),Z1945,Z1945⟩,⟨(R u103 Z2819 103),(R Z6610 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z475,Z4345,Z7696,Z475⟩,⟨Z1321,(R (R Z5301 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2236 u108 108),Z5994,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2976 124),Z6838,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4729 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R Z5526 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6270,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3308 124),Z7203,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R (R Z7451 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),(R Z5092 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1757,(R (R Z5666 u91 91) u100 100),Z1757,Z1757⟩,⟨(R u113 Z2617 113),Z6454,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3854,Z7586,Z290⟩,⟨Z1180,Z5215,Z1180,Z1180⟩,⟨(R (R u103 Z2024 103) u104 104),Z5797,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2844,(R (R Z6749 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z502,Z4454,(R Z7775 u104 104),Z502⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R (R u44 Z2266 44) u60 60),Z6034,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3042,(R (R Z6934 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z719 u80 80),Z4936,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5547 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7481 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1096,(R Z5115 u91 91),Z1096,Z1096⟩,⟨Z1819,(R Z5701 u91 91),Z1819,Z1819⟩,⟨Z2734,Z6490,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z334 72),Z3891,(R Z7635 u104 104),(R u72 Z334 72)⟩,⟨(R u20 Z1206 20),Z5238,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2110 109),Z5846,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2864,(R (R Z6792 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z536,(R (R Z4546 u62 62) u126 126),Z536,Z536⟩,⟨Z1382,Z5459,Z1382,Z1382⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6993 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4978,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5577,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z7342,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3756,Z7509,(R u20 Z161 20)⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨(R u44 Z1836 44),Z5732,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2782 u126 126),Z6548,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R Z4206 u91 91),(R Z7661 u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u72 Z1247 72),(R Z5268 u100 100),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R Z2891 u104 104),Z6815,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u44 Z569 44),Z4654,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1451,(R (R Z5492 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3259,Z7122,Z3259,Z3259⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5010 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1630 u16 16),(R Z5608 u100 100),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2531 49),Z6380,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,(R (R Z7411 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R Z7418 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z936,Z5022,Z936,Z936⟩,⟨Z1643,Z5618,Z1643,Z1643⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z7516,(R u1 Z195 1)⟩,⟨Z1137,(R Z5150 u100 100),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5739,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4314,Z7673,(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),Z5278,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2185 u108 108),(R (R Z5972 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2921 113),(R Z6821 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4669,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1468 29),Z5499,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z6202 u104 104),Z2382,Z2382⟩,⟨Z3272,Z7177,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z35,Z3577,(R (R (R Z7436 u16 16) u80 80) u104 104),Z35⟩,⟨(R u20 Z998 20),Z5062,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5648 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3825,Z7569,(R u72 Z275 72)⟩,⟨Z1160,(R (R Z5181 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1970,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1970,Z1970⟩,⟨Z2828,(R Z6628 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z486,(R (R Z4364 u62 62) u126 126),Z7718,Z486⟩,⟨Z1329,(R (R Z5308 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨(R Z2997 u126 126),(R Z6848 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4911 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5532 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R Z6295 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z67 65)⟩,⟨Z1042,Z5098,Z1042,Z1042⟩,⟨Z1763,(R Z5676 u91 91),Z1763,Z1763⟩,⟨(R u124 Z2659 124),(R Z6464 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z300,Z3866,(R Z7606 u104 104),Z300⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨(R u103 Z2029 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2849,(R Z6771 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z507,(R Z4492 u91 91),Z7833,Z507⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z6050,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3085 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z741,Z4957,Z741,Z741⟩,⟨(R u93 Z1529 93),Z5555,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R (R Z7306 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R (R Z7488 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1114,Z5123,Z1114,Z1114⟩,⟨Z1824,(R Z5710 u100 100),Z1824,Z1824⟩,⟨Z2757,Z6512,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4114 u62 62) u126 126),Z7641,(R u103 Z344 103)⟩,⟨Z1216,(R Z5249 u91 91),Z1216,Z1216⟩,⟨(R u109 Z2128 109),(R (R Z5855 u62 62) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z6797,Z2871,Z2871⟩⟩,⟨⟨Z547,(R Z4568 u100 100),Z547,Z547⟩,⟨Z1413,(R Z5467 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4991 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6349,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R Z7398 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R (R Z7422 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z5040 u62 62) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1653 u80 80),Z5624,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),Z6400,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7522,(R u65 Z226 65)⟩,⟨Z1142,(R Z5156 u100 100),Z1142,Z1142⟩,⟨Z1924,(R (R Z5745 u62 62) u126 126),Z1924,Z1924⟩,⟨(R Z2808 u39 39),Z6578,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z455,(R Z4322 u91 91),Z7681,Z455⟩,⟨(R u93 Z1299 93),Z5284,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z2942,Z6829,Z2942,Z2942⟩⟩,⟨⟨Z594,Z4689,Z594,Z594⟩,⟨(R u29 Z1474 29),Z5505,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6222,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3285 u60 60) u62 62),(R (R Z7191 u16 16) u80 80),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7442 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z1002 20),Z5068,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1733,(R Z5656 u91 91),Z1733,Z1733⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3841,Z7575,Z283⟩,⟨Z1170,(R (R Z5188 u62 62) u126 126),Z1170,Z1170⟩,⟨(R Z1974 u104 104),(R Z5778 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),Z6666,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z492,Z4406,Z7736,Z492⟩,⟨Z1341,Z5422,Z1341,Z1341⟩,⟨(R u44 Z2247 44),Z6018,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3020 u60 60),(R Z6862 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u93 Z1497 93),Z5537,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2459 u16 16),(R (R Z6300 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3324,Z7238,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z1065,Z5106,Z1065,Z1065⟩,⟨(R Z1788 u39 39),(R Z5692 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),Z6476,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3881,Z7618,(R (R Z323 u8 8) u39 39)⟩,⟨Z1198,Z5228,Z1198,Z1198⟩,⟨Z2047,Z5813,Z2047,Z2047⟩,⟨Z2853,(R (R Z6782 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z511,(R Z4514 u100 100),Z511,Z511⟩,⟨Z1369,(R Z5449 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3093 124),Z6959,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z750,(R (R Z4964 u62 62) u126 126),Z750,Z750⟩,⟨(R Z1552 u126 126),Z5568,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2506 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,Z7321,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,Z7496,(R u65 Z126 65)⟩,⟨Z1119,(R Z5129 u91 91),Z1119,Z1119⟩,⟨(R u44 Z1829 44),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2764,Z6529,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z382 72),Z4146,Z7646,(R u72 Z382 72)⟩,⟨Z1231,(R Z5257 u91 91),Z1231,Z1231⟩,⟨(R u44 Z2150 44),(R (R Z5862 u62 62) u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2879,Z6805,Z2879,Z2879⟩⟩,⟨⟨(R Z561 u91 91),(R (R (R Z4584 u62 62) u100 100) u126 126),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u20 Z1418 20),Z5474,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3234,(R (R Z7080 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u20 Z895 20),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1594 93),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6356,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7428 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R (R Z5049 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1657 u80 80),Z5637,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3795,Z7538,Z247⟩,⟨Z1146,(R (R Z5163 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1937,(R (R Z5752 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2815,Z6596,Z2815,Z2815⟩⟩,⟨⟨Z466,Z4334,(R Z7689 u104 104),Z466⟩,⟨Z1310,Z5297,Z1310,Z1310⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R Z2970 u60 60),Z6834,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4703 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R Z5521 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6238,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3298,(R (R Z7200 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7447 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z1006 20),Z5088,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1737,(R (R (R Z5661 u62 62) u91 91) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6446,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3848,Z7582,(R u72 Z287 72)⟩,⟨Z1175,Z5211,Z1175,Z1175⟩,⟨(R u103 Z2016 103),(R Z5785 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z6737,Z2841,Z2841⟩⟩,⟨⟨Z499,(R Z4422 u91 91),Z7759,Z499⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨(R u44 Z2255 44),Z6026,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3030 124),Z6882,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4932,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5542 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6305 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3328,(R (R Z7295 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R (R Z7477 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),(R Z5697 u91 91),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2714 113),Z6482,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3885,Z7631,(R u72 Z331 72)⟩,⟨(R u20 Z1202 20),(R (R Z5233 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5842,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2858,(R (R Z6788 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z522,Z4531,Z522,Z522⟩,⟨Z1376,(R Z5454 u100 100),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R Z6072 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6984 u104 104),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4973,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5573,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,Z7338,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7502,(R u65 Z130 65)⟩,⟨Z1125,(R (R (R Z5136 u62 62) u91 91) u126 126),Z1125,Z1125⟩,⟨(R u44 Z1833 44),Z5721,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2776,(R Z6538 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4183 u62 62) u126 126),Z7655,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u72 Z1241 72),Z5264,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2170,(R (R Z5871 u62 62) u126 126),Z2170,Z2170⟩,⟨Z2888,(R Z6810 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z565,(R (R Z4615 u62 62) u126 126),Z565,Z565⟩,⟨Z1425,Z5480,Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z6170,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3246,(R Z7099 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z927,Z5006,Z927,Z927⟩,⟨(R Z1627 u16 16),Z5603,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R (R Z7408 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z7432 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z994 20),Z5058,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,Z3816,Z7560,Z265⟩,⟨Z1152,Z5174,Z1152,Z1152⟩,⟨Z1946,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1946,Z1946⟩,⟨(R u103 Z2821 103),(R Z6612 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z476,Z4353,Z7699,Z476⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6840 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4730 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5527 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6282,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3309 124),Z7215,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R (R Z7452 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1010 20),Z5093,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1759 u100 100),(R (R Z5668 u91 91) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2628,Z6456,Z2628,Z2628⟩⟩,⟨⟨Z291,Z3855,Z7587,Z291⟩,⟨Z1181,Z5216,Z1181,Z1181⟩,⟨(R (R u103 Z2025 103) u104 104),Z5798,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2845,Z6750,Z2845,Z2845⟩⟩,⟨⟨Z503,(R (R Z4462 u62 62) u126 126),(R Z7803 u104 104),Z503⟩,⟨Z1354,(R Z5433 u100 100),Z1354,Z1354⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6042 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3051 u91 91),(R (R Z6935 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z720 u80 80),Z4952,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,(R (R Z7301 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,(R (R Z7482 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1098,(R Z5117 u100 100),Z1098,Z1098⟩,⟨(R u44 Z1820 44),(R (R (R Z5703 u62 62) u91 91) u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2747,Z6492,Z2747,Z2747⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4074 u91 91),Z7637,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u20 Z1208 20),Z5240,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2115 109),(R (R Z5848 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2865,Z6793,Z2865,Z2865⟩⟩,⟨⟨Z539,(R (R Z4547 u62 62) u126 126),Z539,Z539⟩,⟨Z1383,Z5460,Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7015 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4984,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z7343,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,Z7510,(R Z163 u8 8)⟩,⟨Z1133,Z5142,Z1133,Z1133⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨Z2783,Z6550,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4211,(R Z7662 u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R Z1249 u84 84),(R Z5270 u100 100),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2181,Z5960,Z2181,Z2181⟩,⟨(R Z2892 u104 104),Z6817,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z573,Z4657,Z573,Z573⟩,⟨(R u124 Z1452 124),Z5493,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7127,Z3260,Z3260⟩⟩,⟨⟨(R Z931 u84 84),Z5011,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1631 u16 16),(R Z5610 u100 100),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2532 49),Z6382,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,(R (R Z7412 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R (R Z7419 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u20 Z941 20),Z5023,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1645,Z5619,Z1645,Z1645⟩,⟨(R u113 Z2553 113),Z6393,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,Z7517,(R u1 Z200 1)⟩,⟨Z1138,(R Z5151 u100 100),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z5741 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,Z6562,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4316,Z7674,(R u65 Z441 65)⟩,⟨Z1278,Z5280,Z1278,Z1278⟩,⟨(R Z2186 u108 108),Z5974,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),Z6823,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4685 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1469 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z6204 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3273,(R (R Z7188 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R Z7438 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z999 20),(R Z5063 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5649,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3826,(R Z7570 u104 104),(R u72 Z276 72)⟩,⟨Z1164,Z5182,Z1164,Z1164⟩,⟨(R Z1971 u104 104),(R Z5773 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2829 103),Z6656,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z488,Z4366,Z7722,Z488⟩,⟨Z1330,(R (R Z5312 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u44 Z2243 44),Z6012,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2999,Z6853,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4914,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5533,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z6296 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3320,Z7226,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1765,Z1765⟩,⟨(R u124 Z2665 124),Z6470,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z314,Z3868,(R Z7607 u104 104),Z314⟩,⟨Z1195,Z5224,Z1195,Z1195⟩,⟨Z2041,Z5807,Z2041,Z2041⟩,⟨Z2850,(R (R Z6779 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z508,(R Z4498 u91 91),Z7847,Z508⟩,⟨Z1359,(R (R Z5441 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u45 Z2309 45),Z6052,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3087 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4959,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3372,Z7308,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,Z7489,(R u65 Z117 65)⟩,⟨Z1116,(R (R Z5125 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u44 Z1826 44),(R Z5711 u100 100),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2758 u62 62),Z6516,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4115 u62 62) u126 126),Z7642,(R u103 Z345 103)⟩,⟨(R u20 Z1219 20),(R Z5252 u91 91),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2133,Z5856,Z2133,Z2133⟩,⟨Z2873,Z6800,Z2873,Z2873⟩⟩,⟨⟨Z551,(R (R (R Z4581 u62 62) u100 100) u126 126),Z551,Z551⟩,⟨Z1414,(R Z5469 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R Z7076 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4995 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5592 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R Z7399 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R (R Z7423 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z5042,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1654,Z5633,Z1654,Z1654⟩,⟨(R u113 Z2557 113),Z6402,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7525,(R u65 Z227 65)⟩,⟨Z1143,Z5158,Z1143,Z1143⟩,⟨Z1928,Z5746,Z1928,Z1928⟩,⟨(R Z2810 u39 39),Z6580,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,Z4326,Z7686,Z459⟩,⟨(R Z1304 u91 91),Z5292,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u44 Z2197 44),Z5982,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2946,Z6830,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨(R u29 Z1477 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z6224,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3295 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R (R Z7443 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),Z5069,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1734,(R Z5657 u91 91),Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3843,Z7576,(R u72 Z284 72)⟩,⟨Z1171,(R (R Z5192 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1975,(R Z5779 u100 100),Z1975,Z1975⟩,⟨(R u103 Z2833 103),Z6672,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z496,(R (R Z4413 u62 62) u126 126),(R Z7742 u104 104),Z496⟩,⟨Z1342,Z5424,Z1342,Z1342⟩,⟨(R u44 Z2249 44),Z6020,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3023 u60 60),Z6869,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4927 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z5538,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6302 u16 16) u80 80),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3325,Z7245,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5108,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,(R Z5693 u91 91),Z1789,Z1789⟩,⟨(R u49 Z2688 49),Z6478,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3882,Z7622,(R u72 Z328 72)⟩,⟨Z1199,Z5229,Z1199,Z1199⟩,⟨(R Z2051 u39 39),(R (R Z5816 u62 62) u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2854,(R (R Z6783 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z512,(R Z4515 u100 100),Z512,Z512⟩,⟨Z1370,(R Z5450 u91 91),Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3096 124),(R Z6963 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4965,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,(R (R Z5570 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,Z7498,(R u65 Z127 65)⟩,⟨Z1121,(R Z5131 u91 91),Z1121,Z1121⟩,⟨Z1830,(R Z5716 u100 100),Z1830,Z1830⟩,⟨Z2770,Z6531,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z385 72),Z4154,Z7647,(R u72 Z385 72)⟩,⟨(R u72 Z1235 72),(R Z5258 u100 100),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2151 44),(R (R Z5864 u62 62) u126 126),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2881,Z6806,Z2881,Z2881⟩⟩,⟨⟨(R Z562 u91 91),Z4605,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1419,Z5475,Z1419,Z1419⟩,⟨(R u45 Z2333 45),Z6148,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3235,(R (R Z7081 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R u20 Z898 20),(R Z5002 u100 100),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1595 93),(R Z5598 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6357,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R (R Z7405 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R (R Z7429 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z991 20),Z5050,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1658 u80 80),Z5638,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2576 49),Z6408,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3799,Z7552,Z255⟩,⟨Z1147,Z5164,Z1147,Z1147⟩,⟨Z1940,(R Z5754 u100 100),Z1940,Z1940⟩,⟨(R u103 Z2816 103),Z6600,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z471,Z4336,Z7691,Z471⟩,⟨Z1311,Z5298,Z1311,Z1311⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R (R Z2972 u60 60) u62 62),Z6835,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4714 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z5523 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6246,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3299,(R (R Z7201 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7448 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z1007 20),Z5089,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1755,(R Z5662 u91 91),Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z6450,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3849,Z7583,(R u72 Z288 72)⟩,⟨Z1178,(R Z5212 u100 100),Z1178,Z1178⟩,⟨(R u103 Z2021 103),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2842,Z6742,Z2842,Z2842⟩⟩,⟨⟨Z500,Z4426,Z7762,Z500⟩,⟨Z1348,(R (R Z5429 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u44 Z2257 44),Z6028,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3031 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z696,Z4933,Z696,Z696⟩,⟨(R u29 Z1502 29),(R Z5544 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z6306 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3335,(R (R Z7296 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R (R Z7478 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1091,(R (R Z5113 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1811,(R Z5698 u91 91),Z1811,Z1811⟩,⟨(R u113 Z2720 113),Z6484,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3886,Z7633,(R u72 Z332 72)⟩,⟨Z1203,Z5234,Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),Z5843,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2859,(R (R Z6790 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z524,Z4534,Z524,Z524⟩,⟨Z1380,Z5457,Z1380,Z1380⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6987,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z776,Z4974,Z776,Z776⟩,⟨(R u29 Z1557 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z7339,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z7506,Z139⟩,⟨Z1127,(R Z5138 u100 100),Z1127,Z1127⟩,⟨Z1834,(R (R Z5723 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2779,(R Z6540 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4194,Z7658,(R (R u72 Z402 72) u104 104)⟩,⟨Z1242,(R (R Z5266 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R Z2889 u104 104),Z6812,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z567,Z4649,Z567,Z567⟩,⟨(R u20 Z1427 20),Z5488,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2356 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3256,(R Z7110 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z928,Z5007,Z928,Z928⟩,⟨Z1628,Z5604,Z1628,Z1628⟩,⟨(R u49 Z2529 49),Z6364,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R (R Z7409 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7433 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z5059,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3817,Z7565,Z267⟩,⟨Z1154,(R (R Z5176 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1948,(R Z5760 u100 100),Z1948,Z1948⟩,⟨Z2822,(R Z6616 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z477,Z4354,(R Z7707 u104 104),Z477⟩,⟨Z1323,Z5303,Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R Z5998 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2987 124),Z6842,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z618,(R (R Z4731 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1490 93),(R Z5528 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6286,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3314 u126 126),Z7216,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z1011 20),Z5095,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1760 u100 100),(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u20 Z2644 20),Z6458,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z292,Z3856,(R Z7589 u104 104),Z292⟩,⟨Z1183,Z5217,Z1183,Z1183⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5800 u62 62) u126 126),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2846,Z6751,Z2846,Z2846⟩⟩,⟨⟨Z504,(R (R Z4463 u62 62) u126 126),(R Z7804 u104 104),Z504⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3079 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4954 u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5550 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,(R (R Z7302 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R (R Z7484 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1107,Z5118,Z1107,Z1107⟩,⟨Z1821,(R Z5704 u91 91),Z1821,Z1821⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4078,Z7638,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨(R u109 Z2116 109),Z5849,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6794,Z2867,Z2867⟩⟩,⟨⟨Z542,(R Z4553 u100 100),Z542,Z542⟩,⟨Z1384,(R (R Z5462 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u109 Z2323 109),Z6090,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7068 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,(R Z7345 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3759,Z7511,(R u72 Z172 72)⟩,⟨Z1134,Z5144,Z1134,Z1134⟩,⟨(R u44 Z1838 44),(R (R Z5736 u62 62) u126 126),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2784 u126 126),Z6552,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4229,(R Z7663 u104 104),(R u1 Z408 1)⟩,⟨Z1254,(R Z5273 u100 100),Z1254,Z1254⟩,⟨Z2182,Z5962,Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z6818,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4665 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1455 124),Z5494,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z6186,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,(R Z7148 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R Z932 u84 84),(R Z5012 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1632 u16 16),(R Z5613 u100 100),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2549 113),Z6383,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R (R Z7413 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7420 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z954,(R (R Z5027 u62 62) u126 126),Z954,Z954⟩,⟨Z1647,Z5621,Z1647,Z1647⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,Z7519,(R u1 Z206 1)⟩,⟨Z1139,(R Z5153 u100 100),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5742,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),Z4317,Z7677,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5281,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z5976,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6826,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4686 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z5502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z6210,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3274,(R (R Z7189 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7439 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),Z5064,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1712,(R (R Z5652 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3829,Z7572,(R u72 Z277 72)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R Z5774 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2830 103),Z6660,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z489,Z4378,Z7726,Z489⟩,⟨Z1335,Z5420,Z1335,Z1335⟩,⟨(R u44 Z2244 44),Z6014,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3015,Z6855,Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4917,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5535,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2440 44),(R (R Z6298 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z5101,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1786 u39 39),(R Z5687 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6472,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z317,Z3875,(R Z7608 u104 104),Z317⟩,⟨Z1196,(R Z5225 u100 100),Z1196,Z1196⟩,⟨Z2042,(R (R Z5809 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2851,(R (R Z6780 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z509,(R (R (R Z4506 u62 62) u91 91) u126 126),Z509,Z509⟩,⟨Z1364,(R (R Z5444 u91 91) u100 100),Z1364,Z1364⟩,⟨(R u45 Z2312 45),Z6054,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3089 124),Z6947,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4960,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5558,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2501 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3373,Z7315,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7490,(R u65 Z118 65)⟩,⟨Z1117,Z5126,Z1117,Z1117⟩,⟨(R u44 Z1827 44),(R Z5712 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2760 u62 62),Z6524,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4119,Z7643,(R u103 Z346 103)⟩,⟨Z1229,(R Z5253 u91 91),Z1229,Z1229⟩,⟨Z2136,(R (R Z5858 u62 62) u126 126),Z2136,Z2136⟩,⟨Z2875,Z6801,Z2875,Z2875⟩⟩,⟨⟨Z556,(R (R (R Z4582 u62 62) u100 100) u126 126),Z556,Z556⟩,⟨(R u20 Z1415 20),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2329,Z6130,Z2329,Z2329⟩,⟨Z3216,(R (R Z7077 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z883,(R Z4996 u91 91),Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z5593 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6351,Z2522,Z2522⟩,⟨Z3454,(R (R Z7400 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7424 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5045 u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1655 u80 80),Z5634,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6403,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7526,(R u65 Z232 65)⟩,⟨Z1144,Z5159,Z1144,Z1144⟩,⟨Z1934,(R (R Z5748 u62 62) u126 126),Z1934,Z1934⟩,⟨(R Z2811 u39 39),Z6584,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z460,Z4327,Z7687,Z460⟩,⟨Z1307,Z5294,Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z5984,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6831 u104 104),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z605,(R (R Z4701 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1483 29),Z5516,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z6226,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3296 124),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z7444 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u20 Z1004 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,(R Z5658 u91 91),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3845,Z7577,(R u72 Z285 72)⟩,⟨Z1172,Z5208,Z1172,Z1172⟩,⟨(R Z1976 u104 104),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2835,(R (R Z6716 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z497,(R (R Z4414 u62 62) u126 126),(R Z7743 u104 104),Z497⟩,⟨Z1344,Z5425,Z1344,Z1344⟩,⟨(R u44 Z2251 44),Z6022,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3026 124),Z6873,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4928,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z6303 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3326,(R (R Z7293 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R (R Z7474 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5109,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R Z5694 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),Z6479,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3883,Z7624,(R u72 Z329 72)⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨(R (R Z2052 u8 8) u39 39),Z5838,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2855,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z518,Z4518,Z518,Z518⟩,⟨Z1374,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1374,Z1374⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6966,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4969 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5571,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,Z7334,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,Z7500,(R u65 Z128 65)⟩,⟨Z1122,(R Z5132 u91 91),Z1122,Z1122⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨Z2772,Z6534,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z391 72),Z4165,Z7651,(R u72 Z391 72)⟩,⟨Z1236,Z5259,Z1236,Z1236⟩,⟨(R u44 Z2152 44),Z5865,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2884,Z6807,Z2884,Z2884⟩⟩,⟨⟨(R Z563 u91 91),Z4608,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u20 Z1421 20),Z5477,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2334 45),Z6152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7084,Z3237,Z3237⟩⟩,⟨⟨Z908,Z5003,Z908,Z908⟩,⟨(R Z1604 u91 91),Z5599,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2526 49),Z6358,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R (R Z7406 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z7430 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),(R (R Z5052 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6409,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z3811,Z7556,Z256⟩,⟨Z1148,Z5172,Z1148,Z1148⟩,⟨Z1943,(R Z5755 u100 100),Z1943,Z1943⟩,⟨Z2818,(R Z6608 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z472,Z4341,Z7692,Z472⟩,⟨Z1315,Z5299,Z1315,Z1315⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R u124 Z2975 124),Z6836,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4715 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1487 93),(R Z5525 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z6254,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3307 124),Z7202,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7450 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z1008 20),Z5091,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1756,(R (R Z5665 u91 91) u100 100),Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6452,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3852,Z7585,(R u72 Z289 72)⟩,⟨Z1179,Z5213,Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z5796,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,Z6748,Z2843,Z2843⟩⟩,⟨⟨Z501,(R Z4429 u100 100),(R Z7771 u104 104),Z501⟩,⟨Z1349,Z5430,Z1349,Z1349⟩,⟨(R u44 Z2260 44),Z6032,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3033 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4935 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5546 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z6308 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3337,(R (R Z7298 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7479 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1095,Z5114,Z1095,Z1095⟩,⟨(R Z1815 u100 100),(R (R (R Z5700 u62 62) u91 91) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2731,Z6486,Z2731,Z2731⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3888,Z7634,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1205,(R Z5237 u100 100),Z1205,Z1205⟩,⟨(R u45 Z2084 45),(R (R Z5845 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2862,(R (R Z6791 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨Z531,Z4538,Z531,Z531⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6991,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4977 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3420,Z7341,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7507,Z141⟩,⟨Z1128,Z5139,Z1128,Z1128⟩,⟨(R u44 Z1835 44),Z5724,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2781 u126 126),Z6546,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4198,Z7659,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1243 72),Z5267,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2172,Z5956,Z2172,Z2172⟩,⟨(R Z2890 u104 104),Z6813,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z568,Z4652,Z568,Z568⟩,⟨(R u20 Z1430 20),Z5490,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2357 109),Z6178,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7120 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z929,Z5008,Z929,Z929⟩,⟨(R Z1629 u16 16),(R (R Z5606 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R (R Z7410 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R (R Z7434 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z996 20),Z5060,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5645 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6418 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3818,Z7567,(R Z269 u8 8)⟩,⟨Z1155,Z5177,Z1155,Z1155⟩,⟨Z1967,(R Z5768 u100 100),Z1967,Z1967⟩,⟨(R u103 Z2823 103),(R Z6620 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z478,(R (R Z4362 u62 62) u126 126),(R Z7709 u104 104),Z478⟩,⟨Z1327,(R (R Z5305 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R Z6000 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2988 124),Z6845,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4906,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6291,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7455 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1014 20),Z5096,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1761 u100 100),(R (R Z5671 u91 91) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u20 Z2647 20),Z6460,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z293,Z3857,Z7591,Z293⟩,⟨Z1184,Z5218,Z1184,Z1184⟩,⟨(R (R u103 Z2027 103) u104 104),Z5801,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2847,(R (R Z6764 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z505,(R Z4470 u91 91),(R Z7808 u104 104),Z505⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨(R u45 Z2300 45),Z6048,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3080 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z722,Z4955,Z722,Z722⟩,⟨(R u93 Z1527 93),Z5552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,(R (R Z7303 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R (R Z7485 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1108,Z5120,Z1108,Z1108⟩,⟨Z1822,(R (R (R Z5707 u62 62) u91 91) u126 126),Z1822,Z1822⟩,⟨(R Z2755 u62 62),(R Z6504 u104 104),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4079,Z7639,(R u103 Z341 103)⟩,⟨(R u20 Z1212 20),Z5243,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2121 109),(R (R Z5852 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z6795,Z2868,Z2868⟩⟩,⟨⟨Z543,(R Z4556 u100 100),Z543,Z543⟩,⟨Z1385,(R Z5464 u100 100),Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4986,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z7350,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3761,Z7512,(R u72 Z178 72)⟩,⟨Z1135,(R (R Z5146 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1841,Z5737,Z1841,Z1841⟩,⟨(R Z2785 u126 126),Z6556,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4246 u62 62) u126 126),(R Z7664 u104 104),(R u1 Z414 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z5966,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2908 49),Z6819,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4666 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1458 124),(R (R Z5497 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),Z6192,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,(R Z7151 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z933 u84 84),(R Z5017 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1637,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1637,Z1637⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34457 ok34457)
