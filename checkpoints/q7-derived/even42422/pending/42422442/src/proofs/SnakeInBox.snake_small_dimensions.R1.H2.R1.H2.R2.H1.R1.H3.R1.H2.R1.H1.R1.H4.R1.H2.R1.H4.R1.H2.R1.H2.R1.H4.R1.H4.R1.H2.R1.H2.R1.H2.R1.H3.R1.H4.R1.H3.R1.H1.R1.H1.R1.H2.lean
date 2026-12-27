import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 94567664025616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 10067050518) (lf 1876069) (lf 1876069))) (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 56628003266567) (lf 98966247473176) (lf 56628003266567) (lf 56628003266567)) (node (lf 1026937276495052932) (lf 13154607172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 15838576696) (lf 7449927727) (lf 7449927727))) (node (node (lf 87420906365067) (lf 783720904101576748) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1107994370387132486) (lf 1712209) (lf 1712209)) (node (lf 17181884648) (lf 8707746005082144538672) (lf 17181884648) (lf 17181884648))) (node (node (lf 86321931657363) (lf 954868679756505152) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7379508373079091216430) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691792317210304249880) (lf 1153049057083326472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359007) (lf 140753863868504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 7084369458605781860368) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 936831191234314262) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 819738699561877528) (lf 13490004103) (lf 13490004103)) (node (lf 15637815463) (lf 8265096191712208519192) (lf 15637815463) (lf 15637815463)) (node (lf 48933703852103) (lf 882795697320525860) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047094321) (lf 129755660517446) (lf 7047094321) (lf 7047094321))) (node (node (lf 6420178585566483398790) (lf 878300895061114926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 6715425577628246376478) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309182611) (lf 1108016360619688046) (lf 16309182611) (lf 16309182611)) (node (lf 2105569) (lf 1153055656837546032) (lf 2105569) (lf 2105569))) (node (node (lf 7822230220957885309074) (lf 14227767363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 6124994650483552600078) (lf 794717) (lf 794717)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 85221681070094) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 108862657576996) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 1008889885857701912) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 1071947981182058534) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852433461) (lf 129757942218856) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719405) (lf 7896161313535881281566) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 9127526408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 8707800059272789360708) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 6346364587667236257808) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 123157382692916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348688) (lf 1153011674090078222) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 10773132750418740527108) (lf 6641602569237720039448) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 85222083985428) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 17181229094) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 878297595452440606) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 8264952078723155656732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 130852286480440) (lf 1925323) (lf 1925323)) (node (lf 16577880279) (lf 140748494929956) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 900819991971561526) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254360342726) (lf 7674728314962298044424) (lf 135254360342726) (lf 135254360342726)) (node (lf 3522833) (lf 8707908146763358076998) (lf 3522833) (lf 3522833))) (node (node (lf 7896026202252887867526) (lf 85771570872336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 117660629778496) (lf 516123) (lf 516123)) (node (lf 548899) (lf 114359142055956) (lf 548899) (lf 548899)) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3359067) (lf 286727) (lf 286727)) (node (lf 84122707067016) (lf 6715398548333900709904) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074909) (lf 936833943771676680) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 6125057705276382412822) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133315338247) (lf 963877532305375248) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282355879) (lf 7822239225953552613400) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 1269848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 2097208) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387271) (lf 819749701120606252) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349391) (lf 6715389548831227346974) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223377) (lf 1062963871671484496) (lf 6510223377) (lf 6510223377)) (node (lf 208914994659388) (lf 9076689893756261417008) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 117108525670547) (lf 1008911876090232867) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 7379517380278345973806) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 675616913677795340) (lf 778323) (lf 778323)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 7379562399781945344016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 1044920335097200652) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 140747555143702) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637717129) (lf 6641539521041959993372) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964745) (lf 1062939682415673380) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657384043480219696) (lf 13959364688) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 44531361898509) (lf 878307492130979886) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221903) (lf 100066161770526) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610133) (lf 639585917635510280) (lf 64327403610133) (lf 64327403610133)) (node (lf 3162371) (lf 108857557303352) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 761885) (lf 91268994875406) (lf 761885) (lf 761885)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 104464276209814) (lf 7379400274593406222360) (lf 104464276209814) (lf 104464276209814)) (node (lf 1441187619047702576) (lf 85221681332238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 819744752848519196) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 936845489918836784) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547861) (lf 135255768875116) (lf 16443547861) (lf 16443547861))) (node (node (lf 97316510998665) (lf 12080144436) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605713) (lf 7084333445201925619756) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254343) (lf 135249057988616) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 140750642413636) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 7084234350616960499728) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220062870) (lf 7896071254737473241142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140752589652176) (lf 1107963581578018830) (lf 140752589652176) (lf 140752589652176)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 1597475) (lf 4764852231) (lf 4764852231)) (node (lf 12148121765) (lf 7895981166252251250712) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 747682760361295894) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 114361021104176) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 878301993499017246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 7379562406379015110684) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730823) (lf 1044942876092203076) (lf 16040730823) (lf 16040730823)) (node (lf 2023607) (lf 1153018272770555942) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 1153029265873731592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293461) (lf 140751447720016) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 6420178585559972954128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 8265105220901695832128) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10268868744) (lf 7822203192758487072784) (lf 10268868744) (lf 10268868744)) (node (lf 499741) (lf 698136016963354636) (lf 499741) (lf 499741)) (node (lf 7852564549) (lf 6494001593950499291158) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 711652308504789016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515783) (lf 7822284261949826400280) (lf 15503515783) (lf 15503515783)) (node (lf 15503909063) (lf 15973179502) (lf 15503909063) (lf 15503909063)) (node (lf 7449976913) (lf 127556503011396) (lf 7449976913) (lf 7449976913))) (node (node (lf 11745239183) (lf 11544059948) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 7822194193255813709854) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329702032) (lf 130852286480472) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001663) (lf 8781587024572645507120) (lf 17249001663) (lf 17249001663))) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 8264961095818015064110) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 9395961868) (lf 1810635) (lf 1810635)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 109960827043856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 1107970729880502284) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 1153035863883120662) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 10201096216) (lf 13490069641) (lf 13490069641)) (node (lf 1044931881714614408) (lf 86871887822876) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 140748495478820) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443662547) (lf 134154378182736) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 900827139535339566) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 105563719991326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 7674521149379438624776) (lf 134704470319301) (lf 134704470319301)) (node (lf 3227907) (lf 129749620555832) (lf 3227907) (lf 3227907))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160135106716) (lf 108861181181966) (lf 123160135106716) (lf 123160135106716)) (lf 3408175))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 1098963530759962638) (lf 106115624304816) (lf 106115624304816)) (node (lf 15503777959) (lf 11140530214) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740152582149) (lf 13087506460) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 95667980976156) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1062946279485440048) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 135256305746036) (lf 2023543) (lf 2023543))) (node (node (lf 792713258540826760) (lf 963869282075697204) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702701) (lf 7895990184446622285868) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907479) (lf 8707610875103090622472) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326217) (lf 1153055658179723332) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 8264825971336519286800) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (node (lf 17181712592) (lf 1153055654555844622) (lf 17181712592) (lf 17181712592)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 9597689991) (lf 9597689991)) (node (lf 15369412773) (lf 7084333434206809341976) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 1044920335768289302) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906717924) (lf 134152230699056) (lf 15906717924) (lf 15906717924))) (node (node (lf 774704907278172292) (lf 10940039198) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 13624729743) (lf 1107993270875504708) (lf 13624729743) (lf 13624729743)) (node (lf 16577650871) (lf 140748629147686) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 1008906383028650038) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 8707754990291166740488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408153) (lf 1153051260938453072) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 86871082516496) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 7674638249566820237332) (lf 1990887) (lf 1990887)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1286299) (lf 7084360451406527102992) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 738675560435449868) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 8707655918795945803798) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 878297595049787416) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879637157) (lf 7822320290746845429784) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 2097307) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449747505) (lf 17181474884) (lf 7449747505) (lf 7449747505))) (node (node (lf 96217938911367) (lf 963864884029186092) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309199059) (lf 1099005862830047336) (lf 16309199059) (lf 16309199059)) (node (lf 140753999085758) (lf 8707908134668730171440) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 117108525670533) (lf 954873083104755784) (lf 117108525670533) (lf 117108525670533)) (node (lf 846776247694688404) (lf 109962840309806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1663131) (lf 17181016076) (lf 1663131) (lf 1663131)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 10403037198) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 1153055655092715542) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 963853888912908312) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 936839992360697894) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007157) (lf 15838576728) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 963865983540813870) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959233624260750) (lf 8265042151815214858270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 9127264264) (lf 134704470204565) (lf 134704470204565)) (node (lf 3318163) (lf 8707755023276515573828) (lf 3318163) (lf 3318163))) (node (node (lf 47832447049751) (lf 1008922877850550356) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 7822320306140008218676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 129751902421006) (lf 1843297) (lf 1843297)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 140750441906352) (lf 85222083723284) (lf 140750441906352) (lf 140750441906352)) (node (lf 1908967) (lf 11140792358) (lf 1908967) (lf 1908967))) (node (node (lf 9887652990688889487364) (lf 1008892084880957468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 7084360458003596869660) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 107762541953080) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1684411689229533238) (lf 1107975676205924388) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 936845489248239752) (lf 1008905279020490804) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702673) (lf 7822230229749414133804) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038389123694614) (lf 936823494652919816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162383) (lf 1153035867104346182) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 6641530507245635469328) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 109964048269376) (lf 516157) (lf 516157)) (node (lf 942183) (lf 96766955749396) (lf 942183) (lf 942183)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 8264925054926368129048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276696404162) (lf 11141341222) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307833233580) (lf 13288128568) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750411) (lf 963857187447791646) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936768500368374268044) (lf 8265042150715703230492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362766901390) (lf 1044943975603830854) (lf 114362766901390) (lf 114362766901390)) (node (lf 17248985321) (lf 96762929283120) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972287513) (lf 1153035862943596552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 1071986461069115480) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 6641602564839673528336) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 698134917183275016) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 96767089967126) (lf 1925283) (lf 1925283)) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 10330573028832560988168) (lf 7822194185559232315408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575901) (lf 792718755695558664) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 129752439291926) (lf 7315726437) (lf 7315726437))) (node (node (lf 13356032135) (lf 954842291477176336) (lf 13356032135) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 7896017195049270280216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 13288824902) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 15972810808) (lf 1958123) (lf 1958123))) (node (node (lf 96216999387275) (lf 878297596391964716) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 8265105201110486532124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 140750777180230) (lf 6510223433) (lf 6510223433)) (node (lf 17181868264) (lf 1153029268558086192) (lf 17181868264) (lf 17181868264))) (node (node (lf 99516071190675) (lf 963875884313002048) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 98967723868206) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 1153055654153191432) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 8781713156148537688168) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 10478164980977407000588) (lf 100065222246416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 891797947766325260) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 82469278122006) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 878301993096364056) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637733513) (lf 8265105198911463276568) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 891802896575283236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657385143260479536) (lf 134153707094086) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 7084360459103108497438) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 140753461534830) (lf 1744981) (lf 1744981)) (node (lf 2105537) (lf 1153056756349190192) (lf 2105537) (lf 2105537))) (node (node (lf 7822230218758660702340) (lf 14228676692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319459988) (lf 123156980039726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321693) (lf 675618013189423118) (lf 6510321693) (lf 6510321693)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 6641530511643681980440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 882790748645785614) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 140748629696550) (lf 128106595147973) (lf 128106595147973)) (node (lf 13724904574675183108148) (lf 135255500439656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697059469) (lf 864790095440904244) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622097) (lf 8265096195010743402526) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 1153035866970128452) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 6420151563962208682000) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161190) (lf 8265096207105371308084) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315920) (lf 747675607227482126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927599370608674) (lf 6715389545532692463640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 1044920335634071572) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 11811618864) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 810737553727979550) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 100066027552796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 891820488761327684) (lf 1663115) (lf 1663115)) (node (lf 16577880247) (lf 792724797640802342) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 900827140072210486) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 118211594469526) (lf 882780299661443080) (lf 118211594469526) (lf 118211594469526)) (node (lf 3358995) (lf 1153055658313941062) (lf 3358995) (lf 3358995))) (node (node (lf 7896026205551489900678) (lf 7822122127965194256400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 123158187999296) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 9932832788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 10268885140) (lf 7084333429808762830864) (lf 10268885140) (lf 10268885140)) (node (lf 499765) (lf 1062934733338279944) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 738672806019235862) (lf 7852630117) (lf 7852630117))) (node (node (lf 40133852274697) (lf 1008895936393117712) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419399) (lf 8264961083723387158552) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 15570526312) (lf 14430052551) (lf 14430052551)) (node (lf 16040911023) (lf 108864805060676) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 864785697394393132) (lf 9731956871) (lf 9731956871)) (node (lf 26941189316623) (lf 7084324430306089467934) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 1071971070926241872) (lf 15101206729) (lf 15101206729)) (node (lf 208914457788476) (lf 936845485422542896) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 86321931657349) (lf 1008911880586788928) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 90169349013516) (lf 778267) (lf 778267)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 1062934733606715404) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1153029266813255702) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 15637815433) (lf 6715326497336932417564) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 1071946881670430756) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986913395) (lf 127557308317776) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854089) (lf 900815587817930787) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971407) (lf 7896026205547059920926) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 1107994367903711288) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 15033172003) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 100067638165556) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 96766553096206) (lf 15101305045) (lf 15101305045)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (node (lf 104464276209806) (lf 85772107743256) (lf 104464276209806) (lf 104464276209806)) (node (lf 1441187619047669808) (lf 1044920335231418382) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 864780749122306076) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 96767425839152) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547829) (lf 17181802604) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697043081) (lf 13087703092) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477613) (lf 7379481350381815316524) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 17180983304) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8707908145663846449220) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834823) (lf 7379382255796850196496) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101296848) (lf 1153029266276384782) (lf 15101296848) (lf 15101296848)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 878285499884830736) (lf 2617434119) (lf 2617434119)) (node (lf 11611185285) (lf 8264916047727113371672) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 792718756635082774) (lf 1728707) (lf 1728707)) (node (lf 893035) (lf 11811881008) (lf 893035) (lf 893035))) (node (node (lf 702640716170477700) (lf 864780749256523806) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382927) (lf 1062957274601717828) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 8707745999584586399782) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 7822284272944942678060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348821) (lf 7674737322161552801800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 8707908152260916215888) (lf 3162391) (lf 3162391))) (node (node (lf 31337759301653) (lf 6641539514444890226704) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 116561655005256) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 135249863294996) (lf 1876163) (lf 1876163)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 237595) (lf 7895990169053459496976) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 698139315498287116) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 792716001547780118) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205143286557491204) (lf 878288798956634136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 7896071238244798824472) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 16509747227) (lf 14430036103) (lf 14430036103)) (node (lf 7449976881) (lf 129755526299716) (lf 7449976881) (lf 7449976881))) (node (node (lf 96217938911371) (lf 11543273516) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 7895981169550786134046) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 17181139032) (lf 1728595) (lf 1728595)) (node (lf 17248936127) (lf 1062946276331159600) (lf 17248936127) (lf 17248936127))) (node (node (lf 117108257235077) (lf 13422362691) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 105564793733166) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 7822320286348798918672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581247) (lf 140747891376140) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1062931982679998486) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 127554490237064) (lf 7822131141761518780444) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333745221) (lf 792724804284579878) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 7896071241543333707806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117112149942421) (lf 1153003977105915912) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 135247849783352) (lf 3260675) (lf 3260675))) (node (node (lf 47830836371475) (lf 963886879429279828) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 7896071253637961613364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 114358739402766) (lf 6510338135) (lf 6510338135)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 6641539518842936737816) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 10403086356) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 954852741669879836) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7822203199355556839452) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1071953478740197424) (lf 128107132035209) (lf 128107132035209)) (node (lf 65427854778423) (lf 17181868148) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 936828446616682632) (lf 963877534721294388) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751783085) (lf 8264925065921484406828) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1153012773199069192) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 936857580050448454) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 5829873768000938803216) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 123157516910646) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 82473304375316) (lf 843877) (lf 843877)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 15369281669) (lf 95667712540696) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853765) (lf 1071941933532561430) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307833233580) (lf 135251742343216) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907479523460) (lf 10603749406) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460010125) (lf 109961632350236) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 140750642962500) (lf 16040681615) (lf 16040681615)) (node (lf 17249001717) (lf 882802288551723056) (lf 17249001717) (lf 17249001717))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 1153030365385375752) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424537) (lf 1153055658985029712) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846103) (lf 7822131135164449013776) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 123159530176596) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 792714904183635988) (lf 1892515) (lf 1892515)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1302683) (lf 98965710602256) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 747682759690207244) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 9076590800270807924758) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907719) (lf 810737553325326360) (lf 9731907719) (lf 9731907719)) (node (lf 11208532105) (lf 116558433779736) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 747687708499165220) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726417) (lf 114362497499206) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671480967) (lf 1008900880973791267) (lf 10671480967) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 7822203200455068467230) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14295916691) (lf 1108013062084804712) (lf 14295916691) (lf 14295916691)) (node (lf 17181884606) (lf 8781695110963702595632) (lf 17181884606) (lf 17181884606))) (node (node (lf 117110136348821) (lf 954873077803057219) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675319574692) (lf 7822320302841473335342) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120960373571738) (lf 140746884055052) (lf 120960373571738) (lf 120960373571738)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 123154966773776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 738675560569667598) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 91270471270436) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 963877532842246168) (lf 2885787659) (lf 2885787659)) (node (lf 3154485291) (lf 6641602571436743295004) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 91269867700262) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852679253) (lf 16375513176) (lf 7852679253) (lf 7852679253))) (node (node (lf 10035389090457605750796) (lf 963877534318641198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 107761266884616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326211) (lf 1153030369411907652) (lf 3326211) (lf 3326211))) (node (node (lf 47832446984199) (lf 1008923970718318659) (lf 47832446984199) (lf 47832446984199)) (node (lf 135801968418967) (lf 8265042163909842763828) (lf 135801968418967) (lf 135801968418967)) (node (lf 12986944728738600517712) (lf 130851414065166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 7895918115857467949080) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 882790749048438804) (lf 1597507) (lf 1597507)) (node (lf 15638241481) (lf 129753513033766) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720907) (lf 1008913529384468508) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 7379508363183486566428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747592) (lf 108862053597240) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13798700558169410289718) (lf 1153029267752779812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 7896017206044386557996) (lf 106114751783057) (lf 106114751783057)) (node (lf 135804116164807) (lf 1062924286098341896) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 1044943972181147718) (lf 3244303) (lf 3244303))) (node (node (lf 6715326495144419672198) (lf 6715317483540607893520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 7822320312737077985344) (lf 499755) (lf 499755)) (node (lf 843843) (lf 9932570644) (lf 843843) (lf 843843)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 11812429872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906668716) (lf 13959299128) (lf 15906668716) (lf 15906668716))) (node (node (lf 25840603750407) (lf 963877533244899358) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488486564) (lf 116558702215196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855844003982) (lf 1062958374113345606) (lf 130855844003982) (lf 130855844003982)) (node (lf 140753999134952) (lf 1107982273275691056) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 46731190509573) (lf 12886237248) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 1044909887320686600) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473693) (lf 1099008059235991640) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 6715389541134645952528) (lf 48932092846089) (lf 48932092846089)) (node (lf 855787295240175770) (lf 698136016694919176) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990851) (lf 10066788374) (lf 1990851) (lf 1990851)) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 84122774184073) (lf 8264916043329066860560) (lf 84122774184073) (lf 84122774184073)) (node (lf 532541) (lf 882790748243132424) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 135249997512726) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 954842291477438480) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 8264952076524132401176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504451858498) (lf 13959913552) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943791) (lf 16375513144) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 810742494416699427) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 6420241643651337650206) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 114359611883600) (lf 53331750363153) (lf 53331750363153)) (node (lf 208914994790492) (lf 891809489148756016) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117108257235091) (lf 963875879145463872) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 8264952088618760306734) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 78074720927756) (lf 761939) (lf 761939)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606868) (lf 7822239221555506102288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 936833944040112140) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1062931982679736342) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 864780748853870616) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 6346391615862070296604) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 90170356072484) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657385143260282928) (lf 135253218738246) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9346855575561) (lf 878301994572759086) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 98966650126366) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248821441) (lf 1062957271447273528) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957683957892) (lf 14362001443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 8265096203806836424750) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 9076473702282449567758) (lf 761941) (lf 761941)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 6715317487938654404632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 891797947900542990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 11006574628) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 7822194192156302082076) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 882802294390292528) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662549) (lf 17181769832) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316511015049) (lf 878307492533633076) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477615) (lf 8265105202209998159902) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 129751499767816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3514795) (lf 1044942872669519940) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301511) (lf 6641512492847125954576) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989974220161174) (lf 8265105214304626065460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401323098192) (lf 9076545759876487626766) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211577))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 10773348923200854310916) (lf 7084324427007554584600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1071941933398343700) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 107763951239216) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 878300893987373086) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 7896026204447548293148) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415751) (lf 936856485035114564) (lf 14027415751) (lf 14027415751)) (node (lf 2023655) (lf 792724799788285990) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 8264961094718503436332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254360342678) (lf 8560172030501967134728) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178773) (lf 1044949469739286608) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551422750854) (lf 8264843985735028801552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 7896161332227578953792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 84122707067016) (lf 7379481334988652527632) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 9076536757075279380502) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 1008913528579162128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 7379562404179991855128) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 15838576667) (lf 13490512007) (lf 13490512007)) (node (lf 1958063) (lf 114362363281476) (lf 1958063) (lf 1958063))) (node (node (lf 96217938927759) (lf 900814494413422636) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 7379472335485979164702) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399313) (lf 1098992668690514000) (lf 14027399313) (lf 14027399313)) (node (lf 1711431637323710524) (lf 8560226095687728234544) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516339658901) (lf 1008911876090257472) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 7822239238048180518958) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765570287955020955674) (lf 96766418878476) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 121506572181645) (lf 7822284257551779889168) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 1071941932861472780) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 1153030366324899862) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268844169) (lf 10200834072) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 7084261378811794538524) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 1098968479434702884) (lf 48933703852101) (lf 48933703852101)) (node (lf 7718199347) (lf 129756331606096) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898505) (lf 900815593925050414) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 8264961087021922041886) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 82472499068936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 114355115524152) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 9529917454) (lf 15101304989) (lf 15101304989)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3309943) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 7895909108658213191704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187618913452080) (lf 1062934733740933134) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577781959) (lf 17181212708) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 10940022812) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1044931880975925296) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443416757) (lf 135255903092846) (lf 16443416757) (lf 16443416757))) (node (node (lf 114910844559501) (lf 954862087988478004) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702993) (lf 95669054717996) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254295) (lf 1153011673687425032) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260681) (lf 1153049061109858372) (lf 3260681) (lf 3260681))) (node (node (lf 118207768879239) (lf 83572547584016) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 8265042165009354391606) (lf 35737953558581) (lf 35737953558581)) (node (lf 17181712604) (lf 1062927584633487374) (lf 17181712604) (lf 17181712604)) (lf 3473723))) (node (node (node (lf 4764917767) (lf 774698303698001936) (lf 4764917767) (lf 4764917767)) (node (lf 15369347237) (lf 6641611576436974796824) (lf 15369347237) (lf 15369347237)) (node (lf 11953940559313576148996) (lf 936833944711200790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893029) (lf 127555160834096) (lf 893029) (lf 893029))) (node (node (lf 774698310208405636) (lf 878307491057238046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 7822284264148849655836) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730767) (lf 1071964473856475204) (lf 16040730767) (lf 16040730767)) (node (lf 16577781943) (lf 1153029267886997542) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 963870381587324982) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282405043) (lf 7896071249239915102252) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 891787498916200456) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 8781695128555888640080) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 7084261372214724771856) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 117661166649416) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 17181081620) (lf 1876131) (lf 1876131)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 253979) (lf 8264925050528321617936) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 7305703369191469744150) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143287027277830) (lf 774708756306296856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 8265006119719660945432) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 16510050422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944145) (lf 134153572876356) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671480971) (lf 13087637548) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 8264916051025648255006) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1062977065811017832) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 1107982273275953200) (lf 16577847487) (lf 16577847487))) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 7896071250339426730030) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 134149814779916) (lf 1728715) (lf 1728715)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 7896107262643771342864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 698139315632504846) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 140747555405846) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 954852741401444376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127555161342088) (lf 7895918118056491204636) (lf 127555161342088) (lf 127555161342088)) (node (lf 48933166948361) (lf 882796796832153638) (lf 48933166948361) (lf 48933166948361)) (node (lf 16309182643) (lf 17181573200) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398541) (lf 11677491246) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 8265006123018195828766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 3285391) (lf 17180590136) (lf 3285391) (lf 3285391))) (node (node (lf 30238650327047) (lf 963886874261880899) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 8265006135112823734324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338079) (lf 9530179598) (lf 6510338079) (lf 6510338079)) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 7084261376612771282968) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 738675560972320788) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1621353597059760200) (lf 108862791794726) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957888517) (lf 963856087935901724) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 1107982275759226928) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1684411689229664342) (lf 17181884534) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7674638247921714299016) (lf 1008905279020367907) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524526737) (lf 7084360466799689891884) (lf 97318524526737) (lf 97318524526737)) (node (lf 103366625961301253300994070) (lf 792708304966385672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195149) (lf 8560226107782356140102) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488007) (lf 6346382602065745772560) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405154423445291032) (lf 8265096208204882935862) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 827459) (lf 6493929535256949604372) (lf 827459) (lf 827459)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 7822203197156533583896) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 140747891458070) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307833233580) (lf 17181311024) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 7822320292945868685340) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 936857584546742342) (lf 16040648847) (lf 16040648847)) (node (lf 16577896681) (lf 891809487940681776) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190542357) (lf 900825489529700416) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 8265042159511796252716) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332425) (lf 936823495189987336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 1062977062656868440) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 8264852992934283558928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 8707655917696434176020) (lf 1990891) (lf 1990891)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1269907) (lf 7822230214356251344912) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 792718755963994124) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 1153018271696814102) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499207) (lf 878300893584719896) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 792723704772952100) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726385) (lf 13288276038) (lf 7315726385) (lf 7315726385))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 7895990176750040891422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 1071986464089030764) (lf 16309215443) (lf 16309215443)) (node (lf 17181819070) (lf 8781713125362212110384) (lf 17181819070) (lf 17181819070))) (node (node (lf 6641530511650192507012) (lf 963880284506996808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574676) (lf 8265042160611307880494) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810525) (lf 81373390077966) (lf 1810525) (lf 1810525)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 8265105194513416765456) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 747682759824424974) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 96768029491236) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 1008889885857439768) (lf 5033517067) (lf 5033517067)) (node (lf 3154468875) (lf 6715389547731715719196) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 1044926383417786406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852679221) (lf 16509747288) (lf 7852679221) (lf 7852679221))) (node (node (lf 10035389090457605750792) (lf 1008901984982138926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 108860778528776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 936856480538820676) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 5756068777307456864272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944728738600517712) (lf 135249460641806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 8264852997332330070040) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 891797948303196180) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 130853024677926) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 98966515908636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249731208) (lf 114359611818040) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1684411688424226870) (lf 1153030367264423972) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 82814444134824463330082835) (lf 864791194952532022) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460909) (lf 8264952087519248678956) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1107960283043135496) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 1062958370959065158) (lf 3408145) (lf 3408145))) (node (node (lf 7895918115861830975622) (lf 7084252365015470014480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 8265042170506912530496) (lf 516147) (lf 516147)) (node (lf 876611) (lf 107762072190996) (lf 876611) (lf 876611)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (node (lf 30239724199943) (lf 7084360455804573614104) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 458779) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 720952) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 1008895937332641822) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 117658213859356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855843971214) (lf 1071965573368102982) (lf 130855843971214) (lf 130855843971214)) (node (lf 17181884660) (lf 140749299974192) (lf 17181884660) (lf 17181884660))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 8265096202707324796972) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691760790363645214744) (lf 1062924286098604040) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 140753326932056) (lf 3490077) (lf 3490077))) (node (node (lf 10330428896601853558792) (lf 7084324422609508073488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 698139315229851656) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 108861718052886) (lf 1990819) (lf 1990819)) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 84122707067016) (lf 6641611572038928285712) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 17181098006) (lf 7047258181) (lf 7047258181))) (node (node (lf 13745036271623) (lf 963849490866397200) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 100065759117336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 720923) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943791) (lf 16509747256) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 810742501865848876) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189349415) (lf 6641602572536254922782) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416017) (lf 1044949473161969744) (lf 5436416017) (lf 5436416017)) (node (lf 208914994790460) (lf 8707755012281399296048) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516339626131) (lf 963877535526600768) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 7084369475098456277038) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 81373255860236) (lf 761883) (lf 761883)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 10478164998020038606860) (lf 8264961079325340647440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 85221547114508) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 1107967979624529942) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778629) (lf 864774695835664408) (lf 10268778629) (lf 10268778629)) (node (lf 15637815461) (lf 6420178592157042720796) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745223) (lf 1044925283906158628) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657385142991847472) (lf 17181491270) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 26939175854093) (lf 864786796906020910) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458762415) (lf 8264952079822667284510) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 78074452492296) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 140750642249784) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957885309060) (lf 14362001475) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796951) (lf 8265105211006091182126) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820701) (lf 1153003977508569102) (lf 6241820701) (lf 6241820701)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3211639) (lf 9463472261) (lf 9463472261)) (node (lf 87421510402190) (lf 7084252369413516525592) (lf 87421510402190) (lf 87421510402190)) (node (lf 1441187619047702584) (lf 936833944174329870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 127554355527716) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 891809493645049904) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662517) (lf 134156257230956) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719377) (lf 6715398563727063498796) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 134149546344456) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1062957271447437380) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 6715299469142098378768) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 105565330604086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345474257) (lf 936826793187803150) (lf 141302345474257) (lf 141302345474257)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 107214463729699) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 94568200896536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 738675561106538518) (lf 1630403) (lf 1630403)) (node (lf 1071986469458493610) (lf 108863462883376) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293049477) (lf 819744752982736926) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 8264961085922410414108) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415695) (lf 107762542116932) (lf 14027415695) (lf 14027415695)) (node (lf 2023639) (lf 9076590809066900946982) (lf 2023639) (lf 2023639))) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 135254360244374) (lf 8707745983091911983112) (lf 135254360244374) (lf 135254360244374)) (node (lf 3277077) (lf 1062963868517204048) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 6346391609265000529936) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 8265096213702441074752) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 10268885128) (lf 95667175669776) (lf 10268885128) (lf 10268885128)) (node (lf 499757) (lf 1098963530357309448) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 1153011674626949142) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 734172511369134104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 105563317338136) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497927) (lf 15838961772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976937) (lf 13154058308) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671497359) (lf 11543085091) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060943) (lf 94568603549726) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206673) (lf 127553751547992) (lf 15101206673) (lf 15101206673)) (node (lf 17249001711) (lf 8707800048277673082928) (lf 17249001711) (lf 17249001711))) (node (node (lf 117108525703317) (lf 1008913531800387648) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 7896026214343152943150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 114358605185036) (lf 1810643) (lf 1810643)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 8265006115321614434320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 1098963530625744908) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 936831191771381782) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (node (lf 127555161342116) (lf 7379409283991684235292) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874309) (lf 1107975678689460260) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577896691) (lf 130855843250256) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 900815587818102830) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 7379562407478526738462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 675614714654539784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 1062963868517138488) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 105565196386356) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 107761669537806) (lf 14832803997) (lf 14832803997)) (lf 3359023))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 1071941932995690510) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577781927) (lf 96768163708966) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 10469531676) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1062946276330831899) (lf 114912455598217) (lf 114912455598217)) (node (lf 1103514964915290292) (lf 17181818990) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114910844559497) (lf 963869287243235380) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477585) (lf 7822203208151649861676) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003799) (lf 747672308692598792) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293449) (lf 1153051260133146692) (lf 3293449) (lf 3293449))) (node (node (lf 118209782161559) (lf 7822104113566684741648) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 116560447045686) (lf 31339772813337) (lf 31339772813337)) (node (lf 140752589652176) (lf 140747018534926) (lf 140752589652176) (lf 140752589652176)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 774708755769425936) (lf 4765048839) (lf 4765048839)) (node (lf 12148056197) (lf 6715398552731947221016) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 85222218203158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892973) (lf 129754184122416) (lf 892973) (lf 892973))) (node (node (lf 774704907479523466) (lf 900827138461597726) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915728511117) (lf 7896071240443822080028) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040681671) (lf 1098986071620747332) (lf 16040681671) (lf 16040681671)) (node (lf 16577650871) (lf 1062940778773020710) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 963877534855512118) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 8265006130714777223212) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 8781713142954398154832) (lf 3326231) (lf 3326231))) (node (node (lf 31337759301641) (lf 7379409277394614468624) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 123158724870216) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 792714902036152340) (lf 1925351) (lf 1925351)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 221203) (lf 6715425569931664982032) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 10403020812) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 792716003695263766) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 774702703288090648) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 2097179) (lf 1646665) (lf 1646665)) (node (lf 7449944113) (lf 135253084520516) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745222795) (lf 954857684640227372) (lf 11745222795) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 6715398556030482104350) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 1071984265065775208) (lf 14430150867) (lf 14430150867)) (node (lf 17181884654) (lf 140749300236336) (lf 17181884654) (lf 17181884654))) (node (node (lf 99516339626117) (lf 954873077803057187) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 135249326424076) (lf 1728667) (lf 1728667)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 116557896908816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 698140415144149006) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 1153049058022850582) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 954846689523949592) (lf 1138699) (lf 1138699)) (node (lf 127555161325704) (lf 8264852999531353325596) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729259970569) (lf 891803996086911014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108019665060905138) (lf 15570108504) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 44533509398537) (lf 13087653934) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 109961766567966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 96766150443016) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 1062977062656868408) (lf 3293443) (lf 3293443))) (node (node (lf 47830836371463) (lf 1008922875703066708) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 109963242962996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 127552879132686) (lf 6376054815) (lf 6376054815)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 792718756500865044) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257865) (lf 114360350015526) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 1008895937198424092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 936859236700815496) (lf 140749300785200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1684411689229664310) (lf 1153018272636338212) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 936845489248256136) (lf 1008905283517022260) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460911) (lf 98967589650476) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 8707655911099364409352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 8707800060372300988486) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532423) (lf 6420169578360718196752) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937331224) (lf 8265105215404137693238) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 827427) (lf 90169885884436) (lf 827427) (lf 827427)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 7895990173451506008088) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 11007123492) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906717868) (lf 13153894456) (lf 15906717868) (lf 15906717868))) (node (node (lf 25840603766799) (lf 954852741804097566) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 7896107269240841109532) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855844004038) (lf 108862053744710) (lf 130855844004038) (lf 130855844004038)) (node (lf 17249001705) (lf 936845484885475376) (lf 17249001705) (lf 17249001705))) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 53332287332377) (lf 8560226073697495678984) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 140753058463832) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 6420241635954756255760) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 936830092259754004) (lf 1925315) (lf 1925315)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1269899) (lf 8264952072126085890064) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 85221546852364) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 891795194289520662) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778631) (lf 819744752580083736) (lf 10268778631) (lf 10268778631)) (node (lf 11879637129) (lf 123155503644696) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 90170355810340) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315529777) (lf 127556637229126) (lf 7315529777) (lf 7315529777))) (node (node (lf 11745353871) (lf 1008900880973979692) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 8264925058224903012382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 1099009161364930670) (lf 14430134419) (lf 14430134419)) (node (lf 16510730430) (lf 1153051258790969392) (lf 16510730430) (lf 16510730430))) (node (node (lf 7822122132367603810436) (lf 14227767331) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 116559910174766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321749) (lf 82472901722126) (lf 6510321749) (lf 6510321749)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3228021) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 792718756098211854) (lf 1564831) (lf 1564831)) (node (lf 16040927463) (lf 11006312484) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 7181033515) (lf 7084324429206577840156) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 1062940781927301158) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564533) (lf 2097240) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724190736521) (lf 1008913530592428078) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 123155906297886) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269653364884) (lf 114358336749576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 87421443301523) (lf 5829855753602429288464) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 17181032462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 936833944576983060) (lf 581699) (lf 581699)) (node (lf 1908937) (lf 135251071254566) (lf 1908937) (lf 1908937))) (node (node (lf 95118293049483) (lf 783715955963707422) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 7896017197248293535772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1486246156182241290) (lf 10402594872) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2023667) (lf 1062939679261392932) (lf 2023667) (lf 2023667))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 140746615619592) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457297) (lf 140750776631366) (lf 3457297) (lf 3457297))) (node (node (lf 7896026205551489900690) (lf 7379400270195359711248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 116561118134336) (lf 516139) (lf 516139)) (node (lf 942147) (lf 108861583835156) (lf 942147) (lf 942147)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 7379508360984463310872) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 1269816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960495) (lf 15570108472) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961448974183116652550) (lf 783720896249823267) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 123155772080156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855441318030) (lf 1098987171132375110) (lf 130855441318030) (lf 130855441318030)) (node (lf 16510779624) (lf 7674728336952530599984) (lf 16510779624) (lf 16510779624))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 8265105209906579554348) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438467608) (lf 140746615881736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 140753461166168) (lf 3522845) (lf 3522845))) (node (node (lf 10330573011789929414664) (lf 7379472327789397770256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575925) (lf 10402988040) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 114359276273686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p30553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc0904f11817e03b2786cf0f1e221a3c786505b87ca416c42b4fcf84363f3c2cd508983124222327c259052f193c14b448188ca16ac240508b86ba115a3dfc8510f7d42262d7844a849710ec1254235843208d2843c0bf01d5421610f821901d5420e28c86b6907b215441e508184b60b14017506580c6419283fc3ab050d41f63a4872b8e561fac243507b804217fa83cc63d090f117c243507788be01bc24450758f2221064198840a0e70db41fd507187da0fe417c506f84b2192c2ff506d9f4e1d22835c0910f1b1e34834c8550e95419e7d3882aa0cb117c2439063812241863f588530e91417e42e87fd90a21ff282ec68d024213e282dc8650f91216621184448e7f216439f88150b7d41662018446a0af101438347058b421c12236c45d08d94156317845f0909414e3c5905190a61faa827c24f04c9413603980b4a0970abc15b828b016941262058706a08f117430384af08d941163ab878e8d631ac42cd5043870a18240208266a083181c2598654a07f0b0c0618120a07b40f409a81271b6540f66c2812f1b1d40be0af819e849b072412640f3887e1c72077c0ef002a03ca7d6c4371f591f1e3e385be9fd7085421481ab047d395621986df1b771c8c38d4db9884640c26d7c4050b4216cc6d4c5c10f8f11243b9c81b103a1f6a124c21b04911da6219871c8e5f155c3a0878488b3084c2df85290449069e27086830e3a0fc433341a18342005c0d3445788b20f9c22b472d80ae11ea315c0110e5e1cb21dec6df0e350c8e1a98fdc864321443b94089887a1c7a043c61b08f1002602f806100c601740918089010e04c46dc83211b6237f47338e5506460ef431580088e6b1824132400985423a7c00480010532390439a8e78877b016c1508e9f04b2002400082971cf20a641df8e411d4a182431783bc864304cc02f805d064237fc2758d9e864304cc031805d06421da46d990051d5d1da6190805d09d613a46dd43219b7204c409980870112048c030805d001200041908e691b66395c19182a11d560a643168e7b1c861cd630483bd8caa20b4417872f0e6a1e343e3826507ae0b3c22083648643018402e902f064236a415084eb1b6d0c86030805d064236a433e805b1ffa0efc1de871e864340bc044806100ba36a419183210ca219f4233805b0ed212542af871e8ed313047f58dae8e3310e438c47398e721da229ac3c50aca0db428b81a48a6314c429a859aa0770dd41fd50398d9a1bfa81bc467098e190c24a503586da0f0a818c4050891405e80f87c4900b214c415457d8e6a20142be500190661f1a6dccdb9074a04c4044806100c6017402d8009000236c47338e550646096414b85e50bde18ac32282991d3e39043048655105a1cbc3c68265059e0b6433a8ea09b7304cc030805d1b72395c6d4c4eb1b5136e61d281310266017402d8ffd1b7239a41918db29b73016c1d28ffd026204cc030806300ba40c480b900109d613a415083511b7636dc3478db92067188433d5031874a016c7fe808900ba40bc1928323054236ec7f58db6a05f04c4099806300ba4002816c465090140ae232825700b200ba814c5230af9409e3108478a047408c32a5025989e166a811d01f10594086314805908f91f9e40887e6a03f21543c6501d8a4e2a620b0c16107f51e5602a839703451cf639e8794818f087c0634803906620123c0c8030f01406e135802ea03313ac27483348e8f1e242e08747103d402e8058780a02f36bc73283231ca5405614b864b0c9e1c7a809c259052d40460af81da9f1716b47c5500f85860d4419a500d883a08ca805c8651025064e0cc8189005d06160c28193005d40261618334846716bc1195007831600ba802c4ed09ea3a6a801cff50b8140067348dab09d6399a125c21b023e092a7ffc68d0e393ff612c8651052d3fee20a84528fcb1f943abc8490ead3fae3168fea8ecf20cc3b34ff990aa1f8a400c86510013fde3bb88148f57216c3d54ff59f362052401c86510ad1d063a088029fe71f9c40887929fe310547ec4fef8cbe13727f6c65f0e013fae00580010c0e11b432a8fe98fc621544164fe78cc219ca7f2c35708a13f8e3dc885110b93f8616183309fbf1d1443048379f8a19bc42f86a50e871d0c41b4fc5881a3f127eec41508a13f6e12d825d07f53f6616182fe9f6710847d94fd79f76111a7eac7d50eef216c3bb4fd39f7611123d1c72b0f460b027e8c26908320be27e7c16504913f36234846b0b353f2e28a85569f930d3c2244fc78cde0b827e2c5a91f8719bc3854fc186da3efe161841907f53ef610985a904493eee7cd87d49f73106c0c6844a9f6f08d4118841b03453ed6211842117113ece1b483b69f6316a43844faf832a08427d6c21b038e09227d5c62508fd3ea63c58fa790a61e5a3eec7470fb9208639588210bc53e9604f81cb041d1ece41c87b28f5f21943d74fa382be00ba7d0c21b04953e7e28b853e9f3b1a9438588351f37216c42c4f99842a0d3c212844904823e5e3e98f9590ca1e027c9c0c905fd3e4622883e907853e3e20984509f1b106417d4f8b883a08d23a2c7450ef9113610980d3044e04ec3bb885b0eb908ce10c818f0465112e10c823287b311341ec844a9f13084c2d1840304493e1e10a85b5084a08fa2e2c0b30421170e2e285830b853e161e884210895) (ReplayFast.packedGroup 6 0x3fa89cc04d226d1e6e185879a8aff1fc4401857ea1d30ea487451378c3611f23adc75b0e613eae29c8faaa23b01dc4254ed99946166a3b6c76d0021382e70583b11db138361d483ab1c19446639b879ea21b3e5411f510780ce447286fc6330509433e3248494a19b01a442d50cb8c4211f2864c59509f1405621a83c29f8f036c0174fb78e4e115a7d9c5ad083608d2432c7210ba11e6e07f879b0509216e813863d06161fd43d0828490ab44cc2e54853887e3e823b3c7670021214621b8fa08ca3194424a484b8c861252402c8050b9511662d1845890931194886483989564322419c2191f6d1136206844c812f18cc04b482980de437a413c259202920962078fc6903b129c88c481b80ba4472408c06121d9175e03585d6901f1194867480d88be432a405c06f220d1cd61278734844b084c112423b842a08ea120c2150481098e127826284c3093c1304267849e099a113c213044d08a610982288447084c1114809879a3eca121c215048508fe10a823e847b085411e428384a20a0a244c45f09110a1612882848fbf12cc86647898fbe1e223bfc7df0efd1d863ef87608f9720743e547d1903a206a399c7d10e651cee3e8873a8ea31f443a847b590221ed239bc8110e6d1fce40887f28ebf20e43af47b990a21ee23dbc85b0f6d1e9642d87a48f9b21943e6415d90ca05723ddc8650f751d8e41987628ff320cc42544df9092137a3aac8550ea91ca642987288bc720a42f147f7904e178a3e7c8250bc51636407858c8f9b20242c647cb901a16323dbc80b0b19137e3fb84de8f6b1fe426f43e58f9e0f923d3c7cd07c91e963e583e486d71edc1b547638f6a0daa160c7a505811cce3d382c082bb1d8c0ae40118e660042398c73100211ca639480108e6f1cdc008473b8e760042880c5f50ce543de10c9100a1df01a487b50a580de43ba1e4c467079141fe254907ea0f3095c85242658c1e0992813c06f20f1093610d824c8e5b11943964323885e0c8a7d8c465204d021e23280869f1708647c54169843a05a2166c25b059908be10c822e846308641184237843208da13cc25704f111ee232847a892b119c24a437984ba0de2123c21b048d091610d82448c9b10447d8447d88ca11f223cc46508f1157e326855e9ffb020c7fe502188ca408286cc3f507e20f0a242c63108be43642425135837e00ba7f4c101005d0c0e2598fe8850f18cc1289131050d0bf617e83eb060544ce2c884faa19b010c86648058b2213e23cbc6310f2e201485450418c4243f27e0c4351f811df63be83e5103a1f3a3f5c37b03451e863e887a08f2f094422f87970fd60a1c24483a50a8e07827f4c04320823fa48664097812e44c683386548e57181c318872a8ff7216c3fd50cd88ba181c866512f9faa110a88fc45f223d428e29b90a288df1174237512d84a20a1a895c325052d44a6318907c877f0494048429780fe09641df8296a24f18c42435125806a07dc04951238ca60ada890c117005d447e2a58488a1ab094486a511d8c6643b288dc0c10b35446630290a8a22f198433851158d1a0222889c6dd01254446836808c8abf119c040855f0929443e42588330f3a025a886c05708f91d6642987588f9321943e483e4a1db0944876510b88360fea86fc54b21bd1dbe3e8876ea213185c7f350df88be18f486f9107875243ba882c0490169440e32f80b4a1d301bc87490ee8a8b1bbc1e345418a82163c2a250e9a1d21e8223fc46508fd437e86f84888fdf03fc3ad87eea20316bc118476b90a61daa2ebc5d70ba60ea414350ff8b2a158287ec46500a611f287dc06321d743ac049409784a2025a86fd0df0fe543e6233861700a6130c23e50f78c6a121a87ac1cf041d43ce36f85fea0ff018c873484590a62112001c0030379025e31d907e812b02540008096a0d318f483247e38eee1e0a36ed0690fc51b6636e85d90db143c601c90d2a1df094431e8286a1db0c2c14250eb8ea243a63e887f520f1439e22f86390a921222872c43f0491438e418865485df0bbc17283faa1c33fe43f650df90221e7a86ec2f101d9436e3018654a1b3195486bd051105543561868284a1a71174308852508dd434628b8564a19f1abc31285fea19b149c2374fab88ca3eaa860c3b12181432e31c85530911432685480631062431e049874f90221d3a1e4c64d00ee12521e3c3c707de0f22862c047027e3c42821c24f2085430612890c08f371e6c3adc8490eb5430e00b801303b54306319806b050d1db6419876ca17f143c2e543a38dce1ba40ef439f87460fa41cf50bd8916158285dc1c90ac942e60c785af0a7d208e2f186d5104621544234fff887a3ffa85bc405081e2d520f1c1e31bb607dc73e41e383ea07ec6f141df83c6007c0ef47198dd21c6285ac82b10a6211436b4d479da639341c58dec9a6b34ac6a3838b1a6942ce21285b50f8d42c68588de31cfa07ac70050b1a162376c0f98dd2a16307e40f68dfaa15f057c0ce467b8b56172a33bc67b0bce19da856c85f0f5b20e43d650ab89fa13dc0628120a15318c432a50a785760c72852c62904f1428e299859aa14314242d0909ca13f0454017509d8cde3e7284dc435078142660af81dca12f1c9c2e85095879a2a52849c6211fcd4246319806f0e571954395882a84cb093c01e82d904c9423e0cd839ca11b)) (q (ReplayFast.packedGroup 6 0x24540174c0b87da0fe417f821d043e302c0178257195230ac169891098170fb41fc82ff258e30ac60592cb1951302e65f846719f618f42328ceb007e313468a82a9181604c424f9064989b32fc2338cfb00de18f42328ceb093a4b3c62687f3090d3136037863d043e086c3cf9107050a1a8462683051a124b460a38120a59f194c15a52c7843a087c12c802f08ca119c9638c2b19d633ec01f92cb19520a6c14e8c0b1a2a04c425b92cd8c624192965c2d312294b260318090a58f4b1c16a8914a58f4b1c16b8914a58f306414e869d18514b1661686971839240e10e821f1206240401752c385aa3062960c09323c6018c60884eb18454afe14482b4a57b065410652bb88420ecc22392b98f7e1f5a95bc25b04b20cba95ac5af018a166a959c5a31fc5075e0e981d7005d4ac61cb8278a55f0b2419a52ad886e076412452ab8b464a62954c437038e0912953c1c9048d4a960e48248a54710dc0ea8244a543168c94c8ff70b7d4a7e2d192991fee17023b0c761103d4a762ca8564a5370904171d00b0b7d0b7e17183db05bd4a6620680d3044d417e2d286c10e1a417c94a529786b2055a94ac5150ada14ba949c6e908721c6a948c18d073d4a06200833d250109e63138278a51f0a2c156528d851a0ab2945c68d06654a2621e83378dce1c6a199c33707e20cca943c1c30ac94a160c790f6a4d3106c93452838dce4452940c2bb05c149fe14483c6a45f48bc385526f8de249ba93ec18f0a7949ee30e8278a4f31c8493bc43d0e3949d62d68fb8a4e70d640a183349fcb10bc7f252718e4e114a928d25110b949be0e783c4a4db138c063526b885e0d6c2285269831a08ba909c16b2425496e217925aa4cf16b485f51c38576470a932c41308a51ea63e487a905b9498e3918ffea4c31c8c22b525f87d60f9c1f4828906621c3c1e1525d882e114a92dc35b1f1d496615d834105c1495e39085cca4ab1b041c7525384f2189c37f5007815a083c0a8821102be01e40819006a4a31ff4297523b89c648ea927c7370fed493635c864ca49710b4228524982220cba923c40b0d821c22922c26906de0e6291fc0e3247d490e161835502221a3421e8334a48309a41cc523f81ba00ba91ec721242148ee08280c6a4730d7c91bc269055948d60568210a4670db41ce52319f761c22917c7cb10c148b6222922b9f761c2a914c5ad0b990e3e205838f0e11489e3df8784a44b189423e5221883a4882911c3730a37146c0b447ff8efe1ffa910c5ad23e5487e10782970569487620885a90cd21c2a90dc18d07394866134839aa42f145c2b15215892217fa909c6b90739484628785d0a41f06541ce520d8b5642fa905c07b005d48262d687270b9916ee43087d10b751156219872308a9481e0409010a40b42b416e51f9887647e27f1c17304490e3e7f1838ea4070fd417d52018336112a8ffc72723ed47f61c087c8a3f70da43e4422982fa08a28fcc10d1f4147de2d585cca3eb0d8c22b47718ee207f28f9c0e504691dc63bb8770a3e30be48f7c2c70ce147b6144832ea3d716b411a51e9885a114a830c75f0f0d122603084a90c7a024c8308488a3cf18548c1511d899644728f2d199070e405a8f1c05d025602328f0c1f523021e3404a51df808a46647f990d2a3bb186c4244fa380f23e8a8edc1370129476631e8284a3af460c098906aa3ab1d3c04a516180f645828e6c609006e1d2c3a4901f1f4e1cd413390df080e0aec8e651d3806e04c483591b2a3a307ec8e7c093001202528e6c63300c2437c89683690f4f109c18e87b30f4d444e88990d2a27714ac89d51cb8c6619528e4c0b90506471e07e91c5836218aa8e1c7c90f520b828e0c035096a45c28dfc7c910ae1c1a8dec38504c146ae31491aaa3771e3413347eb8c2a1faa8dcc15701dd1d363a6900107a946de029847aa36b04ac83251b38c12460a8d8c62900b240b28d7c03320c90b3633282cca35b00e404943bf806601741df51ab80b211fa871c74f21c546a626090fca34f18548b851a58c2a413c1678f10a347186c26690fc9f57015c7d551a18c26460a8cfc61b23154676278859aa1ab18dc86a519b8c6e20428ccc3872331463631b8033024a46328ccc61304cd465e30a846ca32b0db41e2519384ce405e80b83d4a2df149c8b751918c6e0a128c7c63700c204b48c6c315012241b4142518b898611f28c4c05d21de418404751878e521d4c06c518580ce45ea8c1c03d05a6413a8c0c04322ff0e14133517d80d60ea4896517b8172049c3cd5165a2ca20b28bcc4191fb145de0e18168a2eb145c2cd5173808a18548b883850fd21cf413351718a4e11ba8b7c615209e3fcc237516d946a272c0d689eea2d70fc417f476d8eda06f22bed11f0a9615f43f851698c66459e82186092045459680f8266a28318cc8a047eb808a11bc13385230fd5458e0309124a2c30cb432590129fd3057c7f49098a23f01b488f515f8b7e45763db88148fdf01a4877830f0fdd456e1b68398a2b30dd48415157859617fa8aac59909f1454e30b9116a2a314e4816514f8bde19c28a6c43308a9452e21884548fcb183405c803f05ae03643f2846ca29310e41fd457fa1ce15242bf51478eee3e228a2c7cd0ee9450e8289026a283181c32a480f8cc2203a89fc6050ca944f601f9046a2771844237475b8eb6) (ReplayFast.packedGroup 6 0x5b206bc0d718f60c0c315c6971a2105c602e8c4882db1a5c67e40d78d5e31ec607912302da04c4019821f043a40ac003862304ae08643308c0117fa117430384ed09d2311405c805d077e1d2c7fc875508de148c33a82cf04d609a406b802f034a31740b8817d10ce18aa600c6af18f6303c891816d026230320b6c21f043a40ac63d8c2117f630b401c84e918464b340b68c0098271a846124c0fa246001c311911718f61a8434b8d0a981b00cc9664c01825604c46084bfb8d2e31ea5fcc59909ed1abe63d86af0d2e30323f7c0b9024e1fba357c6af180a31ec5fc86a118112fe62748c0709da1cac0348bfa8d5f2fe463d821d043e3002181cc7b043a087c18186af17f23014600d02b180246cc34b901f181a20b410f821d2056300430490a919851abe3578c8097fb13a467146af98f6001c1fc821d07da086410f902b05f21abc60c8609006e303c4168831203e1d3c1338bfd06f6079c0f881f7182a304c02b90ae981f087c10e902b1832182434b90a90d4230b461184e918491abe31086af043e087481586210d2e3f9c6554bfda5822ff2357d1b323a61a5c3c980630e9e1a8433a86af0cc233f25fec095239e04dc612430398f6001c1818c7e8d5f1abc6128d0b077e13d462346af89d213ac61683bf189d0c0e303821d04321abc32a8303105a20c47fc901f0e9e34345fc8bfd007e479c23790d31802148c6078055072e0692357c62d0c621abc3a58d011a1a330e60386a119851abe7fc86ae9a1b00e40fd8095239e04dc9608c249a033034616803923a11abe31986310c5e18b435092cf0d5e30346038cc389d23022357d0f11a021abc68f84e91a191abe30f86af222e3482357c61f0d5e1bcc6918cc31a0719848374d019a024b2c68152cf88ce301c6808d0321e24b2e3798cfea593095c12c82ae9a2b119423384d89a13181c3048cc500b23272631c62f0ca9313600385eb185f17dc3384c0b8c2e19c25acc06310b707ec04947e98c2e19ca3f2c3870756250239ec73d0bc51e3e3c6808c800f001c63d424f826a2802003cc8f0fd20fb41fc82ff10b6001c3c780ab0b2e164c02680490a7a093c16b8b5916e22ddc6058c610fca12b462e84e918bd302e2938c8896b3013464047e589362dc23c7c7e910b6001c1f683f905fe093c3c782d709da2fec093815114011e3e16b83ed07f20bfc604813516b1150e0528a01026a3212127cbf9009a012c0248c0b0d3a30a412786f91865093e6098c1918420fb42c983f70b2e30bc1d085431a29001e42d8007049e308c2748d08849f001c42d87e90f1e304412784a9184d093e018812b00c602443a58ff9203e1f9460c860f049d1f9610e821f205601546108c130c1a4704613478f806205b434e8c2909da30942528063012241943a585d30c7a407c60d829d049f302c8278c1882db04dc2768c24800f216c3f48007189a4b240b6869d09da312a0b6c06308be04c416b803101721a743f28ce900b2015c6538c63049e09943c5878f0f261ca43ab874f01ae05b404647e58262127c3f252c989d21a7467c4d13897a13d467c4c4d82620b5c04283ed07f20bfc5acc1591401001e16b885b0fd200c41f683f905fe0fdc626825f0c1e344c964800700c6475c24f84a519ca343402b83a118be0e2c5ab40079a2604c416b808500620fb41fc82ff000e28040aa84f516b1001e30791830f1e1d5c09882d723ae001c06c52c9989a183c8c187930e9e216c3f4803109d24b248eb83bf00c613b462252c99a26183c8c187930e9e04c40188b5900c6127c254808d19ce015c63081f519bd2d661f682d707f20bfc67f825f07da164c1fb859719ee12d467180570742317429f838b0a522d62689c60f23061e4c3a7878f0eae04c416b803101b2001c05c91d7011a1be468984a903f6336c27a8c40a58f4b1c67a84bb19ed4b1e25284a91a09313616b87e907da0fe417f821d043e3134963902b00aa09bc10c8ac316ae164c2cb92c902fa14f45bb52c998b6197c5b884b518c14b1e04282ac9a3b11b436e8090989b347442d813105ae1fa4018829d259230ec05c92c718994b26276869f1c8531360188c4d23c54b1e3a5875501b14b0e65886f91959347614e8c9e9a2b14ac1c58b5899a313ac6854cbf8b6a4a6a626c1fb194930ae03090d4922b087c10d92d090b71a4c64847e9843a087c42d891504ae1fa401792d3189a0b5c6154c4d87f20fcc68e8c4d066232fc1868936989b0a7434b8d14922b0fb41fc82ff122a302c6264ca998621bd46174c2b8d2630b2605cc0b258630aa605c2d305ae32a2601cc03061e0c2c6604c038b32164c2cb8c3d061a409248ac3ed07f20bfc66889151839216e1f683f905fe216c6688c1d0fd2245664e82d918991fa660e8cd107da0fe417f821d0432087c12b902b005e3314233860d007e331c48a88d101a62204605899508da02c43f48c030ea24b22605c49d093e33341548c0290b70fb41fc82ff043a087c9638c0b25964b5412b902b005e119c9678c1b18223084611806710b6127424f8c2905522fe296ac3f307da0fe417f92c725960cbc60592cf25a94b5e65a830b18854b5660d8c1118320c2c16a8902a5a70fb41fc82ff18994b2e60583ed07f20bfc96592cf85ae3132965c4ed1a131a7c6124cfba0da0242675c425088d313610e821f1222))) (q (q (ReplayFast.packedGroup 6 0x1d247d392cb1036466c68b4cd589824082498c497204224c4636cce9096a343a07ec00701ae335407e8c6d097a12fc6824c6d9a0e12ec68740fd80fa0204041805b01fa30a46388c4b197a474483540fd80b6020c040807d0d42311c6368c251972305c01980b9061603f260bc3bf182d3356003807d010602046598c3f199a30746358cc9006612f48c783bf19a61d247d390c119aa1c3c66b5003a0061c2a633ccb90616311a617cc2f1965200e24684d68fe318842328ca5097e09642cc821d0b26165c10f80571fe600bc76c807f0c62319c0f8854b223e1fc440190292059434e0e7820aa15f04fc0a28006a0ff087410f85f70bf200ba36ec6dd224941ae01983bf017203f607e8748a0c70c2c0f783a923c641b4141502b893e121a7f9c21d043e0964041802e9a27185402281b1a0d6413a07ec2510eb23e9c142828301fa176c0d887289a1b0c2c5074c7f894a344a626ccc91a16435465c4c218b5210443854c019f2e111a4bbcccd0956331a498c4b7097e339a43cc7ad0fb11d9e2b981ad18dd1abe3b3817e8a87204c2de44c98dce1582244c4a91051093e0f8854b0911035e0038c7b182e049c0988c3900e22ffa003c00701ae093c2a184d318f6305c357812709da30e2003c0d70a8602c40558c7b07f208741f6821f000e00bc12b82f920c621ba003c24f01ae150c264800717f202cc05884d3092e31ec4358c171902322c641860712620fb41f9829b18f2114463f806f10f20f44143493198ee320448ac0450c2a3fcc8f346af8d5e322a2a1c00707da0fe406b8543009640aa3f3c9150fce12742598cf6922b338c67484a719cd1f9e3f38cf88a87087410f85430bd617b40174543800e035c1fc821d07da087c610802f0bee150c1548c008a87087c10e8c21005e17dc0038675182e087c10e8c21005e119c00380d7049e2fe463d859907f20fb41f982f9053624c448a8ce3196a18c4037854317f232d4276917b188524c62338cbd19f218f4037893109da45ec625493188ce16641fc83f30a85245623383f907e625dc1988915180624c424e816c92ef119c1fc83f309da0cbc4bb849d196e3114319918492ef0fb41f98931068a11444bb4c21800e0fe41f682570bf230025fcc621009a133c23e47e78936343a2a1c331122a13fa127c0d70fce09641278c25000e34343308c7b07f208741f6821f05360be46108543005e17ac33a424f81ae1f9c12c92b118f60fe410e83ed04320fdc10f8c4d026a0a8c14d82f920fe119c0178049014a02ac05383991462093c2578bf918b627544e0817313f1093e65382d3049d41fe3508ce9194e33e401f82d30c2a413c24c8ff39fe611b282fc02f08ce13e2626c0d70fce31ec1518c4c9a1b31ec82f8d0d18521a5c6164d0d98f6035c3f3905f053642bc1f683f905f2166427b813505360964958821d043e119c01780a5015628c4686824f095e41fa857cd0b0d2e341a686cd0d19d941fe1698ca6a0bf035c15187e6984330941698e4297f3434c610490382ee417a3f3c0d718f60fe41f683f3043e086c85782f90fce41fc5fc83310242048c4819063a39e305a481d2c112052fe63f38c7b190a2fe48789062a27b16642c9859718460b4c76c507f8fce2fe46428c7b227a43c483f8c7aa27b418c89e92cb997a1a5c660513d861a1a8468b507f98f20c34648506389ea1a8467c47e787da0fe485782f9190a31ec003906320fe300c8848c9b23a246cc3c987e7212644f496b51d198960c2c65e4c9b99360c2c61d507f87f20fb485782f9000e41fc33cc5ed0cf1444664d9107194d41fe6428c7b20c604d41f983f9065e2fe41f690af05f2035c003821d043e4ac48e8907f005e444496082d3194212bc65352c1814a27da888c59922214ac610e821f08ca013401751d1990a31ec831813517f2035c10e821f20fe4ac40175111a21213ea831c3f907da42bc17c8c8518f6001c2cc84fb221231363508c2897f3313424183ed07f242bc17c8c8501ae31ec003906317f243c488891d10946126467451d1826a4744958c0ab014a28c28e8c135043a087c8e8802ea22304d410e821f009a00bc88891d1a3a24ac416980b110dd4ac63508ca6a3a324348e7c2d318ed444625184a11a1d43c6003866107da0fe485782f90fd1418e24185990d42418c61446798bf219e2869c2d3194142be06b8007043e087412b804b005e17dc3118670a0ff119c641506f89062fe23c7c78f2379418e88484f6a08b411467384b11a09411625a84bb19c940ae17c86769a4733640fd8ce69a430e1453f4d1f812241b486a4d0d8d32339260cc0612222435206bc0d71832322a617cc1b198232dc3f78c3c9833087c10e83ed07f2306417c8257000e185c1358c2f005d32a66108c23184e43c48738ca89a0300cc01c8c2099ff33fc1a2834113f933fe4fb834b1415314667f8d1f21de3142678c63520c9330e60f8cdb19b2327c031861523ad32be6188cf123ce32ba3cdc0670f35306633b8006981f411406c4c0d981a12a424f8ce6981b338c25a8cf6981300dc0198c18980f0154958475580c6418c83f40d7800e0fe410e83ed043e035c3aa8c0f180a40ac17c9092980b13a460284b709562ff2602cc07093a3012600c2f90cf1219e43384b7097a3392433cc09095e30123aacc7b0d5f1a5c6484303a59a) (ReplayFast.packedGroup 6 0x4c0038053009e05b40b883030fde03bc1678051006232246298c7722de32023f7c599028613da181c013000e014c6064171991e454c07e416d810a05b413d817082db03f4009800700a2013c02983f907da0fcc2c983f70b2e05b463c8303098e40dc27590191ffa1bbc1cc85650a7a073c3f887ef194233646918d208fe3004c003804f18a51fbe18787ef02563122187c1f720390c0e0b68013000e01440278053061e04dc181430f81fa004c003805102da014c018830f0fde07dc04a874b1ff2407c3f88cd9234e327a3f8c013000e014c02880310fe2328489d92c28fe319d48cc8cef0df233ca3f7cce7194a337c3a6c61523c119d630a9180877f0efc4e2817513b10efe0be817713790c3e009800702da013c6308c590026001c028804f18aa014c62d861518be00c407e8c8f03f602543a5901f209e0b3c884869918c90c0e6728c5f1c8633748b98d0482e3004c0038051055905b60b684b5197612d407e8013092e212c0038051009e014c1fc83ed07e60fdc82284e909d640647fe86ef07320f146248ca518c2344466f81cf061e0e140fa8a6c82db004c003804f00a6316c65a816d03ee339a0b6c013000e01440298ca1009e316c01883f907e64114275901919b2310c7fe838523c60e943a640fd810a323c07e816d092e410461f8171096e219c602867482e305b407e8c8f092e4104636416d991602140b6846702e200c47f982b482e30c0c0b680fd02e20efc3f7846709063fcc0298bfd19c90efe07e816d02e2119c1df8ff300a6331433ac69719d90efe07e816d060605c464783bf0fe2342c34b8cc8877f331465a867500c23314621812b077e02423f8c62123510efe6628c030fe105c6181816d01fa323c10c821f02e20efc009805b00fa206c274908501e2048c16782f70122344c64e8c9b0fe1206e664881b19710efe0b8830302da0efc3f7c4e9197201843f784e909ea206e623812b19f6206a1dfc171060605b423380fd010a0efc659806117f601441584bfb843a086410f9085005e03c40918257059e344c64e43bf8cea300c1df805d0fe225de09580908fe31d247d390df259519d607a83bf8d2e0efa0b8c30302da05c463d87f1025619d23f8c4f509d233243efc12b188d18ae62b812b186905c607e816d08ce3fcc027830302e2315c62f869709d231920b8c16d08ce3fcc07e80510606021410c81710e963fe480f87df0c5613d42748e430e6a0b3c8dc47ef89d23322315c62b199505c6048809500ba07dc0b884f50ceb2fec1dfc5990b26165c668902486071a8463d416d81fa0214647816d06060efc0188039006e00d460986750a02086410f80f105ee328426d90408ceb323c10c821f12ee03c417b8ca118aa18848168539194a1fc4656911120ce20721dfc219043e0efc33a812301d519d635083bf259a323c10c821f19ea42140a180f1188a0b3c17b805d194602443c68734877f323c33083bf00a2004c16780e30cea407c39a8c768ceb19d43f69127190519d610f821b00c6018402e8cb7188a0cb409043bf80a2013c029821901de048c1df874b0122018c6718c5d1946181c8f08cda877f323c80f83bf18b6328430482670cea0e2c30f8cee877f3fe49668c5d0fbe33da181cc8f0432087c663806306060efc048874b0e9e407c41887ef01e2342485447ef991e0b3c17b873519390efe10c821f077d0c0e0318219043e048c181803101d50c0e0918219043e03ac09187ee82db03f4181812302da331c031908500621fbe318821900a2327407782cf0fdd05b6091821902da018c3188697210a03bc0188051059e32ac3f7c73520a6121a181c0fd0fde30241814c1d859e03c24bbc219043e25dc07580f102860bdc7214c09991e00c401b86971811304e2cc82190b26165c10f82911db1302610c821f052232aa4bbc219043e0a4461d47ef81fa323c10c821f189e0efe0188037193a0a4617b80f081fb001c148807b077e03f49658cb281fb001c148807b077e323c07e87ef12ee302401992c4981318cc003805b01ae02443a48fa721be30241869065198d302631980d720ca33f24bbc00700b6035c6668c29197a345c0198d1e8fdf25dc3f78cd719f11fbe2558c08877f0a442768007052201ec07e80d7077e1fbc67c8c29197a00cc83447ef81fa0a441df80d70fde18c48328033182630723f7c0fd198e1a8467a43bf98fe341c2558cf4852303f4003805b01ae323c14886230fde33e46638c45184602e460483bf0e921d6407f830f182f445c67e4c09892e12dc8108ce28fdf001c02d80d70fde12ac31891af0c6212ac608907d182d203e31e88108fdf323c6668c4b1852335c3f78d17052220363119116852303f4003805b01ae323c604897701221d2c80f829119f2331c89e873519450a4606b8c09191e03f44bb92cd000e0214158829100fe035c02d8c09191e03f44bb80910e9241443a5901f004233346538c29189631c48f391d70fde203467486131a2e346c4078d1892ef41c44bb8cd719f212dc671909302d9335e25584a91a1d334e61d90ef1955313e4bb8cc7199a334c316906481fb001c042808301fa0ac261fcccd096e3312498c63721aa0a1418a8c3e81fb001c03e808300b603f42748cd51262334c6628cb3187e333460e84b7231924c64988cd7189e1a5c6254cd7982e)) (q (ReplayFast.packedGroup 6 0x82a611c41b1845319e0dc85b7047d31960ca854098c316a494c4c5f86da0a241e14c5d9f8a16a47ef929898b70f4474442958bfe1bb414a83c298b319bc7654c5787ea0c0262ac36d18691bb637186ed0bfd314e3d787d298a309a415b4c4f8916159a187c4b5061d313603090629897086495a485b80c2216a5acc4a916b11cae24e872a9893189423c4c098b5e3022496c5b31259311e3028c62988b018c8154c43887249ba481c40b1205310628f9286987f027c9464c3d8a2e49f261dc41b243530de2048fe2986b106490c4c33897e458a618c0412379010e0219170985f014c86e421780ce43b20aec21702b90dae12a836a8ec709543b142c184a60b02399c2530e651e8e12987a289bf118426f47b588c21ed23b3c4110ecd30b60229196985301bc8ec4c278b4a491a612c41d23e5308e2d79200983f3f4c8244c1d882e08ca148c6250521306e2338ff28ca3134489c40838106194260cc05920f1305e2258235017e064a60ac199046d304e20885a90eee3e6c11292130c9930462d2817508220892606c2892135302e73a8e3d1cca1bcc37c861505ee39cc736882d18c530260cd86cd0a7d30161b787ea980703949344bff83563e1a5fec43706da071c5fdc6e9078928d62d985a30b7d284e1b6841924811cbe397823e941b0904830813c93d3106c11946af817200ec35749318b6e06b411f444d869a1132497c10f1f4124b62b58fca925710d48f64867887e1c6a40dc1c7086e0f023f8c3f507d209a417d47eb86620cd405f920a8fbf10643ef47e7883209a43efd20324311d9e2d482268dcb1a2437287168eab10cc5ec464f8efe218c38546358e4218ae37387168b3301ec32744cb8d0617fa237c6e521e50fde30f8d0287e700dc30488388607018486f42f79ff2407c3f5429180ae45420b8c4cb227105b6022861508dd0556039815f040a078202dc3a9050d00c603c81e4800f00c45ff805b000e028603890ae800f323c02d80a10136125c0b8821d0b26087c00381552082172c0b684671fe600bc6428c8107e60fe419784ad1996312465d830b0a0624f20b6c16d19ee33d42568ce282db05b467384a119c905b624d84991a09035e6408c890936320a050c05b02e2166410e821f0136001c0aa80b120be31ec61c83f304b24adc496830b18f1016e0b8805b210a001a02dc0a1191e0fe41f985970522001c06b807700ea01c4039832f0ac6016c17b8303199a331c6358ccb02da152c51a43038522001c06b83f300ea0fe4038832f05ee016c03b859700e6158c647821b23a205b4181809f22d90c0e634830b186d05b63f38bf902da128c25c8cf685ef01dc2cb80730ac6086c5068a1313d2027c3b389c280b70a440038c8f0c5601dc02d4291a10a05c60098047000d05b66338cc882ab052c84240fd808a1854827405b8b3201c427f4031991e03f4018815500b630340b692c680b703f4647859902e2001c03e830309f6119c0188ff3191e03f40aa816d00b632d425a8cba80b703f463d8155006205c406b8007010201f4647830302da18d4148805b05ee12d46768d2318310bde637906319bd0a4662184b5189105c6647846700623fcc0428219043e03c417b82ac82ab31ec0188c8f01fa0fe410e821907e6087c0aa816d0c6a05c42338ff3098e13ac19784e9180624b4017805b01020a4484280f102460b3c17b87f085230fcc1fc832f180624ac49783f701ae02443a587491f4e1d641488931183630f4634875507822e22148c5990b26165c6168cc1204a4724639415582aa05c60b88c8282ab00c40aa907f01fa302c647415582aa03f464790f908ce00c47f98c7b0432087c02d807d06060a443ef43038042190c233861706051f7e3ef881b0d323394626803919f5206e10c821f195633b460e8d1282ab055463d8171000e035c02d8c8f01fa185c611803301221d247d3915500f632dc86a8c1682ab00c463d800701ae016c0118c8f01fa185c04283f907e63fcc040807d23160cbc0aa8d0101221d2c40d8c1b182a30448318c1e90370fdc1f983c10436206c65a8c69187a117405c887b13e24714511481b90ce206c6868c3690cf3434620481b87e60fdc1d483c114450c0e330830282e331ec01880fd191e018c0b880330c6a206c06b8c25184e307c0fd80950e9241448738c310d3230b43878c32903705c401b8c77191e00c410c821f052118d601b80390432087c0b68d01052232820b8c063006203f46478219043e18d40b8881b02da42140a180f102460b3c17b80910e9241446698d13188643bc676481b82e241ba3efc1370fbd1fc66408d1318ed1fbe011907a8eab02e48e34635800e03f4647862b20de323c07e80070c56018c06b80910e923e9c63d803102da18d43f7806301221d24828829d19a61d2c80f8ff90906330c8cc8c510dea32a465791e70eaa339a3f7c483185e300c8ec463580c6035c04887491f4e001c03d8c9121aa31e2315c0210046185c330863f060717fc1f983f70b2e1b7c38d86f90d6d05b626690ca806331ec009800700a2013c029803102da05c418187ef0fe2018c31a862b03ea219c049881b0e924144669486799da310c09591888c57004c003804f006231943158cf08c6b338462086352369206e33a81f5218e1e4a3f8cce318ba328c6228cdb0c2a04ac8f047ef8432) (q (ReplayFast.packedGroup 6 0x337a46bc8d7203232e41a7840508921f547cd87ab11ae0b9c46d841b031a2dec337870b0b3a160c11b8f990192496458f48db99720d3c20284490faa1ddc3e98f9502460d9481f8d1b1cc608ec66f83ad20921b9c73948d799720b9c1a7840508921f547cd88d71846343246bccb9069e101422487d50eee10fc10d82e719be235c656816b030606447d08fbd11b640f266fcb5318ba2b5a656c40519720d3c22487d51f360b9c66f839f04be1eac5bd88d98cde0aec16e42e7869e23641b6843917fa345c2f38419080a11243ea8f9b1826333410c818d18760fec1cc86b905ce32b268bc34f17fa0db462185e70832101422487d30faa3e547cd8c13205230ec80e8d16a05340a456b48d9a0d6236480ccb3f01ee2e8a666cab701ee2b5a46cd06b19720d3c20284490fa61f547ca8f9b11b2407438486b904d24a4246cccb9069e101422487d90ebe1f543bb87d31f2a41ac091837b015623645ce8b1f15ae141c11d8fbd027a320e0d4816b010a081a46cccb9069e101422487d50eee3e6c83587d31f2a406438486b9199a19f4385860b0f5e320c629831d04a20afc831816b032a3ef45808ab715ce236435d823b1a4209fc41183a91d0d333665c834f080a11243ea8f9b0fa63e5480c87090d72333438f86e719062e9c3e78b1e999b0fbc6664c838faa1ddc3e98f95080a1b9c8148c831f7941ae20c821b087e3f6c8358fa1049249a408d8115037e039c837c9b1005d41ae1a7843f0832086c7ed8cb9080a418c0b5818303223e8481e88db20cf34447de506399720d3c20284490faa3e6c2028cdf1a15314e211831f18a636e2830c43f01ea3e8282fc2770d960e7a824c7d30faa3e543bb9048a0a71ba46505049a07e40a4690904598c22dfa81fcb1518c22ada68dcd1b16c940f608d909ea06f0e7c3f886b90cd21c1a815c1a708dd40a655b8d211605409628b90b8a03b160c1208b3ea033160c2d48241156d40262d4870a9fe702ac5f14fe3885609027e7c5a51f973e6c3854fc3823a448276cc21d06de3efa68fc5a90822347c1124d23843610fc7df836f01e632843798275201e33d608c8cf484eb09d40c8839e9a4303dc21587ce9a3f3f7c3264d1b98c22b9a68cd08d00263c4268bc6b90e1134560c38197005d344e7cb823a9a233f542244d059f2e1122681c41b211d33ce7cb8240904f06e46fd4719816606a410645e78846109458f439388320fd41c982f8815734145e080ab0bce1c6437b882706ca33cc059921e99e7179c41383650e321ba46884827880a0d3c38c86e91972112437986f70fa63e54134839f104e02cc1598297041d209e3738d030e221ba437b86e7104e33cc1594827852e209c03d824699cb209c03d8fa08e330d3c2028719197211243ea8f9b0e3e0fbc6668ce5193133362028cb908921f547cd8ccd186934461a78ca31cc51c6621c871e8bcf0d3c2028719197211243ea8f9b0cbe333438140ab9a0a2f042f3870f0156311e32d893f8d961bfa055cbc11a0a179c389870f01560d3c7f3893f0cbe101465c84490faa3e6c67286fe927f0d941a78497074a0db41e182590c96197c49f8c469a1f101468688630fba36e45d14c479ce239cc73686ab0c5e42d46234d0d96f632745f9493f880a1b1c67288630fba36e45a9893f0cde31742ff8c8f15ae199488540ab8e261c3c1a780ab0cbe10141a78cb908921f547cd8d098dfe333635c86cd1817333438440ab88320db41e283c300fe09a461a865f07321b3436383f71a2a0a7c10280aa87ef192c12c83f70bfe0b1c1fd8301009e41fa055c15f0cbe125c15b80ab033e08641fd908108ca302a64cc65f0dfd320e0b58d0a8bcf32642f585ed0bce1b2c6414ca3953e0f445e94c9999320d3c6514c998cbe1c0c36387010e2a32646844d0b84d20e7a684c64708323f6c20286b90d0617fc1a7893f1f9a36e42ce92309a0f3b3c762868f1d95332e5b28b7f19962c52682c68d069e101466c91150dd2092c66384490fa63e5459f8bf518ce2f4a681cb3f17ea24c454f4d018b3a3f3267ec4e10cee199a67dc3f507d60fe46644cf9954606e452e4cf787ea0fac1cd4cf5822600ba164c5ed0bd60fd41f582c9073a0e6c02a8183005d33ce0aa824899df09247e781e099db2a2c5eb81ad1659339635c86cd19c933a61b886b699cb1c1c384866f0b4a2df2671cb6507a229aa46bc91d1fb6317420d88d699c319bc5bd4cdf8d721b34384864d0b4a2c0266ec5a915fd336e21e811f201d3366373808899af13843334cd386de00ba37dc6cb0df5334620c8fbf1fb60dc42ff4ccd8b4a2fca327c40f0b52193c6304ccb837208fa661c44b198608d2664cfdb22ae0fea663c42508422cb2662c34306922d4a65cc4231971330e02780ec99833f541ec4cbda07a363473481291b5532ee81f908d1fa132e62108b90996f04cc6c64cb5887a4022659c0bf1fa132be1b883fa995b1c242ce82368743315c1d04cab87f63f6c16385fe995330047f54ca79f2e110a652c02503c1328e1b28e74994310fc38f4c9f8cde39ba64ec5a51f85326e0cd823699231a2c2ff4c8b868636e260bc5af182d320e38186fd0cb611ba63fc6e9222931e62108fd698ef1f742234c738c9a31c60b586b90a8131b67d4912c8f9f16dc12046d78dae1fe43e74c6b81ee06ac11d4c698352) (ReplayFast.packedGroup 6 0xabc15b8075202546361a1833f16dd45e68bc8afea3171974159518984fe09f4927518180f2076a8bdc72305c945e68bc915503fa2dea8bcc1fd19bd45c6219916f8e4649928b6cfbb0891458e7dd864ca2a30cfc15d80d322a1455e0458b74a2ab034c15d834722a9342621587af1a120c728aacc6122a31dec3d68824a0fb41f45b2477d884e084c3be428f8c7e0a3a89ecfd5088d44ee2888eb48e5f16dc397513985860d4417d50c18b4e430289ac1c5048d442e2d38403218305d4112471d84be1c72229c43108a5334606f80c683fb07f42198cd0a09740f41234dc388223ef26d0cdc3075a368281fc51d0dc21b1c67441fd83fa334219cc68d067136de73083ab1d110c8e27a856683fb0c8c0fe4ce586da0f0265dc24900f23e82659c419032e039c117498f8b2213fa30fc07303b5114630f82fc851f190438f428d891613da0fec1fd19ca1064659903f051a11445cb898b131e048c6db8b35197603dc61c828e9b6f10640fe84511316263c10d828e996709a481f841908a22e5c65982b70c8a404c03d807f048a2cd407b83471b5532ce20c8451179609a481f8b971316263c09180751b6e2a546598b35197603dc0d58d9f21f2076a659c249209609a420c90f9194632cc7d0504b84d210640248047221532ce0eb9081196536de81f807505463ff420c8451172e048c05380b317ba412c59a8cbb01ee36c46db84a71b6940fe20c8451207e2e5a83dc0470169412e4c5898f1a9d40fe13482af0246197c5ee83470a0e1444734471d82d60e62372c0150241132e37284cb0e391dc620887711f793efe283813c9abb05ac1064d4f849243047d04c3b86da30ea684c67d0e3933961ae8cd183fa2f8a651c07303c1302e2198452980b09dc3ef428f86da30d420c8cad0d8e345c2ff86ed051e0f0a0fec44103f90fde21e8cd085cb1ba443341ff8a521c220fec12305ce0dec05581fd05860fdc10c841904d20d4417d8fd101ce412c30b86710bee17e43308c05087a3efa0fec3f708320b9c1bd8123015609a40fe836d186a0e640b5819b069e1014605885d10c60c843ee8c8b089229e45ce8ba5083e022c2bc86e920f607fa0fec2e719460d3c7318cb9069e101422187d706421f547cd87d30f763e5409182e706f602ac1fb8a9f03fa022c5f741fd84d20b9454f8bd303fa3392172c41905ca33dc64d8c0b8d72302a672c123207e14442838e7a83fb086420c843f19ca0fec1348d090556357c6a786f90dee0e7c6ae816b076207f2684c3671a121b4437383b7035e2fd2892c0e705f1448637781d9078944460d583b6a2173f441fa8398993716bc64d5049a192158a81fcbcd173a31ac59c43f7869e0fda4b9c42107a2111a1f1c1ab1bf10c5e3dd87af1f42092407a81a9062e0f8c1d943f787ee10f44b9836d20921ba40448325078525ce1fb82e70496331c87987d512e6418c1a88e6292e710144b94af9887e33921fbc41905ce2be4134903f06da1ba421c8cad186a0e641e283c30d9a1b1c0af807f033e006c1fb871ea07f179c17390f30fa61f547ca8405207e293c56b8ae718d62ada57cc26904360b9c20c843f04923f6c87c8af906da1ba41fd8cad186a0e6465083c3058e1b34363864b0bfe006c0cf4af9883209a4173843f049243e47d08079197243cc0f086e715f143e61b7815f07312be621f824903523e8457c8ca0a1e70f64224840320c52be617387d515f2418c201903ea0c7293c1e88ae695f31f5c19087d502460b9c1bd8405015640fc27a9063149e2be473c816b040212a40fe50f1880a1c22877c6f10e3d43b694c8b7aa1bf06a462750dd8392082a863c6cd032a0e7a62bc41918ae0e62668c68b0d0a3342860c1bf207942d63658271073d332e5bf85b719950b2e1658cd682771a4409d50af89c21a0c333509f90f24a0284dc48b09ad31f663e87a4a11f16dc7cc507f81a6363233fc2bf0cfe0c72822cb9d01ee2ce21b8c07100f20822173c37106da0b9c21a828918771ba41e1437186e20b9c125818d087a3ffc346911525061bcc61d929107ea0dbc82283350662047414d81e50419411614c82a50672083408e81e486e341fc1b68371069e0b9c2028289181a206c0d481cf210a109422487d30faa3e543bb823f0b6e4112842cb1518ba2ada83fc371069e10145bd907d084211243ea877718c22bfa83ecc5d15cd41e624584fca0e307342478566980b0fbc1fa8c04a0d71ddc1a49036a08b411458150378faa1122691c25d19a525ce1a8907086e30d3c1b8818d05ce10f410c8fbf1f821014835824b198e11243ea8f9b206d0dc61a7837092e33f7c3b3437182460dec05582e720f231fc210843d058610642028cc712e22b9c4b98bcd043616a469185071f7e19f4345868506e23e742ff866904ee0bec1948fa0a0f706a41e25079880a11243ea82e720d62bfc838cf9b0eee16a43b3870b019219a48bc503784d240da835c35105cd336e3468cdaa09331ec7e0503f9f361ddc7de864d205305ac35c8d0aa03b063492050198b3a3ee268bc2c707f532b620c82770d960e6a46bc1c522690b9e17388d706da310c21c834f080a3eb42f384490fa61f547ca87ab1f3632b410c841b031a30ec1fd83990d720ae412f87090b3a160c11b80c91a2e0b6c12080f716a5345e4128b14995b412466f48db98a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc3a187d510c6193435c86d70dfe194c32f891f0d4d0f96204833b0da20f943b38fbd019205ac5e98be319720da42048213067611243e987d50f761f247cd8809057240240d48669041a0a9418043e588121ddc3ea83e5172e1b5e65c844887cb36e45f1438d887e0cec9278279059e214c65d824901ea06a41f28ca10cfa337c13fc4090eea1de43bb877f0f5e1ee43ea88630dae49f4804864d0e7605cc7c283690d7e1af43b8838d172e26244c68037063619ac827827f0e790f960d48409042610fc10d833b0da21b9c0f0816307f60ae41f2840904263ef45f18cb908921f4c3ea87c91f3631f21f2c7750eee1d143dd87d524fa0da440483e5084e2e5a93ecb911b722f2a45ec1fd1782493c3748ca10cfa0cec45e81c7048e0f1c07a827b1746314c5f148bda49e1ba4650867d074a0cec42980f50cfe16043ea86d707a62f8a36bca791b722a5233fc5a908123a1c93e8c3714f22a5445e88c10846322c62987d30faa18ec3d78f9b0cfe4024326866d0d7a1b5a93ec4090eea1ddc3bf87af0faa218c1ec90090c9a2e5c4c4898d0cda19ac35e831b0c761b5a937c41508a9495639191e8a49f09e4923c41506ba1152920c66905f947ee21391faa46317fc37686890e3d48b637890d0a12b1cec84a522786ea0f0a90fc351051210d47f045218a421ada90cc3692431486e3b38ae0a207440c1565219879a4aea90ac37707f5482e012801701d5473e36085a502ee0e3a66fc40919be2a7a8d7c51109f145562048cdf151545460bb8b00a23347847ef8c26a1df0f4c89e8c36a1db160463b507d89da09127e5c34f068e2e5a728c04701d5391e1ae84311fb9346e1b983c499bf05cc7de4c7d87061932413c45f104d318615586fe981b1bc488a491f8a0e2f72025c2af00960ad2194c0f30652214a46dc43921dd209e0379119185109e613c8afe8f83197c15a42e78f8224aa166cc8b1f321f542c18fca84f30b3413c8c5d162a209c5b284290822236c5b791a705ce112246dd2630599209e13c8c5d104e31fc58a8425088207f45ae8123198a1104208836508921f542c08e62904f31743be8b6e900f2c9c1e68b2c8f830fd4606477d88721ba46dd473b879e0f4c5e545818822482a13ec373181909e613c8aff242a09f42c085a9234e209c1ec87d50eee43b22c0c827079a41f2061c32b018509f68d3843704fa071c37482470e3e49fc1e380f5104e19f413d88da84fb469c4139215239e1ddc3ea83d907a646ba13cd17b04f9012e0258278859b2dec630877b0f5a034c66f833f0576209213ec24b0efa1c8c5b28b5303fa2d745648431068e0b3422b8af901e6219c42982490da203d40d4827d0b021dfc431864d0d720e1c72682a70e0516062048fbd02d60e142e2821116ea13d415282ab1c8239142538e4684fb079c21381fd16ba0da42048213123e246c72883b704fa1ef43e087770f4a1d7c7de91e1057a05ac39d88071cfa08442c080851f7d0b360fe8b5d14d60f3c166477d849607f43be8b8522aa2b823bec723081e092c68d836908ae0cec3be8ad70576109c33780f310a619f407a831d0f621eac7cd87a518fa23642c383870e191df61b4877d19bd346e5c88ae722a2346a39dc16f02f21cea149c293065d420e1ba831f8d8a420a18dc31f07be0c6a90ac1fd15c231745ae52138c3a0bf2905c7771f363ef41c4864ca3e747cc40452038c361502900c6190d9d473e2d491cea3e74ae422151ed871619328f3c6c90e05478620485a702fa08928ecc5a902fa49528ebc7d523a3108422351cf986e31845354c678852319a6cdc383019219a43e482b905fd0b3609180ef059a366a8dec777044946e63bc87b90719455e0dc85b7076e489c11f477d8576103c3be8c60a10b1b242ff5063804e0064075504d80a2013c1cc4fcf825a34da687c40105b9343627f848b0a210b8620082e08cc7198c27f4ce38026067a665c01d002603b20fecd0f0496343c63f81fc904f31745b742e78fa64a0c7ca8cca83fb07f48e791a705ce2d945e5840f198e19bc83e844918461f547e78bd485cf07f48e791a705ce338c20788271846343459a8a5d1686331c1e8866f0b4a48b2686c8271846338c20781fd239e469c1738d0f0852413422487d51f363432826c429081e2a545f3866f0b4a1c2c42b8f9512624a0c5f4482799c607f48e782e71a1e42148dc904d222a4a0c1d188272379413662e906299c70b9c8e781fd06f6048c5b780ab0246338c5358b1522ae06ac69c8dfb1fe7430c82642e7a39e07f41bd812305ce3fcc5b78bdd0cde141c33b85111d59473e8e38d0ea393077c6fd51c788263f928e2c6771d9546f65818c5d16fd46e662e8af0a36b15cc5f451af94d6317452751a98c3a18641cf5049891641228abd15714d5469e1a7834d16dd2d160d781ab1689466e12d825906614636856870699231a1c64841d583aa074401742cda31a2dea061c0c30599427e84f9178a31b034c57f4ce399c62dba8bcc4010891343e8c681fd23360d1c8bc8c231a1e2f8a8cdd17903fa2d4c1a68c23231a343c5cb518d8e46463227ec4fb09fa138490a5121886e4482837c9ad20dd340e3668d0283371b342d7819aa32f0e64313839ca31f19dc737518da31e07f409183651cea3316662918d172d463e8bc841b1815066e0cd8f9e80eb) (ReplayFast.packedGroup 6 0x223444587690d0610cc38d83cf13a209cc23743b7943e27949498a271ffe2854446888b08661c6c36887690d060cdc2378a3d076e2744139cfe104e6353a1dbc213084e0da40d783b70f7a25647fd8a0491fb10c449743119f2a1eec3e4823b06220eca41cc289249102ae3378902806300c419d80ab1ffe3f2c20b914c82c7058c67647ef8b5e30f2372c0930f1a413a2ccc5af04690eee1c687ef0bfd0cae03886e5016900c60188e74824301fc809404b882e1152018cfff0062012c7f68598809700c438b92931b7e3b548b08db717a500c6025832b02460d941dd86e7006223f40908683136211bc5a2865d0b3202cc159912b041d16660258123123e4112090c1230242352c09681251d6a366428882f10cbe341a018c6e70656048c949804b1d1236fc41c8599006239841d48e0691fb23f407b893c968b095c13682ed2055048604f80b3079214448554031824200c241ccbcb165a101441c43bb86564a4c1dd491f8a0e44ea3f8c12123010eee0fe90951d110cae05582ef882e302a0b1cb4519f1012e21f824910a602ac177891f01e6219c10c804b1f96469c342832b083a3f6c1fd83bb02c632cc3f8903d0bd619c2025c0ab01e60bbc4d8885305ca458421f82490432366c87982ef1b3602ac07989b110a60b948b0843f0492219c10c83bb211e1074025865d1fce338478f4d9b85de219c36f843f066e02ac079891f13620b941248cbb10a60784015816502be3ffc6cd90b5099543ce934841b04de02fc7ed88d6a11f214c21f80f31fb60fec84780c29b5b09ac8924d9b843213cc2cd85af22222f4a177d0f3087e02ac10c81231b3636b44298249083a0bbc7ed89b1207a4546073914b831608ba6cdc43f0156366c65d824905de44d621f82e5066e0782177c41d0432058c0af82ef045d44465d18be31782320c5f9509597a642545e04d9ba1e6048c6d643bb8776366a406c421101943ce0558453882e114a847c43f1a9e09ac7f0c8670dbe3eb4079885322c210fc6a784cb014e462a7c2cd8d1a6e04946d54121804a007c09047ef8fde00a4090404b80961c0a6d6c32906c9366e0b186b284df09bc05382ac8d671acc1bc47a785761e9a686c65d014e09cc1594cdf86d210a48ab411d823a0cca114c4090b4e08a2666c213042a2ada65ac1c104f9320e20283cd184e3eec42c4c158b5e10740738c1498fb05cc8a84c6b880e0b441c3837d237d314e1ff840116b92c065c283cd17212836202870a8dc31b8428e8560931340f489a802e92b30aec20387a4923f105c8a548c186d20f3c88848bd88161c32403cd0d09f51cf60fa92948cff3e6c38383818f561e941c082dc85d319bc2078f9b05d2161c38542e98576103c3d587a506fa236213cc3d3198230da055c279249e02ac174868d0cfe101463f835103fa32d466c80f50e7a201c41c83cd211e2f1241cd08f17ad1cf61a78e628cff31fc1a881fd176a2bc459a8bcb0d1a10a41b4843d19b23f845f4827b18ce06e43c187850b021efc1d9431786d210848e892b907690ba613c8cdb015509fe7cb91d081572bfc0fe8bc104fe09e4055873d0bce0ff41a782e884ff07f45e0827f1f5a09e405583fd249e2f8c1a78cb905d311243ea87771f36160473182e9062738fc8f68fbc84ff02ac1f383e9249e19fc9278fcb07ce09240d4885301ea09e41fe924f059e09fc65c90f30faa1ddc7cd91550ece486406580cf04a216a47de90090c9a43bc0b7866d0cd61af453c88c1231109fe12481a904262e5c5e58a950b520da42139095186e1dd413f87c906260c5a33fc3a510a603d43748ca1078619f413d8839069e19fa41ccb97068e20e233fc8390cfe314c1e98a7890732e5c18d867f0b021ec2406c3cd23e502ae0558afe8ee339a427688528edb09b415740ab8e7a02ac13c81fd17822e8c1a18423080611243ea8f9b0eee1f4c10987671f7a19346cd90088e7b493c5f1473b901a0be21f2c173033a37621c6c0270042048215cc43924621a0c38f40ab8676493c0fe838d01562b845788ab7199a179c20284491f321f4c3ea85b71f2a3e6c581823b184e06a458081e98dce4342055c1e9249e048c1c6833b03fa104415c8b27170a2ed45d680f7085602ac5dd84490a0e1f4c3ea87d91f2a1ddc3af8c6b04763ef409e8c8315090ae62d484110426493c1c6827906762f8c2f3844921de1f4c3ea87771f3616043b38fbd2012193406480cf0cd21afc1c187c905720c0415282a71a7239fc0928133107236b473d84eb1cf107a61d2838d0676493c0fe812308220f944aa8959164e2e145da80f7085602ac5dd84491f32141c3e987d50fb216dc7ca87770ebe08ec90d8fbd027a056c02f80cb019e07a43b643e58b52104421c8213071a09e419d83e50bce112487787d30faa1ddc7cd85810ece3ef4804864d0192033c33486bf07061f2415c8301054a0a9c69c8e7f024a04cc41c8dad200a1b5e374871e87cb16a4208924f06762e5c59a80f708561ba41f28fbd186e05ac54a820b0b8a08440e78bdd010a2fa428385b714190f965cb842b01ee1dd43bf8f9510c608ec32681a90d720f1c15086fe871b2bfc0fe8bc104f2493c45e840904260cec1c683e5194219f436b87671f7a03245f18cb908921f4c3ea8f9b2012193433486b907061f2415c8301054e1bfa36bc77b0eee)) (q (ReplayFast.packedGroup 6 0x357c7a492b31afd0a0e37b864107ae35e4963800325861bd414183d505423bc425a8d5287af4b1c9658d7287ab1bdc37a92c30c82000c9638d79050613ac6a58039096a3d0c7c08ef11e2e478c14e874b1dc2407c8cc42839ea23bb46b48f3b053a0a842758edb1e06372c01b91e30f1a4662001c6f70c823a6437b86f52586190400185d7092e126c141855f1d4d0a0e37b86f52586190400185d7096a0a0c1ea82a91a950cce1a78a0885071bdc37a92c30c82000c2eb849b096a09ec7b18f731c72360c27583a900d607cc155911d1ba23c8427486ef06160ccc1418a6f0f3a02b48008a09069e0f5a1eac6f70dea4b0c32080030bae126c292855b1dba38b41c383d48ab71bdc37a92c30c82000c2eb85250c2212d42ad8045070e46641ea878b0f2238c46998fa7108213ac15586c31b4e38742ec82168ab71bdc37a92c30c82000c2eb827b1c1e32c47218d4d075207cc27582ab223a370476b84e90dde156c18584e506662e342cd8a6f0b5602b440345d784f6125c7a48f811ed2175c9638d7f1ebe00e4959855f09d638d47a183a9259a47941538ee08baf0aa41558ee11e2e01148cc878b1f4e175c2af8f5f0c7a01bc10b90d525a1175e8cc878b1f4e38d440583a900d63d7c8f2828309d60c2c9674003892e14046bc8f5905520aac151911d0abe151c2eb80031e923e047708f171c6a01141d4806b23321e2c7d390d505063dfc18584f51b9d000e2568f511db63c9c71587c3075201ac0f9876b000647922ebceed095a3bc21eac1f307520f543e187c51f4e175a3e2c7c50f8620f47d3917c8c83125c9608641226e004c3738494a583194496052cf9b9e07cc6d352c1a59e4b02968cdcf09da3dfa967c6f71d7e12a475352c18dee352a7acd2c11eb23cec2568f5ea59b12d401c8ef11e2e313471a52cb9e7612d47af4f439b9e12d46e54d799e8635a46bf84ad1af13d0e96584bb096a3d0a965cf4909623da2963d2c71afe127c7a452c7893612a46b452c1a5823d2424c8f68a583120c25092c09dbb3b7477052c5806e0242961c6f71d1141de31e9076a5833d0c24d8f589e4f3c9c7a88edb1c563bb40f983a9070e0f528bec6c30bb245f283ad07504cd34466888f88a57715ac51a52b99faa370a29dc5ab0a754ade20b8598a56b140c2848a3099c7007c6714d5f9abe07ec25a8f269abf35a46af849b03e635cc2af8d32a567127c0f78f5f0abe38d276ecedd09363b6a60fc3ff069619bc60f43b7835610a417143a18b563e7a054c41904d20e8200ac015002602a41db52b19b861f8c11f529b986e1f8c49852978a16172a94ac34b22f1483e1b6920ea52310141a5866f245645e2928c34b088948be1e6844499bb309c360925096b3102411246878fba0f62290c03716b1090e214824287f3168466e43ed88124aca1bbc3770a410b2e34382ca800f0fe4003866907da0bfa3cbc06f0f2d469602291a48fd7466c3f55215880a48ba7f4c0791fd1400e2d0900297b72bf42b58afa951b48545ed8577151948562bd8575152144f6201913c980b087490a46198c3230126b1cd63095e35ea946c40d044d4a1e20290b2a27b44f4113511183064442940c5a10b7d49fe312902ca4fb1094498518b8eee1d9c064841905fe0fd46094f9398261d9c1fa8f92a0b3109482c4fe381ee3f8a84ac29119ed3fee04084949f0b3fec2e04d278b6a1dd43bb8f95102a090409785c09a4b3e146928d2702623612513d18b144d36ae6d590951a4e04dc6d94fbb9f7611ea927c3ef07ce0e6a920c18d0421486e2e1877307b14866012801701d9469e12b91a6a3e707ec8f24c9b8836326a8f6c08b04053cf625b8f3c944f289c4e551bf8806089a8d3c25b05f5462e2bd8575139d45de52a857b165d45b62bb8beaa2c3018c39551578cd2001a888c51f2221455681084790e5a18941cf514d8c3218741cd51498b46167c57d4fbb80b23eea65bcee5196d44ee20d8d23073a0e6c12b8d14a25710146754297852e1582892c1a905c5411612b9044847b16d43a3823ca2230dbc8bb50f3884a1122855c0eb1f9d42566d5812b025e34fa847c40321654216650843f0abe0922655c4191955411612c82ac9ea73d4c7b284ab1ae9402e75b86311d39349609581271a493f3e7e790092016363a815c1b905c5402e0928d3ea01304a40968d249ff7402c11f4fcf9b6636140998d269b5736ac7e78e6885c716d4171823e9fdb034c5584fe1884a33ca7e5c36d2291016e035805a9f7b06440c1903c9f771064029805707413b967728d8f026234fa772c135026e349265bce69196e34da672c07900f6339275ac51722ea13942b14cd3883608647ed8cd307f5366e7dd83d89a0f0fbc38f4cf98d7233b6202916d21e132962da8425187b1704805824098173b941d48e16968b16d4212929a947b165427f4a338fa2170a513c577146527d600e8ca493cb16bc61249d186be02b40a884ed02b124f608792a6923f007c00981a4862310ac10a8310848716dc0dc82428d8b1b1484248bd815a4a5a445c10f10a51ef62158930876f061410842ef88221ddc7cd8767201203249204273a3ea3ffc0188a1504e64a4c5138a1f08660bbc4fa89e51ff628141a082bb0812085421383690b5219bc3e487a90eea215c45e838b1f7909ce9498a27143e09cc22983b684e7) (ReplayFast.packedGroup 6 0x16167f5872f084a257a1eac02310d200b43918433066e07743be83d5112623a422d8e0687ab1c8c7ff877d08660cdc434858507aa10a472945859176228c0dc8e0687ab16d41ea86d10e4610cc19b872f0f0a3e543df8741102649942de8571035a155c2c285be8b7b25bc46089528a87140428685430b7a17dc435c57113391cbe7f5893112dd150e2ce88d104323f32014c86911ea16d476d80291d7610cc39187690efa0f5419b84ed0da224ec2158d9f10d621d44448feb035615c43978f950b0a150a49dcebb07aa1b443918fff08660cdc3be8edb11ea16d4434895b113224ec4928f950ae206b421488130b7a16143974d9f9db616d407b842b04823e544098023005a076c2338c391b62367c7e6859d0b7a152c45d845b12dd3aee76d8ebb12fd3b6e28080289d77220447a834f1d453ae62d184030dc93a8e2d084050dc9256e21992931ffe256a6eecddd0b8539e62198e789d2b1c8c8fa402988ce008c234802920ba13da73cc72324b939de89a82488ee71dcc2234e6184363f3272cc43f066d394e21589249c8310ac94d48d18b462342632c6cd18c91ffe14482ae8a5f47843ff852e98ef0e3c43183dd18ed354e6a98de29c1f104c9194dcf887e4a92103c0ad040d2fee1b6843917f5350e24f8d429b77102c7e98c269b0702bc1084ce79faa0892644c40512e532067fb85c298db14244404c3b8a1217024cacebb1cfa0e1c722494b902a3e6c613488d887230ea434c5eb1c1e26523f0c1a91f0d1e7627685d08c730d4c7f846119abe38022fdcd831e0917de2b7857b117517ae2f585fb094e17dc23286111d2117ee23285f708ce3a2a2fbc5eb093612cc23386111d3d17ae2f586111d6d17ae2f58465093a3a3a2f5c4671d39116e0d581af11f508b62da84291f0900fe8748e86803717dc2f5853b0ce2035c3c8801b0b5e125c2f584670bf6119436786f30df20dec26c888d007e3a7475c8ebd1cfa3adc33680970d3a396414f8e6a807f11ac2338561134615ac4d4401b8f2217dc2f5853b0ce216bc24b846708b6119400d8e8f1d3a3ae475d866d0cd621a44d1852b0d76378c1168d91007e1f84410863920161bdc75e401b8b5e167406b802d0046006c2328029110241bc4d185091aa615dc730822d116620549348f9b184e252a3c8c46708ca143405884d68b8f268c2bb88b28a7714ec46840d78a76035c2d688d081af172c285899508ce119406b87910b8e119c3088d4c8b8f11a423585c70b351e463c884671d4e126c75f47919902119c232879c8a7711943c884671d1614ec3088e91094e3a3a3c8c53b0c221e4424d849d1d6d1e4629d84670c223a7c2598e9c8c23119c3c88c6d1d4e1be40018ea31d4a3a7473c86ab096a34f41548e41070e1842636c79109363afc3c8849b093e000c37c8d411d763af473e863905520a8c7228e59008a01bc1d58c6d23311e4623384651d323a2c37c80031d2a3a5c7478e770d5618e42548d3b0546394c03783ab0f2244b23cece8b09423a3a3c8c79d0ff21e42639cdcf1b8526e61a783d89363094c12a87a492b72494470872318ce0cdc49d45d988561762461c3451b7114ee4ca895b18e6339c29d89b1137244646dd888d191226e41108467005a006c23284d7015e230c0cf81751bed322667389b10a7626e488c888d0a1a26524d8c53b18e6256c4d88c891b76268a644cea90b8e3afa4d8cc73136236ec6448fcc9363268c29dc53b1361372e1b68c129b4f0d7c13482fc9363339c4d844c988ce11ac2644ce792b616a47308c7308ca20546e58da698e7256c6408e390b5208842328e61102a1ddc7cd8c731b8619342d889a30a52339a730c46708d617042d984c9135138e60168023003600a48374e0f88ce11946fec65f01661362673cce71f99369e63989a2990337f46d384650b8e32047e64dfd88ca3a324adc95b132937a63bc87fd0a5937766ee85be92b7140423284670cbe1352446c88d03fa256a6eec5b30b6a1404233846911f613e40878509111137464d485710a1222cc057888098e71ddc7cd8c731b85373e7ef8c209b971ddc7cd8dc30a56193229dc46508d616ac29d853d1b831ae40b58d1e8a771194235853a92e325c46104dbb8a4a149c68f4da788ca3a62141c60f0505360e78a85531c2d1846309804520ea1842046c125011935e602e812d097a024202fc05f1af106c60318037036135e601b81ef012535ce207866f0b421c2a01fc60d007d35366a68eb71d52128c74e4d5f9abe37f42a68ea49abf152c2a48e049aa7354c6ee85251bd1354e29485271d291f1630787c49a9b353475584a71d35353625c84a11d3d31162088fd7184111b60349126807f00fc236457d83e615f20aac3a50a8e055241fc82b20a218c4622482780c600d40fa8092812f01bc04b475784a2209a006c83b107e20843ab800d01b132c625b91ac987b1bac2b04841868e272241ec63d042e3ea407e47c585aa413a3e1c607093a42a2308c5250c221b0a3c8c5490c721b6a188c42507fe0da422183110fa51dae211834508920f6c18e45d98a1203dc2ec46e5884a16d46d44641881e19bc80145d98b6a168461e45d78faa1f6c3bb8f9b0fa21164326455b887e45ba1ebc1751b863fdc95d43d5886636ea141c2d50dc9000e37b800305060a8c73042838c82125c96186f70506))) (q (q (ReplayFast.packedGroup 6 0x231633788c49f7b1c9c7d4c2111f521732708c2ab1c221c0a7d4c019005616ac2d681a49f4748f443e4edb84b2097476d4f9786763e1605690449f0302b41074f7f8b56495a7b9c2ef23ad3da6210842312453d8e12c80190042095c88192c89ebf1c8472c46ef86d247621e5c25904ba10dc0ec86ef07953cee79d8c269eb30e1c68f4f519136446444748c782ea05dc4634545839e15127a1c40921dd3cee43187dd0a853c9e79383cf079a2292793c89b07a2250a78ac0190056097412b839b07321b340cf4f058032009c0764ef1870a410c0fc90169ddb1f4c2c1910c9dcf241c44a817311893b867f083d89dbb096412e86e91db710e41e14ebb9cee39241698e6e9cef0b6416b8e3c8a6714cc8ce4cdf879a337a730c0a704d60ab2729c66f14010cd619a919b11dd007600e801301d53006600823e9c73319481090c69a4700740098d229c2347fc3674ddd884a0d0c6828fe299a71c84373871724ae17442c78cd29ba306b42b882e29b63043c1234d9f887604341224d4f8b5a495a689c0f71a25349e19e88589a47235c08382469a3b15c42df4d159f4232ec4724d018b6625ba0e9c51f03a6159200fc025003e257a67dc571146917262b3856509d2163c2e44cf5880a48ac2244ce58806034c835928c99bb122c2b141178586037c08b926c99a713a42b047258e4a10cc38d4cc982d61ddc6e14cc18cbe40e2655cf951f0d329e28b90bc99230ffc2d490ee98df142c2e8452f8b4e05f42974c6d8d121a0c2ff4c5ba3321aac3c588450db5305e1d683a91dcd26a670d83ab1c21268e86490bc933b00e425880611a3917c605f804f003517be7d083e704690a562f7836d0be2179414a49898692330494c497780ba25da324c6610c9217fa4c3c6b10a621b3a096ceb31b7a04b46a4497f8dd21c024b7c59f0b7d1abe6e186af0ecd13ee270868309f5258e25291da8037006c7d14015803600524afc01b2275256e00d8caa92b3006c691495380363ef24a2c01b19a524ee00d8d148d8b006c36241d58036075249bc01b1311235e00d88d6925b006c91842b980360ae2494c01b2095249600d8c9089fb006c27e44cb8036132a490c01b1a9d23ee00d8fc291eb006c81e48ef803633d21fbc01b07ed23b600d8cc891d3006c67d48e58036305a3f5c01b0fd511be00d846e852b006c14a46ed80361bb20ebc01b03ad061600d81848327006c0c948e1803648fa468c01b200d230600d8fe89177006c84045ff803617fa017c01b005d22ce31980610c1200dc459912d1176024c1e79165239522ee30490e2916718cc3049130915701848e68888801b003436148a9809a131423e46dd8dba4702451c51508f7169466e42f7809a11ea024c15f040a012417b489d825e03fa44cc3cd23a1224e3378b568aff018c254857e91130184962488192b21f5243ac2cf0ced21ae2f68670903b435c40e4869809201cc10280b48f23109420185a3044e1ddc693903685f70f4c22d4293869e14246d4421f80360bfc17d80bf2035001e00d843505860db47e08ed9043e001c826802f19ca0a4a3c2c4330e3d1d061fa83eb073117de00d80e11f8d17ae28684dc8b8f154c74e45bd8ca61bfa2c2c509069e486a2b4c5090b8515568a388148a870ffc1e984468a77021415b44f79cbe3b3418a8dbc8993039417c446b881a4302234c5bb1ae5119e20b924a88cb169428a817719b90f6e653927c87ab1c842e7427f884a4a5206bc4230891028620682d7044d025e20b8fe48037035c00d8e38805b06a41164023884a100c7e4401b805a008c434801b087e025c3918e76812f25fc00d843f049221a400d85eb111614ec6368e610b5e13242ce802d004606a40f086e918fe328433e85c71bba204c40c881f0f5e20043a187dd11020d3c35286a7135216cc30183d9134614544968555012e24dc211831907b61122014c34f0279006e434802d004600a41ea801b0142076c23588f508ca09fc454446591ea16d423384690b0a1e1c7ca87b30fa6204c2a184f909ee03d4088867d0ad211944af876b124915a64a2876b124111961e7878507fe474213fc8a3113a22ec1e683ff04fe319a22dd27d1f2e33aa050c4c9003621a41ea8c7f08b6224c47088e511da23ec05085a10816108c2d985710f8d116e43484c90052116c2f58791115606b44ce445b8b6a0f5463f8869005a008c26481dd08b63e5440985eb0ad216842e0846510d622aa232c50108ce11946e884d68ad331bc68085be88b716d47c3823f085624a2050c8e1068a23b200dc86908b6028400d88b2814300b40118bfb0992077200dc869005200b401181db08d6119c23484650bd615a428684d709f2028400d8fcc8ad3258c47787411339116e1ea8869005a008c22d85f7087210f40ed85bd08d7119c235856888b721a41ea8467005a008c235845b083e10e40ed88b310ea1e142b4c6e70ad121d619d887518b623a243ac5b50b4210143e38571099226a222dc869067600b4011833703ba2fec1ea8fff08b622a444988bb1146226463387bf9f2e36e222dc33710d200b401181dd17f6116c703478591da261c4af87418ae21cbe2d083b68bef0cdc7ff802310d200b40ee8bfb07aa16f62de845b005a008c0ee8e068b7b00b401181dd1152224c45d88a3113206e41a28e1c88b7116c4b781ad11d1) (ReplayFast.packedGroup 6 0x32412c82570ece1dd43bf88630c9a0dfc1c387c9060e38ea1e5c8cd04ae23dc76e892286a70f2c4bd835308fd0e3620a838c879711fc19d88e31ec6096c12b833b0992233419d825708060f2c41c840304ae096c7718f730e26239a1e5c33b04ae096c2648441003200ac964904512c2227c0ce8fb707961bd44b2c6510a81258620c8f1491c7238c23f494f887a0fea4a6c019004200ac013913d0b4641ba471cf9711c6250646682570676329c4a388f7069e3b7443948f788063ef2471c33b1f5121ae2fc886a907333ac17787d489931074264447f8676498423f4713886a20e2388c6970d1e33d2193c3271d9e0c9c12c8e5d08721c44766896507563a0a193c713064d1c562d690bf19850c9e19383e70bf217b47d182571c9a39d42fc85ed0ce6498476582d508ff0114485438d8bf217b47d14327864e10fc21c871504b2238c1c68dbf08fe21cc49180f711cd238e12c85f90bda0d7c339847f01e23b2a217c03d181e413a1f2c8cb1286006401583e5114904a620184250b6a3ae4224812919e50d4e21783531f9922d62018d109137122c4d1488f92ba109c4934871862a3aba38cc90b04ae0bbc40a8719130633ec1eb88a512ea02cc822471984ae0bbc40a87d50822111c65392c9128e0f3438c83d71dba25aa38ccedd0cbe25822f1c6bf0d7a178a2a2c777102a33ea1ebc56f14690f2e2f685fd0d9e23344db802b003206942a2894d0e32223c44d8f8907ae1ddc4a787d5102a32244b789410b6a0f2c4714719880621c4471881b1282108445a87191a2122d643888e3103625042108403116a111c2eb85b31b9e253a45ac87111c6206c4a084210b46100c12c871908921f6c3e88ced257614a44a781c90dce302c630820c90e3100c21285b50bae112438cc33b069e3e144384545805600640d291190a8a1c6240dc25904ba206a38cc5a3111e22d47c48f430eee1094210881511ee25a467d83cb1365151688c825904ba3b6c2c083cd0f0620544b48545103626cc47b8a350ade3e1c38c89989db74464201825904ba3b6c67591d111ee206c4b44edb8806095c76bc3130fa926de1ca88cd12ae44644db4e858d723c9a73bcfc50696366a664c5a9080611246648cec872b334c1ca4e3f926623c407b887c9b83108c9484ca78832329a2e6c42525210e564668721252637041ca8fd30b5248442208d471e2a106400c802b04ae305c8fb819f19f20e7a1cac721119a370471f84411a8e00ac010929303ca173420c9211182e351c20c8259041e082c1ca87030556398c6fc8e4f075223222e6cfdb0b26173271fcd4707ce329a6e0c7210f3b03cc3ce88529b6f096412d833b1202492460b4cc98d721f54664839e90ab043c2878854994f097412b8c79873637041cc490d8cde3112484c6e7194d22fe1e6840518f21c2223fcdb71da90f063348a0c81e319bc4844045a4c217b412c80190042097412b802701e2079c7c292c9208a197c60b88bf06f6431c23f804512be493c1cf8205078223244d486f72586000c76b8f211e06477c78b48c98032009c07488c910e641fc484404584b2095c37c86f51dd23b5c77e8f231e060eac30a8045232522fe93080f11f0a4b2460b87e4912b1be473a40f19ec619e400c802b04ae009c44a819d117e393473a8ded1dce0b4c0788d98917f19e444a92c9117e24326edc6f925912436930889f005600640ce802104ae1be473189011dc6076c6ed90b11c7e3a141c5889a917f4b2437b8eda912b19e493085f90bda096478a92c907ce19cc45f8e631cea39bc37b90350cde225245fcf1507ce498412c825b24922402457cebb132a364a33cd2610032008412b8027115e4b244af86f90dea19e473a89011f6e3a247268ecb05aa22523f4c2570fd122be6a38257115e22fc48e895707a61fa67318e3f05aa17e496487e91d0122be7f28f3b121a22ba4cace771329362e21084231fa63b8c491490d87a617e42f68673121a4b224cacd8b05aa3632486c2570cbe3a047318e3f05aa24342bd89949e77241c33c866f069639ba1eecf3b07ba473a7f4c369239d3f9693092c90df21bd473a8e8912023edc44f4fe18b4243c27efd163088d231e10d88c69fa7109421088e69e4f05ac1d04ee384b2096c21d8fd292df15dc4b748d38b4233b2463c43f1fb5223e463888f1169231e46388d31299305e60b834f069621ba60bc877069a242a44fcf27113d2256485889507a2242244fc94112ba0f4c44f4901982e24041a58926982f0d041a2890a93533f7c60b89a91c25305e1d88c171dc53f7e77d8c171c353f5e207866f0a06400a7eac5b51fc5244633789109fa704341974fcd84b6097420a91a722ae0fea447c89b02fa223a7e4c50b212d3d462fc85ed04b6095c83186710601234e0b988d29c23217c43187ad0fba0b841ef84449a8f1c846a34d538cde364a6a3d2291c2247dc7a885ed0bfa1b3c0158019033a095c8168d531a8e25326a9c8c71aa53d467088f5111693f1e7268e891eb30e147ac43138eee3e6c2c083129f7b0f347b94fa98bf217b420e8fa38ce2469a708cfa31c220d3c7d492c90fcb096412b8edd1cea398c7278e3d0df21bdc73887e51ce53ea63908fa89f6f096412e90149f533edc1558fa89f6f17b42fe870323ee1b3a708c97b0bda17f43938fb71c223ef27e1c66f11b9)) (q (ReplayFast.packedGroup 6 0x3a94260837680e3408424b91e30e92414402e912680d337ac0388dbd00f639cc034808d1d49023e2788e4a811b05c46a48035233e13c40298e4b1b2e0b4c743813318621e348f1406980f639cc6f580691d66468c2668d97011a397c81082831c950236266803f2042392a034c07b1ce601a41518e5f007e0aa472540699bd601ec73980711b7a01a4097808d00e201ec28081571a9239cc6f5832d1d79023624b84d11a923af401a906903ee397c047874b0e92407c82884870ba60a74743917f1c9501ee03d82ab1a9101ee75e80711b7a37ac042805d006a07dc15382a11d0e08447258385011a3acc09684bb011e01ec3a58ea5203e130c13389cb0c1e22240a9408d9cbe36f402e91a31b2e02343a58749203e3e9c130826704ca0b3c2e98ec9050a424c27b407b80ba023c3a49051204e0a8472f40719bd6050403c807100fa01ec7028d491d4a397c01a824f1d79050675e81411c9613c410b8ea48a630a9c73944f180b2467a10bc1411c960aa46a4829d1cbe37ac0fb803500c212a487541419bd6050472f82a11ce6085c75991a309d6365c752828385a601041518d490262018c74381330f1d085e75e8deb0282397c10b82a11ce60a0c278832d810a04dc25d81f70422272a141cdeb042e0a847398041092e13442618d491d4a04dc0fb896319e21d2c766901f065a171474389c3068230c210bc2a11ce6010430d81231d7a085c24b84d10986352475281f700c633c41418ecd222e3b2210bc2a11d7a39cc10b84f18546352210bc1230a02010404284bb03ee056404a90410e963b2480f87c4828300fc73982ab1a92085c75284c3109613ac7598e870c7a050210bc03f1ce60aac6a48041085e085c87d442f83ee3af20a0c03f1ce60aac6a4803700c204cc049874b203e4664768874920a2186c64a854720ee3a9426184f10a6211e2099c1fb1d79019e01f8e7300ce365c05f8141185e1a6c764406781ea00fc64980671a9212f409986951155019e3198609007e39cc0388145085e3a9425180671d7a02cc743882922ce38146f5815f0f2d019e02680b51d0e3af4319882922ce019a217c04d09ea1314766869102ab432c76440679bd60814702403f807e3a940aa8d4900ce3a5c0b887ed1d850dde3508eb281fb3b0c27480ed8d2e3b32033c06701da3aca033c0671b7a00fc752869909ea3b32076c0671b7a00fc2758ea480cf00fc752806701da04bc75984e91d9a43543cc901f069a03f2076c1551a9210bc6cb804700ce0c2c01f8ea500ee03b475986a11d86185431b80fd0f161d6444e80b70d3e3b2476a83070c2e1be43248377005d18de16782d51329185675986991d9903b60aa8d49085e365c0238067007e3a94274814b1d9a18dc86a8799203e03f416780ed016e1e6a217c61505a6049c181c0b9085d05560aa8e970c2a00dc01f8ea5060636f42758eb3026e26724cad1091d910c0e09583028fdb00fc75284838d2e1a842418ecc82ab018401f8ea502aa3b0c3f690d5220e3b3427a8dbc8fdb00dc3cc8fa7203e1fb48d987c5092e365c444d0411d91055601b8061007e3a942618155111236f418589770e961d2480f8fa70f8a0a1476485d32082460c6cb4889807e3a9427584f51d662664766463d89763af20aacebd097605547594303861600fc752863d0f8a03f476482cf06062224761430380c212dc1818fa70fd922268848ecd111221d625a8ebc8c7b01843c587931f4e1d3c86a89771d9a12c4241c4e91d65055601f8ea509d636f48d18d9702aa098e2748ecc82ab18dc8c2403f807e05546a4821789523af20aac03f02aa3a5c24d8ebc82ab1944131404989da3b3201fc2630c7a01bc19d825f10ea352410b8eb302aa134c01f8e9717f2468c76482fd1b2e265413289ff0f163e9c1a38284807f21d46a48483007e01247434875806e268c75988751b2e04c483449a3806e04dc8344875806e098c8d18e970c2a450c3c587c5209e21d476442639d86098c76184a71d791fb601b86090e921e2c048834d209d098e3049090842f085c3508ec2842f43346de82171b2e011c8a1813f0f16469474b84d120823b2430787c505aa3a1c02082631bd60e1c7d58ed0842f1a847618ed50df2450c768878b2341055631e814b028e365c6de82d3007a085c41e87991d2e407c32887351d8501260248deb22e63af2024c63d00de01243cc87ed225a055483b403f9d4a00fc7024999826e2226444906d18550f166f5804910590dd63718375078925ae32e91e692d300e425a911283c3005c00981e092c3103c1a58d9b0e15253621292951dda4a422a2c54507d917ae23885ea925b10143c18f951f361f4c4098a0d08921a7c2e0492388061f4c3ea8f950eee3e1c0f68224862f0ffc18b480d867a203217dc3ff05f523a60e7922c8c330d0430c401f802e007a473c42d206911b6251846c91c70fc447448d98e424a4a1c0c4070701234616c8c6a84a309448c4486b997633ba174c34105d120e61ac88d0862f0f3418b480d8846427a3b9cfb11f751c4e1ff880c8deb10e44964619881e236223fc6170c310fee2198723066d0f2e3b985be86a70f9c497430788fe0d4c183438d84b6097421983fa86a70cec1c6430786a611fc12d8257067621ac8d382fd1f1a0ff420e897b128e032419d88cd072a0f2c211894d0426) (q (ReplayFast.packedGroup 6 0x1b6033836510fa01b41ca807080db01b4038c90b18ba232a036c33b119a317448e85091d7201b2034c6e500d9019e0338415082e104c22785ed0bf219cc12b8ecb0cde23147e3890680cf0e342fc85ed00ce323c1ae867280cf086c034806680db092c46e406986ae08e4219887d0bf217cc2f685fd077624cc07b8c391fb5019e1ae8fc280c73c14934406184b6095c20e830080bf168467a405d84da44e202dc1f303de350201fc6c5007d012628b849118790106145811c807f16bc0c98f9e80730464089802f03aa09f201ac06501721d6a019c03900663a5c01a8ec309663af201cc03f1a9200d476180331d2e00e402491611d4900e60208eb300663a5c01f8d49007200d4761874b1ff2411a024c0411d6600cc74b803f1a9200e401a8ec31af236f427a806280833a1c0198e97007e352401a8ec3008220c441f8ea50e9e13ac6de805d026632c2020c0331d2e00d476186072152195475280351d8618b4131403f806a3b0c0208ea50c6200fc72f80331d2e0a6c7258e8700921f0c8b383c48093381403680351d8600cc3958e968083010473980351d860ddc0208e73006a03f2020c069007f00fc72582a51ce601247528041219a36f2020c0351d8600fc72582a5008239ca024c03f1c960a94739803509063b0a01fc0351d8601ec416803322823a5a01ac0491a9200d401f8e5e80933a1c01a8e5f00663a5c01c805f00921e7c3a782168093019c72580351cbe00cc74b803900b636f40248e05189a14c2024c0351cbe01840198e970072016c04280491d4a01c4274812d01221d243ac8eb31b7a019c72580811d7a02346f586dd0ba618344088ec91ce60bb4884408d84ae00d472f805502be00bc15380b71ce60c2c44e405b80923a940338e4b006a397c27a8ecd185614c2024c0671c96095c01a8e5f00c200cc74b8039101630a48528e05060a0e9402487f50ea2016c04980911bd6079c091805502be023447a87f0811b019c7258dbd025614c2024c0350091019e02f80670e9601ee7fc8033185a3a5a038ce5f1d9a13dc8c84067806a397c0198e9700be00e410b405f806621d474b403580663a5c1518d4910ea00cc74b82a31a9200e4743829d1c9600d43a5901f23323b4437c8ed4806b00d46f580331d2e0a8c6a480391d0e0a84739829d1c9609644bb805f1b7a38142f889151b2d00d60198e970546352401c8e87054239cc14e8e4b03ea19d43c9874f23c636f402d8ea509d63acc01a84b10e99016e24f8826806b3acc6a48137054239ca019c0331a9200d4761805b0546397a02dc0351d8600cc6a4803f85560aa4739803f1c9500d601a8e4b0066352403d84cf1d66016c7528071105641442368dbd00ce397c14f814080e300d4725860900f6125c02d90a91d4900d601a808d00f6125c02d8ea50c623af40388e05103a447a038c0331a9201c414d8e5e80e300cc6a4807b006a057c10280711da21814039849700b61e5c75240718a721e5202dc0331a9205c42628070806700cc761805b1c96023c2788ea4811f00d402d8e4b192a015c0478e0504ae02546de801b018a428c8d8409580b6392c0198ec3053a397c75e84a91d0e07ec298880f025647543cf408f80663b0c75e805b1c963a1c0478ea509120a7472f408f80663b0c047805b806a00cc7618ebd00ae467c75282911da23a1c30980370a420e1c8dd40338066397c0768ea51d7a016c72583f303f63a1a02dc0330262397a019c07b092e00d47438153116639cc725825702aa00cc6cb82eb1832301c768860500b638142f88095029a46c461180ee812b125c042812d026602520aac63300f6125c0aa8034806700cc24b821790b63af20a9c1530676194c04282b482a704c419d86530a7504c60a98e7301da3a94318825900f6125c74382171b2e00cc0989064842f3a94318807b092e085c7028ebd0afa148c8d84217806a17c46de812b1d7a3a94318807b092e00d40fd809502ab1d3c1488831227e3b420a9c0ed1d4a3af474381fb07e60a6472540ed80f61304759806301da3a1a0a0c6a11ce503b603d84c11d663af401a81fb0d4239cc14c83251c963ff401b83a523ca02361488ed080f7194c038c0351f561bfa034c29f1cbd018e34a8ecc806b3a1c0318ea500d23b0c75e80711a9212fc01a8e731bd601ec72588b322ce3bc472f862d074a3b341928ffc80f701a47618ebd00e235240318ea5097e00d47398deb0532397c3198c330e9e20c486d8ec905da3354759869521263b32031cdeb1d7a01c46a480691d8612fc0318e872252209a038cebd00e2392c03d80351ce601a47618deb053e397c8b48e8680f701a476184a709723a947598bf909d23b243478ecc80e300d41528e728093409c72f4035806a36f40348ec300831a847598697009100d60348ec300e200d46a484cf06ed00d60388497006a392c0348ec31bd601044bb807b0e963b2480f86210e6a0b3c7f380ec80f701a434e8ec280e300d472580691d8601c46a4805d0d3a3b248208d9723a61a8434b84ab1d663b342748ea480e3013434e8154806b01a47618deb0c5201c401d80351b2e352414d8e5f220e1e7c3f9807b1d4a11b475984cf21f901c60388d49053601c46a480691d86397c883879f0fe601ec752846d1d66133c810407b8c5222a2038c0691d8637ac217902100e2) (ReplayFast.packedGroup 6 0x118c2d0915e848b10ec12243bb882e49521d7c10725450e8616885b308c611842d08c8722bd0e5604790f6871b105c218821685a326bc015c2d1005625f2168c72705a10dde6e185a922890b46168845d1d7e3a648fb84790e5a26843128ded0a523b4a175c85309ea4212157cf9b0eee370c742864c849f0d14224402b86ee0bac93382d10a1e42fc2c882af049e24f401542eb86ee499c45882d11326233c39091f705d626821bbc87f06ee0b4422f89930a0e1c84079900510a50e1621f811286ef353c1574357811635d219cc7dd19150cd620183d3225e30da175c579064d0abe47982af119e0bac212929105a2244c10a840508ba118c2308345118633b43e987d50d721f343bb8f9b0b6e08944d3816b0742268461385290e4225243b98f4885d71c84175432f835e1c4a196c25708950c9e22e84630b4e05d46f4910a86170db4890430786da310a180c5ad0b9d0bb610a846308c216343c4823e85d73ffc49a42d58dce42f2168c72118dd0ae6057820c855f16a446742a7882641ca14dc36d232e02dc8ca424581da0912024c3451d71000e02485af0432145c2b0849322ea13842718002852b118423187b6850b15dc613847b10c216243e8896e82db06040ea406f80de126c87390e102d90a0e1a8892a84fb19641348f8d08fe1f7c16386c70089098e200925084c330442bb8c8084bb15342a48e1e833b00bc0ce81a301be166211ac41d0469096e70f8e270a92388a12cc25904b629240be8a9884b705cc0bb8af484b32b6c53f8175177100fe33086628007000c01f4039800600e212bc0030be1093e0018d228457000c636421f80060a5210bc0031a29001e001800683af000c10f41d5800617da00dc0030035005600180148327000c4a94185800624ea0b8c0030d89055600181d482a7000c49b41418006235a09dc0030de904ce00182b88263000c494412d8006249208ec00309f9046600184ca8227000c49040fd800623ea078c00311e903b600188ee81d3000c47240c5800611ba05bc0030dd9025600181d68127000c0c2408f8006064a046c00311c1018e001883880c3000c4604045800617fa017c003005d00ae42a810f219e13e2013c22f07ce0922010c1ed03f2384a001c003111600aa00cc6e71941000e00c804500050066001802b00c601847d480931216092c49382bb081e023403085f90bda006412d8021004e10fc76e8945018a25744a1867306d219bc6b98ccf20b502360498307059e305a031c00300c616b4049806104b2097412b8d47083649d41cd82ad1ec6376c04785ca80c7024c4c5804580c23ea4022402b80c2096c001825700c600ac26485f90bda19cc031800300c20234737825b04ae00ac2648910811b018c001809300c2096c12b802b099217e42f68259011a0ac43398901087a0c1c1978ebb027e354a046c063000600ac046830700c2096c12b84c90126006401080270df21fa476e895f113d0236030825b04ae00ac26485f90bda19cc046402b80c23ea404980610bf217b4010802b0ce6305c7378edd0cf2076c07888eb07c62292031c0030126018412c82571f0a0abc7d48c1700c61f92047c14b0bda17e40308fa90ce647ac48883e71b6e3c7a046c06104ae3b2c73a8e4d05aa0c1a001c06124c2233400180950806018412b808d08921f541778061008902360308307059e0112001c8cb000601842fc85ed04ae02344658061059e0c1c65383e4811b242c339866f1d7625c2001c003011a232c00180611f0a351c653808e8007018412b80031f0a233405b898b11d621dc2d185b518ba142448585c105de2052001c09500c2096412b8f8510360abc466865f016e262c43b895d12ea31740018719060e07244d440b780c2096412b82af1f0a097402289411c7a398c44a8e71186a0e1c4a34095812a018476e80b70842362c464834f10e502de0309261018a0064013890b1196257421488eb23f202dc60b80e920fd03167b4888e816f018493085f90bda006412b802723f221bc60b80e90ce63aec6c64095816e02540628edd12b9031603082cf083e006412d802b084e10a449388eb066a018412c83071cea393c38783af006502de030841f1fb9025620f8061119a0b3c2f985ed0bfa097412b830705de38f463d87d512b60f647ac894681270184930408d9a8e49d41ca4061811a01842fc85ed0ce23b2c1af8910811b01841b1806106be0184049897b00c2222c04a891106761c840468cf48127044404940958846109446f409384b2096c21e833881231014850408f872a232c4858c5d10ed02362d089ac80f716d46ee40718a121902036c5a10b76309a034c56b0f8d019e20c8fca80c301a41a8806100d221f412b8067080a23347a889330832322c76b894680cf019c4bd406180ce25ec03485ed0bf219c403080c9083a086443e833b00da10144638fdb083e0c9c22487d90ebe23c44998e3f02760b32036c35100d301b410c806706ca17b42fc867310fa0cec038843d1fb60ff4034890b131619bc2d085091f3a19f466c89830b661902034c219087a3f6c1fe8edd10fa0cec034807b04963f4a03dc66f043210f47ed825b004e008400c894506760ff412b8e49191a112467a87d50b423e6c4ab870707020e2c1688de70456364a034c91d0b421424034407180da009c6a3841b0e29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c55a842f06ba012a217c723085d114e62e9247162510be28485a11626103c33787690cfa3e721fec27502250e863918452871b32cc93480bf028105a66598fb924d206342c780df028209241f7816902a50dde3bb8767019202a208cc71b0dbe04621b8c41904d20db463c432794662182191c7d511850b461a284231b510a5603280f902631ddc098424d8e423ffa118c4250b424a420ecc33d1b7104c600284110b52370c113815b0076461a050c8bb24d900362d4877510ae0284610400b83aa452a002c1311342001419388b1001a373c11840058016003411886e719421044098843f000a0724191824c837b0e9457c89a8800b0014168800b114e0e34860817508b904c60de8131001a001416881d919421b9c374837106ee16cc4c241d9852a00340f481d9037a04c4002897d06ef32244b3429582620014168868d06e216cc14a898486e3002c0de82d10b46084c231846122be15c44d342ed880625ca0dec1bd04610a564618938846304c4006800500160b442d1821308c611844d3897d0b661f3440985c11186142449a91f910fd06f600683a1116104c609888b100160b443ed87d119f6269c2ed85df05a2002c3ed87d119f617540de85230faa1ddc2d18c371f361934361883b108a1b543738032837b04c43ea8777000a002c20881bd1302430445341bd85a2002c2d181310faa1ddc6e1816b0ece03247cd84110e1619a432686b9037a22dc61b8fc5129202a448b41bd82620c9c458413182621f547cd87770fa6003421f800b05a2168c109846308c219346e187cd0b664a94006800505a226d44c285291116117c44341318fa6003400582d10b46084c231846107420dc43e6400d801a23ca007c3fd0089001609882d10016168c2318461042600148af85b3085d00161fd8005001a04c447c4005801608c40f382d10b46084c2ef800f000a118c2ea84610b6615ac1bb87cb10c2193435c87230e061bf49618389037a05fa118c2ed001a0b4409883fb08dd04c600582d10b46084c1188295102a04c42e0423184620b42217c00d07f623e21f0c6b90cd202a2176c2d10016168c23184610426457c118c5b307f6269a098c2d111fa142443f400d80160b442d1842f05a216d400585a30426118c2308231082216343e582950efe218440a82270c9a1c2c2e080c908b200344c083e10a020b440058fc50a12140c48b88850262266a16cc61b045508c616885b50016168c109846308c21f2c43082d9249a08c216cc2d10b6a123a118c00b0822002c109846108c60b442d185b50f96218490e800b05a2168c2da846108c6084c2a087cb10c2148c610800b05a2168c2da846108c6084c2c6877f044e0324006897d046210ac214893512ce18e47078c1912260b643918e4c8463002c16885a30b6a118423182130b1a1dfc11282ed035207b410588b0801b002c109846108c60b442d185b50f9621843268295102a16343bf8227044a1f743c485e10bbe00142ed85d50bba10941188447001a43ca1f0c3e105a1123e0b58376801b0e24050800c891339544b5811888bb1de43fe845c864f0b440058577064d0dde005821308c611841bb448786b24afa241c403037216dc60043fd8a3a33a21d0c1c903d104c6057836102b100ae0c08130801700ac4d7800b119d0e364c08577114d002e1d0800b07190f861f085770ae20fec4da43e1916e0fec2b588b8871b0e34458857713410e362d083e1082e0ff42b8838d07f61c8c47c8c9723d216d414a896d0f063faa1fec41707f61c8c45c8c9708a647a42d98295112222843c18c6687c31684231846107fa120c453843f0182085c45c841d0b66225c948866f07c24852241cc230b4215c421f8217083a03044c2895112320f4c23dc66f12c1030606084798dce145c227c2eb0ac10ff661183fd0b42118c230846f042a16d43e682950fa61e0c22788a711723e1c633854d11421ba4019446f912215c447c444f8ae226144a883d322550ff63738002875b10142d08c771fc10d4e40a88191f361d0c87886a70d7216f2118c5b50b42101421285c1089204bc12041bd8e72210c361400b87420d4c4d0856b134e0d4c118856b0b42177c2ed8dcf0dce00cc36a884f0ede002c2da88f2801710140f388f3001e002c2318461042a10943e682ed0fa606f41d684468463113c73c823086a730744be818f0b420d4c2da842518d20bb21a9c23307ce0d4c95288f286a70d4c1b8c5b3134d0d4e29185a106a608cc1fe846308c2142414985c107c245721a9c9a111e621fc1a98232846326142b58980833316841494047817e08241b88047005d02660c6911124d207540e680990411030661185170b5e08640cc8f9f089614f411886c907ce11cc4c38249018202520ccc517031206642378c4b012a00bc247921688df145c2d78219048e17bc88d809488db065c078445d88ba118c2cf852c878b10841e543a1919e0e8401583c508da26ec1fd898c88db168422789850e4610bc22988f8889f0fec4be43c58056113c4d783c511e6222c43f444f85a2113c22fc3c511f215a440a881f1f361f746b98c8b1232336c49c444f8dce44542278c8b1269113e3ed87d10ad110be2318461042a16d48af43c58b6a0f121f9c41d045d0f960e081cb03a9041e0838101005d0f1610a83c487c710c408943c588c2) (ReplayFast.packedGroup 6 0x1b8487f858f046a068c12b860d09fd0fce004832c833b16e40ce430f861e163c85e832d8b72289c0cec511256a3aa2004c41d001216bc60a81e90312063c0e180df046d06260f486e70a2e158404085af0336305420e830f03120672187c41d08950026373830f188200242b385ff09261812004c6e7061e31040e6848f001217e485e40098dce0c3c62081cd091e073c0d48dcf03ce4a0c2dc83f3031608140e188bb24da144495a872d0b4203d469f8e8d1dca363c754823d096a00245988fb512d20cb21f9c6e7061e31040e6848f07e50cb64698b2e861f1b9c2dc8565065a184c28892b50c2a020431080e7236e02d46f08ea91a7e0c3c74646218aca0cb430983f28c2b10742b0822f0a3e432403c848e8c2716e40af88690c260204247851105d640447e784f511b5184e37385610bf2095c28890c8865b1b9c20e90bd0b1e08d40d1832d09161b8437390ff0b72201c306c683045617c449f45658dce159c2ff85650926147c302460993de15ec4df4607946e15d45184605891e08d22fec5fd0fdd17fe2c785648bfb489481245f98b1e08d2236c18708d917de62487728be71bcc1ce45f18cae196c02245ed89221bac2b3428582ee0a122f4c5750b85178e2828bd88bc3164406345dd85860d442ee45dfa1fe13648d745dd883a36b204fc35104d2027c94745db891637f228ec51d217917561ff8898838707340e1448f81be123a0d1c41d0b1e147c11a844b01ce068a2e9c8151f36173e5ef8c27175d16f624985668387070c01745bb81be00bc0e6820a8b4f0be417e861723dd1666284806c871f1b040b58369079a0e3a2c6c3cf1fd101f61c692a70392159c0e990bb00fa163c01780bf046900ae0e4802b21b914b620e901c8a4316d43a38fd481430624050808e891f039c01744558dbe04b2124c249147204d422a9263068e0d345a84455849204d420a833b08a910ee202858119d5092609a8a39069e2f82076c43b071a09240768fa0849306fc124445d8812089a094c1290f21114e115848e860317a48804135826a0c042298221147210cc938841501de14b433b84fd1b25114e180813524122bf209ac301049a04d21bbc18f041504d61bb830117c2236409a872124ae47dc2ce840508923afc6768afd0faa2fc43bb852904490dde6a7830186021104290430197ea0c04290859914710c061258bf50a4228e42cc830106ca0dda09ac42302690dde33b845c86030ddc290830121ca3eb40d483fd087e28e42c68ad511aa2b9456f8c8b0846142438987d911a6017c35587430c1619ac22943fd887e044c1c6c41d22a10dde290830121ca214c1c6843f06ee2b5421188d30d720ff22ccc5a1080a14243728b3c8b1b28e420285091742322c21187d30faa1f64469805f1a2226945df87bb0eee16043a186b90c1619ac0bc838302de1af43b380cb08a60ed45e881c705ca1ba41ba85390dfd0ed612883b488a7114c340862f0d4d0dde51c858d06ee10845fe8b8e86ef1014469805f1a22112435c866902d60ddc3ea458d880a322c21187d511a6017c68886b90cd205ac1bb4589a15a2092290c52124c62f82268c7b509a1161e26584d08afb1ddc7c9429b8832086c1b681c7086e4aa468b8193053515a63f192aa886310c429dcfad0e462be408c8d0d022514e637b865d0a6308ac650452d96f2034c57e452197c228e4290872300622e842ec8b3c8a430c0451c852d0862391c33b84fd0a423ab2296c50917e9148628881130166171432f8fa100ae13ac26c44fd8cde2de2180ca9d01a209341804459884a1162166c3291ce900d633782cc800b001401a44f7800a178a278c0050d5d0946002825089cf00143984011800a0042270c0050e51134600287f6899f001441044cb800a1cda229c00510450c062298a3908820344180867706ca132a166c40501ee0b32265c34f08bb327c5bc4301860216a451c834f174209e421188c3177e33b467a87d50d7219a43bb91bf1b8603240b580a8860328e418088d917422f4459e8423118606ac689430191b21c8457e843f0b5a0c0443584e710a5114e22e845317c113260458fbe88bb11745f044c5881e3272230c1f11c0d117690480d0885f0d7423340d181a22fd2133cf9b141a099c82b4217883a085a170c4050846110c3ea92910cde0aec60f82678b0e0e02068c0d1153904d62108b8e81a328e4284845d026a28e4048c3490b424a4423d80911ae619bc1ef83d310be21843d687430fa20b8468786a90ad2034430482670c5a15ec811413588ba118409a842f19b62de2217ca3916f22e8464587db0fa215a42bb841d087e10ba22ec45d17c1130e2718cd0891f1bcc650446188c22a72237c815103e16043434461826a092c5d081351472117442980f515fa2f8420884230686322c68887d90fb61d7c3e88509005207dc2b4445d826a0e84229ca3915fa491c62e8b78885f085c5f8413597ea10bc51c81350b4211742da845308c1118e1e88ca888c328e4217813508ba16d42d08a930a1217044098f951fd631fc5e4445f8b6a01c222ec5a11666296c34691151ffe31fc59586f707a2108474187111cfd11662108b2a826b28e42d08b3d0b6a04d4229c425080a0a4a09ac5d9172901ee202807a824f1e440948127026a3292217cbf524c628e42178ba10bb228e2217cb1d068e)) (q (ReplayFast.packedGroup 6 0xd1c1a68b4881e33e841f885e10bdd025681f86cb0089010e17580430dc2125c26a80090a8e1b9c16a8c4f0a3e03c44298a3d03b6187c341822b199617c43008d2519fe0592021c2eb09aa13ac00485b90a224ad424281d3001219dc08a90e5012a151c02186e10a7113ae42982eb09aa00242dc8511256a12148648dab1fe6158a175c50509d6122c26a8009256a121417581d39a32074a282c48b0b72144426a84930916002495a84851b5641ec65e44ef880a0f2a242c67719fe394c78740439d563ab474d8043090913560048364852f3ff414b856289873e6c90e857c852f3ff414b44858c061212247c1ef1c5d11e630b921288eb46c484a412b9b8e3bdc0958d588273170c3b08138889f09a41e0c7411fa10efe3b38a40865b236c378851d04550c3e26a84db009a49fa0f1c1e31a5634e40fc8d4085f317948a742619e1a08747b586971edd0876349869d1ed9058610e816084b347c417e423d84d233dc7e841d3865632da0d8cdf31df207ac70b41a3a11a01e42de419d8be2136a093c58f0bfe481c2b0412585fe188c17c41218d624802063c517034502d6017848f018d01be16284c280130fec004406b9ffa1bdc32281210acd008e25f84b31ac10026941806f145601bc28485a10012373c59885b50b82204c7ca8fd517250026035890900460024373903f04b21b9c627903f03a604941df406b8b421b9c0378509004616e428880b51b9e0c1c03581a9166208b45e340b58dce01bc011903f001216e40ce8a8d024e07a40d882590169067e210842314110496861902e80df1b9c011819f00de049471c830e824b04940cfc6e7033e145c11e806f0b4207a40d490bd256a067430485b50e8e3e1a0cfc06f065a008c81f819f04b30db46568132833f42f428f8c4f047a008c81f80092186067c1df423d84b201bc23c832c8363145c2b0808121a101be94185b9001206c40378517004607a4373856101020b543668c55016b144471c80b4836301bc093c5170dce158424581b080df4a0c037823d0b46049c2018023069e0f0406b8449163610842848b17060e098452843c1847a168c01187d50eee3e6c8df8f89019205ac13483c118ad0efe20c8269216a0e641158d0686a71084537406f849601ba13bc269199101be11e802300de0d4c40a406f80460c2c57c86e71942214c011830b207e08ac0e984f509da09dc36592b50ee63a6c7218eb10b863a340198e570a4a01ba1a9c7771f1205ac3738ca1062b40fc85a822a84b3008c185903f03a7122c3738853087e4a0c62781d3254a03c211ec23d0012207c3ee928319162b4211ec5a1001208f455885b5187508f6004823d15f614242e1857714961b9c0e48c4e847b00245798afb0a0a17a206bc34301ad04a61a7812883ef19743b64189902a207c3ee843a80873a6c755849d09563a340268d3e8047010c28b82d50b72010c0f481a90a2e002423c81f7039e4ad428886e7250600cc2b08ffd0b42395c011818913e1008e12c85b5047a08b42e080f7103e2e1c56587dd0045096673d83ab165107de0ce92b50a2e06a41d192830ac216840fb86090b6a17044098f95047e3e1c2b241f7810216840d485b90a224ad405a88db09ea36cc0fb80f70b6a17044098f951f0e2e4a0fbc5a1164a2ac48bb834f04f2295a05ad0c30fe2076c05a8025215506c6373844e831316d42e0822d102632ac51040a7814e062424e8d4283133a7c25b8d3c814f3a2c74884ab1a75010e02180a70dce04920b2ce67090a39b2092c0b30bb6197c10882910dfd01ae6ff85470066159c7fe806b1cad029e02180090b72144495a85470dce4a0c0198c41024a37fc2b3806b1cae3ff421c820f0416029c29a406b80d618ec1d886d9109e1e8489641258b7216c46e78511256a3aa40e781250aea2e7c0b28d4d03123a6a0b2cc850aba3ff42cd919d1cae13bc4388db2824b06a42dc85b12292049487f84f901ea08f459b4125990a15747fe859b233a395c2778db30e3e3abc18a875517022e6c5678b89079a1bba021c009024a096424584970de200cc46d8683074a06842a386e10db217c41158847109a1fe47fc901f0fe620bc0218de520aa377a021c601092e00cc37f86270c4a010c75b8e45208639f2021cc6300863a42092c2590916125c00481a10b720b3c3739283189e42f487f86e102ca03c4429889b100e076c2808683045601cc2f886010bbe04948d883bf1bae377c0d88d2a81e31fc465080f109da1a0c11584750be21352092d1490dce313c85e81650352122c37090ff250606842dc8853100e076c33e86830456007403985f11a4a18342ef833b236218941a98b2503ee34d40928db486a716d411e822d0b8203dc1a98b8683ef2c9469a81f714ad096600481a104b2289c6f183bf877e278c4e781731439096600482588c1b18346ce4125824a3642306cd2b024a361a12cc5b90dce4a0c0d092b50a22378412c860d1d5215d42bd8a590bb229d2306c85319420bac8028d4d1d520626043849b1d19002620e81890012145c2d78c15031e17f411b80df0c0f070c66e46058c3640b22fcc2c3129d0b66245828d21360b6426d45658856282a27fc5e50d9e1bfa004c1890dce3104004830f20e20b5424785f8861f181c0ce418983120c3c2b243f380f24042187c0090dce0c3c1f9848b05aa) (ReplayFast.packedGroup 6 0x16cc2d0805d1456102c34385af1026205440b88011f360c8438491ed04021ae45ec816b0a8214fc23885130a32155c3688530823f2f1c511863d0b0903a605083a10086041c1248571003e077c10d87231c6902860508107003e010c2dc80d10b4215c43438815103e1ddc3ee862d03da03a4429811f042d07b62d08687102a1ddc2b885b30e4607b456e92a1248e186a0f6c5710a8a2b8c1e78f3483a718f41e241079116039e00f804303be041c2b881ed0436039c0e886550c7a074a10dc1af035a2ca20f6cbab0e5e2c920e9c5710b660ffc2d083ca83a31924598410797a22cf45df840b03560f3c2da85d717c2039e3918e068143007c02185a1014215c434388150eee189c1db83ec81432f4457e8b3d01ce2efa02ecbe1175e11945ef401f8086017400f80a1020e09242d08687102a207c7cd87dd03a2019c506866f0c89074602e801f01421684021877d020e092434388151f36019c28d4107a1ca0ebc42981d103aa074c08340df8a12283a050c77d003e017402186e9194219f4050857103da16843438813102a207c3d78f9b0fba173c06f91f910a603d43b5824483db15c40708125102a207c7cd87dd03da037e06f85a11419037e10b80df07a600e444940df8cd20f6419d80df0b0a394a06fc219083a17e47ec837301bd085e10b88c31705085e1e985430846161450741ed824a20547cd82170a3502861248bbf01c20a145f8401f81420db402e841b00861ba45fd888d00fe077484c801f232e1b1c09941258b421a1a050c5a10086017405083bb0d0e205440f8f9b0fba35cc0f68b2516622c3c46182fb024a2c620f6c68710263e5463f839481430eec1248be1167a2efc2d08405084a0f742da83d30bae24b4948854304822fc41e58b790fb603d42d7857b03da1ba4072841d182a1f445f683ad046e170435c850122b213ec05081330be202742f5413b97c2155459e405d808616843be813b0d0e204c40a881f1f2a3e6c3ee850515d649f4558821b00ba35cc4618ac31f822b4202ec5a10d0e20547cd8fe10d72283433488131f2a49f4558881f0fba1ddc56e83dd07a6150c57d83d908460b94374833b0aca32848ac812d1ae62b0c92f805c8a0b1684021877d02761a1c28288151f3619cc28d88151f36207c3ee8fc50c89178637485e08c8b230c37485e11699146e6b98b688a0b1684021877d02761a1c40a8777186e207c3ee8baf118631fc2b24395a4fa19845c9413b8b422f8457e8555167a0e545df86e91942019c5bc929108461a345d0406786da086c33a8067058e32b4363813a872b2f847a1842318fe2e8217dc57105f60f4c2c289f0848b2e7c2328b828203288c0698b6081d3191457540e78b6a1412070c3af10a204040748395011e0fa407081d502aa146a06fc0e701be055412246878b6634720b2c16519fd19e61a58b0480c3107407280608ceb086c033826919ed1776088835905124a2a030d0e510a60784030822e87d70fd41f5839c8073177401c8282842f10dc10b46738832372a233c36308cd198e1f78c128cc310ac6e8400d8fa600348bc4091944602445b0465b852628da32bc5030b85118e2da84628c7b0f4c31e4655884210945944653884a118a324c5a1076e2f1a304c6390fa9155620185a30b6a109430485bf079615541714645986e2eba31ec3d1175518e67cd8d728c6f01c453346338a124a7a318c07113e118be7fa8d728c5b278461b8a1a87db2eac1f68ae28c4f2ac461b8b248c37186c5614043a506010a312c103021200ba092c41d058603941aa8fd9024a19c4330921e8c4709fc55e46098806188c3048ceb0eea07cc65546239f12100c30481f919d5188613f8aba8c3f105c95b908903a914160d584290a090c9e28483271ae5186e61b8b568c2b10541b0924a80870fec0214565970630dc568455d83521496286904889d7026c0ab430f86c63e3a021c30f09d614042ae856500860a34373857d0aee000c2d085250af645b2292c5b50a4a16fa2bbc503166d15560f58554861f1574021856509d60c3c28186130afa2cdc46186090aed184e2818af28acb13ac280828d0ac902d645d80b48123142404844838852120a005c017001518367068e0a8c13168c49143dd87a60f720b2c34f02c9087634f821c8c07106492245ef8ad63402153c42d054d11962b684648bd30024124428385860a0a2f0c43518bd087e21a821e862710441894311879a0c422efc4011c21176e2018fde8baf109460045b18822175a2cdc42505c5001e20c80068afb140c5cc45778a062e6459b8af3068a168c84745658a062a5a2b1c423084a2c62277c5a109dd1576275830f0a6b140c5ec430f89d61404146c48b0dc21b9c16a90ff0a2e0a3434185f1061e3262282c173256113ae27585050b6a109429a85a10b82204c40f8f950fba08fc0d48a7317fe150c5c58bfb170514d628284eb0b4216d42e08525903e14763ee88c28a0b13ac0218a571632230c3ed87d10b8615ec2bb8b3712122cea275cb930b42010c2758b31085616d42e08813102a3e547cd823f03522fec0f485ce89d7168427585b50b82204c7ca8a8f1fd62f1a275c043166113562869078892f394c02f44858832130a228c17517610bae2008d26847b0964228823c83b702347e84043a55a3964445804283a7106c0cb822e82cb))) (q (q (ReplayFast.packedGroup 6 0x4e659c821516ea2eec5e68b9d02722f721aac35f0ced0c468da8bdc85bf0f441e98bac8593072c0e0808c8207040c95742c58682470a05bc0b700890a3e1e78bca84ab1964022417b82b605ec0024201880208020a0cc3f058a0a32084c14101460d52020c0610082222c59f4041808209545e0809f008209545e08c0307f22bfc0848bd317c610945d18345118633b467a87d30faa1ae43348f9505f6319c5fa87771b8605ac20c905f0dce40fc60986ff008a0fbc1474255808204245e9825524862e8a12ac36917c60f341678425042a10144d58123068a320c42c8bf30fa61f543e482bd201a0c4457f81b5026104260848be3084a10145d1834504aa2f04601841906da2bfc609903684ab2f8c5d18345084a10141648aff07f2112467687d50d721ddc12a42c988721ba41644255880a08940b591e117e61ba48ac86ff240604ca020cbe316f609542128ce10cee0eb45e9839500822e8a12ac42504a901065bd82df0442010476542df869610141e6890d183e36ec2228aff17e61f54942818f0f56032416f838b06b237d21cacbe3084a0e521d6cc7f17c610945bd8ce117460e56948880d07f21694064928517e50b9e1ac82e6870310741c680e5045e0abc0c0862483070d7c0a882470217042c017409f813e060c3014141925e36c41f881bf038a0504046923a86af0b7c354825f22450d566d8810f037e07140468150862f197413682b685f70b1c85742eba50a063c1f2820a859b0d7c05682cc821b367c08681bf038a0234157410986aa0a2465a810905050b9621c86d6859b09f462842c981ca274438f404186b202b421e81110d1a445416582cd02ae0abc93980410de603141648ae0859b0d6405681110d1a0abc020816d0421042608481031cc200ba15fc0af1f5d027e1aa82c3013d0abe056835902a10a360c18191005d076e0d48d5c813f027c0ed425188220da40b786bd07121afc3d283b3057e0942142c78118cd09561fc929084a70d7c2274247858a48ea122c25304aa1f2210dc40b0822290a100c20124b1085e1c087d4840321e417541ed83be38720e9c10b09d50746941911507461ba433b816306b238620c2c6e9026502de21a8289016e489a09dc6c10a5d04e621183cd06d222041754125879a120a08fc34b069e2702083ce6b1cda12cc73241019e7e3d9425a8d7681d7291c548817d14f902460488a71069e270a048c3451081018654f8061012219dc3938c5914cd0246393908a80c32a7c547806111b20242067c15b09e1024604880a99116295a048ca87084202445339291129a16940d481b9153607a454e4091950e10149108a4b0b52024438590f10cd202a453988c30fa61f547ca877718ce08942878a9d055e2a6c88c852b0a522a04390828d0bee3d22054d22114962a1c1aa843d0e424a2438d8a9d0da2319c66f878323162a02048c8630fba230c4308745080a109413f8449067602a45378a5f0122175452083bf14da0894064826902d60f02054c8571f2a02a45318c670e424a2453440a9a442101443187dd225621843a288571f2a02a4112816b087a1c8494492770e361a14062905f019e44641e6896b1511033e53d8c67150502a65228c670e424a24526406191b227341a7810100c2299c33b8365193d01864e680eb14ae04045398405069e2a1c21084490faa3e6c3bb872110ce1b440308a4b0b5208941138c210c9a05ac06480cf019619a4336866b0d7202a4540831702de1af412840618e4203cc7af85ad00c104060758a57069e1c8416640eb880a0d3c543842108921f4c7ca8c67153a093453980f7047606a439086e70b9218d2074c219083a17e2061c6e70c6a06a42e4408f982a023c911802e812329e49108a5e80c310fc42984f310d501762848a22803f16e4021806101a2007c02e80e7012216843438815103e3e6c3ee8c890a36007c02e85b900860184068857101ce030c04881af01d2168434388151f36205c190881f0fba322451580eb083609a42848101048e27d40f090f9005e328c03f82b30cbe14441ab8bd8820328ac28480f508da09a42d08687102a3e6c3fd85711a161ae4366870517be19a439e8c57019204e2075c20323da02145ec865f0a3609a462882b306a22be2074c5b900860184068801f00ba039c04881af0ae2077c70040918ae216cc5e38a230b424a042028815103e3e6c3ee8a0d1fc2035c33486b9171602441a887e68187018407385b90086034402e801f0b421a1c4098815103e3e543bb8f9b0fba041c42990e513ea078400d80eb018615c42d98c8914562bac9508c210c9a0f845b440c38b422f1c5718a0d1fc21d9c33486b901520402030c05d003e010c07380e9023e106c21f806121ca32ec42989f503c225644a28185018603cc2f98ca0823f047c2d9857103a2195409283d109dd049659485a11ba1047e5e88be1167a1164202846281d303a42d080e7023e1a1c40f87dd102a3e6c3bb805d19122bac3b38c21019219a46d3851a823f007c07380e90b421a1c40a8f9b0eee01745e38ae31fc23e2435c816b073e09a47e28b60820f15c40e8821b1f0e322459440e981ce010c57e888b0275039e8b8805d8086041c05082490ae216cc00f80e901ce01745d58baf0b4210140e9405d849215c408f81af079e01742ea87db0fa2049202ec2490ae2) (ReplayFast.packedGroup 6 0x1f543ed87d11f361684021903f0dce0b6471c81bd0832417c11586630e3d08de0cd804307ba242471c419b80860d142dc8099033606340048365046e16e428892b522aa37c47858eff0a4e2cea11bc6e7083640fc16a8c470b1e165411582371a32201a0dec3e1037a0eda1f0cfc516190f762d08345084600241b288c30faa3e6c1ed8e6b116a4a44469852916210f6e6b98aa4833f0a040338b310b420f6c0219111085616d481f86e705b214d42e088131f2a08fc0d485ed0ace124c1ee808d048e0a340cf802e87bb1b9c81f867707ba1a0c11580950cba1bfa1eec6e7207e1c7c1f783e707e2335c04a8045229a1bfa1edc5a1077628aa1e2c85710c23e543a2823f03b6370a1ddc5090a410b6616a850d0b2a0b6207cc5a3085616d41718cbf0b7e019407c88151f360eea1e0c345132e0efe1478294820b145c245850d015e135c239860709c6041427c43bb9f8a04c21dbd29116210ece1a2834116150e1628489f2866710046ee4207835205ac10342819706037e8b880de8413142411640df80ce082406f8b1917260a041db8333070a2e32199c06716322e4c19984250b6a16844968c6717410cce373820900ce037c58c8b9306660a041d943b785020edc5c54281884a16d42d0828117f50ede21285a1076e2e842b5902a876f0ccc37383a5076710942da85a1125a3e1c0d485671ffa02b491c43338bd2109420285b50b420ccc2b5838505262842199c42521660b8c0d481b917f60cca0dac4290b6a16842df82e3197e20540da8777026202e43b340df8412019c06f4193832a171471c40df8b422c642da8b93084a064c06f80ad257a0a060d4892d047d064e58c83b3172610942d083b705020eec0c9856b224a2fea1ddd29116a10a060918b9301321b9c14043b7a5222d3a140c4250b6a16849488281125a15d47c390df16950ece58c8b9301bf059406f8ea282f7168c21285b5102620547ca877702f50b6605782d882f73e1c120817b1f110ebe30284da82f705ec8df41938ad617bc171881f0372064a1cac241019f01940678224850316d42d085bf102a3e6c6b9877705022ae447f8405168a166c1138065017204c218ec1a9040d064e3ee81928503168439f8d731691064e0c98b86845b06e4116426f86962ae20c9c27f168d054e2d0928680cf019c0a98b8280cf019c47e819281430a0418d40678142019c0a98e47175d0286050815300ce0e5450c89f9057609bc7d68853142e03d42138d7310ae1ebc18e867d0e461da21cac0a100ce054c1ca843116aa2b642d1850920c211321cac15300ce39e45d7433f8d6a0de20c9c15300ce2eba050c15300ce028400f924714f902860a98067067e064c19f80a086a701c455d433f874228645aa90b7067e168428480710cde16cc7ce8bb30cfa0062137c347068227e20c9c9c514c231745214153887e24bc137819302a509be2ad815306ca2ff457c843f04de044a14dc5090ad611a20e2cabf15da2bbc6b98ff50bdd054e8b88152837f0c9c55e415380ce03c2087c56b17bd03c600f8a8e8017043c4978db107ce06fc0e281d5001603c40a94209803e29ca033c88b00cd06f62ba8656833f028c104419390a610fc1a98113032609d482f86c708a5019e033819f037a17a450d8b8304ef0d3c28484231b5d06f6033819f037a27e41ca8a06837b11040b28067033e2e0c28484231b5e373c124419f837a17a420c829b02d20ebc0cf83b313ae09dc19d84c3102a09a42f790c714210ece0b4834504ee27821d7c4050b4217a42d98509052617041688421102a2b2c3bb8f9b1f1240a47f043078842168c2018292837b0ebc2d08bfd037a27dc0cf9290837b2ff4220836502ca0c2c1d78509037a09242d98daf00e210845a341bd860e07243738019037a19f45a3883715950ebe20284230b424a446e782490b660a4c50040d19b9e03421d6c6e321050e1613490c686a710fc08c905f03220e12185c18d24d2214c862821081a316cc1244067803e2734220801f012214240688a6d0616297c2f4806706a636ba185c5a1252201c421085b314de0c2c12440d1884614242dc80431b5e03421cac60903b10e2e172867d214d0df620382bb085647f430c4139880e10ac09c4335884a0f6a16fc5a906690b764718330858b102c33f42b390ae1ec43e490a706d219f41728bca838310e437481c11a350a562128db90fa61f547ca8241052a08fa147c42504e716a49484139857619bc09c41498cde0aec133413982720df446882c482731ea41bf918d05b904ce0118138814b005c00981e48083222c020872304e60106020835f06aa3384052865d054204cc14740a586be33841aa8041014a05240a6828f072a0acc5f7402385be008c08042df895a12e425d8d64814b02941aa835f0cba0a8416f813388721ba4913813285bf3384020828f851e3a02052c35f014907466bb8f53094e35aa09ccd631ae9029602080a519c2079c19d81d0814b33840208355014a053c09c8e81051e0e2c17241398a1a2fba052cce100820d5409c839501360a7c0528e81051e10e437490d907860dcc91d802e851f0b7c1478bb4872b3384020839517c60f4c5e043959e6e3cbc25e8d5a82732fbc058804102720ace37486ff09ba0a440f14139827202c426d84dd1ffa3064159438b89d23b046a284ab1d41)) (q (ReplayFast.packedGroup 6 0x2b145a785a3049f108c14942378b6608dc319806707fe2b4c2118198846f16846e08a10843f373c1258067111608261248193929617ba079c3691f5a289442980f50e46115c079833b065219f43d38a1082ff15ac4514135868a09ba087c66f0bbd037e9348ccb243206340bf844f03ca082a06ac40f213902661258066801b16841bd810f22e2037c04c800d00ce37045984099801a0dec0878067161d0036003800d20320dec003800d021e0124104856f0ad602644f49241015e2faa04cc20901aa0264003800d031a043c09a837b0092037c21592910ad60eec51641358d9a431c6328c091a060fac138851907de40cc1158cd7018a1c7a04cce79001b16841bd810f01be10ac00380490b6603548b882090ad6003409a8099032606a411f81bd8c721e0a04cd29115d900361bd810f009208242b5856f22e203542d980df000e003404c81950b8a277c03d8ae881332bb404c89e2801b0dec00381e7037a00340ca820b0b8a06a44a68a28801b28b4441800c826b0dec08780490ad6037c21585b3000e079c20881351ae508261bd810f009216cc2df88150c7203561bd810f01be10ac02485b30a8e08245fd86e903520b8c11f856f1f2a1f4c10f80d5080a093a06ac0d519822d9a10fc88d08261c8c92582a112fd08261bd810f01be10ac02485b3000e45c4104856f043e06545b484051bba07140c981a9047e3e543e9824e843f15ac2d9854701aa11145b14209885616cc17185bf0372207c28e8b5e838b17144ff41bd8ad234820c9c0ad257904d642b88611f2a1d1411f80cf9f2a08541208245019d043e0038193049606f4003810f026a3ee4587862f038a170c2808111081904d609a824b037a001c08785a102fe063410f8209049216cc11b85ef070a170211bc815103e3e6c3ee9295084208da10fc9e716121424210834f1b5e113c5894135849606f48e38b0b13da01c41a685b3250604d20dec007021e06f4104817f043e001c7dc859d0b99087e5bc8b61000e3ee42ce84250b6a1112104c007021e063422741bd800e043c0c69235000e043c80c85b5031a39e4227824902fe06f4104856b00e228b2104c5b50b7e204c7ca81ff98ce2f1a0dec9fd04122d7a0bfc43d031a106c10c836d043e48cc8cb83e081ff17bc2e08509145903565b5856b16d9033609485a3084a16d41a59295116a1f4c3ea8f950eee3e1c120928d00ca056c06a80cd02fe03fc3ac8764836b17c437f410f821e06d41258b0e836b043c561810f037a1684182837b000e079c0da817b072a2ddc0038425082216d42d8856b0aea11240ff88150b824a0c5b9869f015e0f1461041ff88221ddc7cd81ff04490e56501856b0aea28e422689fe82f7109420885b5042a16fc5a282e3102a1ddc4d8817b019d06d608781bd036a0e5492d8b6b0ad615d45b6844d16cd0e5650189fd0ad60c9e1fd8a38836b10442da810f037a16842df88150eee3e6c112870902d61ae40da925b16d106d643689fd036a383c4fd41bf955a4a442108c7f1555043e125810f072a168419385b3037d113e81f86e719b21a2c342812d012a46a437f4395821e16841ca410f821e092c0e2cb3b0ad606fe9418b3c821f043c93185a10b9a4a0c0e2410fa4c64a0c147810f17c106f60de85a108a6113c2da85bf10263e5409192830492319c63f81be889f06f4094844f0b6a168422985bf10263e5409192830492319c9318c7f16bd114e0de844f08a62b142b58575158e11345604453824604a494182490ad6498c5b5444f88be06f61258b0f024606f41258c5d156615ac2ba8249155e113681f86e7089e33620dec24b089a06f4552444da38e113495085b308a51136208824b1616092c2d085e1161210842268453a5060922227cc47025911362d98292881b1a3489943679fda2c3a192c1b90bad001e206837b00d2490c206837b00d20d9c003888d064a0b921b3c40d0bd216cc00f8367078216842e088131f2a295c6338a86888b24b4633440d86ce45c400f85a1081a2a3c212929114cd103600f8a56833f010c0cf43eda37a20521f2c4a51eb50f8636388ec87bb10342d18224878314244e6436786f6092c034d17100d108de6b98b0880d301241408067003e2a3c034823714ad096632f82b6846f085421185b3068a054c2b585a1080a230c49687d50f9e08fc3bb89b1019e292a034ca8f184601a411b856b153508de1a2815280d3108c2d985a114b20d142028068833732b41348258809301240cd85e906c210cc7c7419b80ce0a040248237167a0f042098b790b42066c1b380c924d22bf21e0c237033d0d9e20682bb085608547e2885710be21843e487ad0e8a0d9c30c871d04490ede2d183958b6a0c9e31785be846f0fec02441bd864e274a0cdc2bb068216246b9400d880616d421181d9001a1f542d88f950eee0e547c34099880a3772024c09904920a040338b3d03362f840cf804915f9066e215824917c20d140cf8c0309fa017a024c3450856100c02488b50892140c0b587d303362fb20cfc01f1539066e0578f950fc2083204cc28100ce067c1a2819b013216841dd81bd008640fc16c8e39080a16841dd85b5068a108c37284490a06184c2d883c0837b00241b28e53231d02660cd8043068a108c04c80090b420eec24b419b833608dc1a284231562100c45a844902d6) (q (ReplayFast.packedGroup 6 0x2e0668b7701a204a406680050292066406681290292446400283fb019a04a40a485b5001600340318ac700da05fc281816b1b062b020a4c00d157600140a489f90bb2498c1404149801a2414002812307f61c8c5ad84570ad60d6c07c82808253001473c80cd000a002c0068b07154a05f40bf83fb162503360028e7902520334002800b0292117c0b6414993e635cc42b81491f2a319c3be8a2482db2acc31985b307f62d02094c0d102da0334002818f025206661fd8208825316d400686330251063e06680051ae621843e885ef064d05b62cf80cd000a002c006816d07f609242d9829a82db274c88c89ea82930fec124412986a62762031c5750ad62bdc3be8062822716d41f685be81b7105c93540d19cf20012066ce950009018e6c180af123e083c00ac15f03c9001600a800516d1009e2d985b51665001600a800b166216d40028071145500160068015175e002c5988005004e2f840c980cd17bd009e01380f3178d009e029821508522ebc1b484070b9e215c3e482bb17263e040319235039a05b200ac0150226009c20284250b6a066450040278252001400a800d16ae168401380af01b62ddc36088bf21ea2d82013c00d002a2d5c08985b5000a009c5b880d116ed04a60068405022616d400a800516ae2de4015819316c20bac5bb40db831e1fbc1bb90f708e6036c0e1411380160054587410f89161b8416c4027831e145c01390f681e7073c7c040d1984e15d40688860802b0054006800b000a08c42d08b2501e627c408790250d7223a445f8b28821f0d245928b3b0d82234c2b18c0d0ca903ce0798053831e1fbc87b805301b617f40e182b881e72c942d08b3b015a43d4108838f165103463e89280802b08c40058015167903360c79234802b002c2d98631001600345928005002a063c87b82eb01922ca41e68d730696043a00ac2310016003400a8b3c808f10849174015964a064c59d4005800a002c00a80470392044459885b501ea2e4c21582410f063e6c28d4047802a002c55685b5157e03340058015155a16d455f800501ea0444566842b037a090200ac015008e03442da800501ea10941208f950fa61e0c3bb8f8902d6204c09480f3001a27e42ea89fb21a607141eb824881e7011c00280f30222109420185b501ea09047ca87d308921e1c3d987830b46329421d82810d321daa079c00b161e002c002800d164a044408980f2808f001407a800d008e05242da842504823e543e9862107fe11241a58f9913a905260058aa5008e274c1ed814910c60ce455341498b4206fa023c0470b6a001407a842504823e543e9800d0c420ffc22481110269011e0058aa5000a04440234099815a121a002c09916d2002c0028099029203bc59885b51456034c94f8d850bc602cc80441c996d22cc42da8633145505260058099155a16d455f8005019b01c44ee40998292002c00280cd02520d9c077800d164a2c3c2d191bf0eee1f543bd87ad1b3204a4201834919ca262404c83df05b60e1c6ca86f3222905260028a01019a0a3c005800513e1033600580cd1562142456184010692168437240cd801600142d089d30b9a2752002c1c9019a00140a48b690b6a2e4c2158207015e0762103c5350c8107260e48149019a00145b4820725062f82103c5b50ade2f6405791150dd22f1c21481d9878a35ca0e4c149019a00141db8b688293001457540cd800a002c5984005800a03440a480150b6a048c487821f16990056068828f0291001606880150a46052400280cd18fe4a0c88a8b790da2337c5b040cd801a2d5a002c4030b460c1421285b5042a048c0f380cd069609fc45a87d30faa05e40b78f950eee3e1c12091bf136200120a4c2311585034600580d10226002c0068b25161e03ce04c87d51632158c0a44047954e011c0ec40d180160344079800b161d03ce005929118fe1952023c0470fa903462d18ab0812714640224015802a2f7c00a800d01a2024c3bf8863001a173a068c01515d5024e06880f280570f3419240158126452400a802b03922ddc21291e102fa1dd43bb88b51f2a1f541a28f870baa2d340d482e716c100ae0068b570b6a003410385bf0b8209fc28187d3177a2edc7ca856b1f0e15745df401595864524112802b002a45242da85c104fe1f4c5ed86131f2a1f842924225801a2b7210fc3450529081e20185a3102620547ca87771f0e081c11241c98462024a00ac4251026207c7ca87dd1f0e17548bc81a90029024e00580930392446459d41c980162ac2089c3b30cf103ce8f08b5481a30f745ef817d175d02660ec8b188127003459240479f360f6a015c4250b6a0ffc85985bf05c60f2c40f81a9079a1f7400ac13505ce188a005c00b049610c2005c88b0016005495a88530236045404985c4802b002c445824b06ca05942dc8e69087e044c00a8510804f063c2d790b90a7a1b2487e400b81a2373c7d680270016092404c824b081616cc2d083a1173e28dc5e78bdf084e0a4a013c24b00ce373c00582490b6615ac2cc80d11b9e002c124856b0742092c0b283650cee394c7894017a54e072401580170316011c013400b8016034644580d1043e092c11b843f01e614ec5b540f39116087c1258067046e01c450189e3145a101c1098fad01e6289211bcdcf0496019c1ff821f111609242d982371406) (ReplayFast.packedGroup 6 0x9c568824f13c1002601c80dd042601c400580050bd2064c20585a119b616cc515850917be2e4c4bc85c12006204c40a866d0cd61eec3bb8f9b0b022d6422e870902f205bc1c180cb0d7a00245e38427019a094436981bb0b0d002600280710016002421f9053038e063c83e81bd1e590376038802715d500e6024803901ce31fc2d985a101ba0ffc01380f913e203f407fc5a10a120d3c23785c081fb2aac210829281f3039c63f85b30b4203741ff8425052616cc1ff802b032603e451240e781ce0372078c28f043d039e2d985a107fe009c07389f1069e03c42378c3a81e3093c55340e78b6616841ff8425052616cc1ff802b032616840738189146a17042d983ff005610942d0892d1f0e153401986e900b9039e01389d713c6276c0c1818f0a06277a06ec07101ba01242f4800514ca272422f8a5481bb012403880dd18fe039a075c0fd201d039e59885a1145614241168bc681bb01c4021c5a101ce28aa013c049003e009c01cc0430491009e2d980dd01d600e431b803901ba03ac013801f0b42270423d9291079a108c4e38c7f138500e606e80eb004e007c07885e9003e16842d983ff02ce170440f87dd01ae29cc2ea8039150d03c606e80eb1399037601380dd000a007c0b3811f1d46295a06ec009049216cc078801f004e0ffc1bd85a101fe27c428485c1102a207c7cd87dd0e12295c06b86b9163242e463f80dd01d103fe2d08009049216cc01383ff084a00ac149802701f3288c63f818f141e4ad40c140f1808609242d980270b42064c59d842507fe196a013c04900e2009c07880eb87fa0012013c07101e2009c1bd8071000a168451580e7222a3ffc0748c7f0de6037485c40e796620eec5c9402780e21684021802701ce010c07f824881cf01c41bd85d28087010c004800480e3498c073807081ab109c1284071a48e03ac1d080eb000a01c45208a5f18ba23f44e1407181d623f40028a6701d6019c002800d043616843378d7305760d0442b80f90c9e142403880d50b1616cc33e91fb149a1e143788a4481f326f410991fb22f6271a075c72308660464300929307f6001400680f9020a29845298a8301d629ea082c0050ed219f452b800514ce102c21585b5042a10cc15d866f1ae60d047eb885710be1ebc68491fb0e860c6407d82870d4503e60028a5114de29dc52f80eb850a35ca067c07303b902be8dc8b58815303ac228809d82e605dc576408f8a2a04ea024ce95003e01245478049000e007c5408049003e023c05485b507fe067c0158c7f150d023e00f8049013a023c0cf409d800e2a02047c049003e052405484250b6a048c1ff8a73005622b45438193252224b40c1821f068a1ba454d8a671f0e09042808503149633b406881a901ea2a5c35c808f09f6456404e848d033902a6024801f01510196034806714a50126005817f0009002e0029243001500b633380c480170014016800b0a1a02bc1af81be801700b403281090016168c0028523031e104402487830eee3e6c6e1864d03961c2a024c1ff038900b603281090b6a002c2d1802d019e151c02485350ba61702016c0650212002c2d18535019e23a45e3802d03d1033e091800b021201945c98979037a03e2032c16d001604242da810d02460194067815b015e041408781130ad644640248bbe8227267c10f8b9e820b10942018112819f042403284250016100c2da85a3021a079c091852302f604140e48281068a11243e987d51f2a1ddc0678f86839310942018213031e072410f88c313621f520e4cba1024a2e2a0bdc10d02b715f42da85031322087a032c4250016100c2da85a30426079c0918ca51d7217044098815103e3e543bb8f9b0fba3e1c8df8f8920b201940ad803b017205ec18481830c9a033c12287c90d76132c1d3836a82f720543bb8f8910263e547c38f9b084a100c2da85a3039219340bd8529019d05ee21285a3039205ea0dfc31704b23fbc135902c821300141af8005248600140848b31000a042400581bf03b216cc0248b3b22322c920eccb19167616c446141bf8016001408481bf1632108c2d18005068a22d4676805f039705ac35c86690a820bec23880c5193106fe2d181cb1c7215dc3ea88150b8216cc0df85d5164906fe29188c3037e2c5a0e5c0050eee3e6c1778f890c9a408463841bd97b215bc5f04025804a06f20e4c409102a43b440f41138b46044c0ed82e2838b2f7c0828be0837f2c744748b1a837b0a34301419982a20604085c0d10215002e002800b02ff0d84930400b800a05fc0058aea831f1ba417286830d1205c48ac81b48307168421285b5042a0ffc65286e50b820c2440a881f0f4a3e6c3ee90f106fe33aa005c00b031e168421285b507fe00140b68ad1068a0b4422486130fa63e5402f8ced047e19a435c81a9021e0bec57e818308721ba41ba81b4831f222c558400b95ba002c0b68049000a03440c785a10305063e5fd81cb05920a341294183884a16d44968c6715c5002e002800b156105fe1c680e5083a08bc0c080ad030600120b6d2430009011e1ff804682cf0f0403040e783ce039a0a4c5a100c104a61408b84821b0b3c002406986f601a2024c37b009103760b3833e81a30374123401f83ce007a066c4270769018e1a282e0801704340334005800a10cc031800a80db10cc031c7230911))))) (q (q (q (ReplayFast.packedGroup 6 0x3b60028b6481d7001458a40e7800a2dea06fc00516dd03760028af081b3001457040bf800a2b5a05dc005174d02de0028b96815f00145f7401d803a487c1a880af0c7e11e48a980b6815f007490f8351015e02ec17a826d07d20a2421a83c30c8e02de16580b681770d443ff401d803a10d420e82c3043240ec1a8921f051207dc09640b59a96118475f401d85120074179835105060ab405f813f1ca100761a8921f05060a241618111017e007490590871ca2075c13591170c2e0ac2057c2c30e763f62050c403225e442a04bc721012e10f438d409788aa49e2048c26908323f440a0915a811b0f9c8b5407d800a2e8a016c123005a0064296818d04920dbc934838d0b7501be0028be30057001491e8bc1000a01f491e888b199a048c037802b24860232015c005080a2c0c55b8ae70b6e00aa046c005198e02341e68b2d051e2d92046c005121a024458a406f911648f403e812300de022400282cf198e33340208123011a02445808581064502462d4840520b244f42ed8c450fa61f5435e86bf0cd61ebc12287771b8605bc0bc83830f9202ec06c875309c21e8c26780fb068a1a04050408d800a333400285a9198e101458f8b2d11860f341b488f7117e1f4c3ea913d04be1eec8fd80bb015e05ac0bc831d04a101f6002888b247a048c03e895515c22f1459385b7051e087c5ae9243025101f60e0888b247a048c63f82e500fa01ba044c00515fd01f64e88fa5011901be00285e7199a01bc55b8ad7159204d433780350576098c10b8c1e80df00142f385a925222c545bf8b53123616dc10f406385521bfa01ac215027100ce6af85c7006500c600b8d4f003d005e6a7800500320924016806f002e1b9c94180310bce000c22487d51f36018c01a804280c7001403e403588921f547cd8063006a04a2031c005042a309c5d2813900c501f65ae8c2716f901ee3378b08804704cc011807b020212c47a2407b897a3cf2018c031000a3312037c00518a50176095812f026e34a2018c005145e281419e8a14805b006412483fb003209243738019049200b41c681171882070c2de802e805b006412486e70032092403e802d034608d42c785610bfe073c24884f5083a16747c580f50466017c38f83ef083e00c400f402d803209241c6841d00de070c2b3929d0bfe112c249802c806300141a7803100f6197437c805d0d6e19a417d804480f733e437f405d800a01745808c8b19ea1f4c2c185a51f2a3f8c5a1405d800a33d42c185a51dc22d0a016c18b030202d200cc019049600b402e80df003100b602e8019031a086482f92691f7232cc2c882c3087a0fdc76c87eb01120bc401640698b4a4a4202ecd4f000a01a400c824b00ba2eb403d8e79176901ee0028a1f069e00142108b2718ce3e543e9903080d3006404b806880e30014018406980ba007c00c824b000a2cfc002840b0b6e00ac5e9405d98fe00666a78005003201740948a1500cf00140fe405d9cf2017403381690615019e00c8065800a2f0202ec005003201740fe805e80bb001450f8b27176a0d0c3df8d208033353c00c40478cde2dda00cc0051746006402e84231f5a439442981a901ea017c1a180491906011c3e987af0f7620243688ca10cfa429c0028bf3201a2dea02fc005147501760028e7917c501260028bd2803300646a78043800a2cfa00ccd4f000a2e8c02180191a9e16dc2058ddd000a0d1410a900d250a281406481390cde0802021c40b0032010c0068425069e11243ea8f9b184e2e7a021c0051a9e28ea00ccd4f003100e63378b688033001400c8e79166900660028ba3000a085400c80f7085600e460e8347201a2dbc15d866f058a1e0c3d88243008500e6215801901ee085401c8e79000a102c5f3816516de309c15d866f058a0aca021c38b179500e6002801901ee007c0138c2710ae3e54121842f17a5009e0028bf2803f00145f14019800a39e4517400d8b6e3772005c18b041900260e383c6800f3e6c3bb84110ece193461089b10196182c2684005800a001c005800d087a3b647ff91150d1a1bcc13a80ea800b01240048005003e006400585e90b66009c0048cdb18fe2aa44f583071641007e0248009000a002c0048027003e2c940768a80804f17a400c84250b6600242d084050526286a002c01f000a2a0200cc00900e20064591800b003e29f466d80048033012400480710b4216d40058a190a12117c2e08b55102617a47ca8c6718fe2ea2005c049003e0024033800b00320a0403280050bd209dc4f8401980120a04005807b00120a040058019004e106403485e900120a0400585a10b6a108c1a2892d02a6234c633856b0d72288c9078a36804f002c004828100f6286a00cc5b5001a001453083331389002e02480710012019c0214009803e00241258038801300e4445800b007201c40138009069e017412485e900320d94284877080bb16cc07f400980122732013c00b0012009c03889bd1482024428484230b424a446d785e9147d002e0048071151d002601c800901ba084c2d0800519b60ffc038800b0bd216cc07f80e7141e108c1a288c305a21f1c469805f116a1f4c3ea92b50d7e1af41c483830cd605e40b787bb031e1e9402e82bd019a153412840e780e2002c00285e90b6603fc0c98a3681bb01c400580050bd2168466d83ff0b66) (ReplayFast.packedGroup 6 0x14443968145029e052433b81bd1e023c6425b8d57029602520a7c3fb19a605ac10681450836003c288807501ca0e4c0cd41458086007c21280891b86100c3bb87d5040e112203ac6e72072003c669800d0e5a14441af8355029e06f403a40958dce40e4669820d03ba061c0cb8127106501d67498d45096e3b02007c6e7001e01d43448683012a1bfa08ece491cb6000476340758dce003c0538cd311b6083481f86ff0d960e5c7d5811d00460fcc19581450bda01d2007c1990dce1be40ca871f07de0fc49278c350cb233f40074195a07e06c2053ccd3041200940ca800d207e1b9c3968677038a1bfc365822b0e3e0fc466b8045092217b410280a6838b40fc37381b10e3e0fbc1f383f1229a335c12a41b18cba08aa0ccd03f0dce18ac19b83ef07ce08ac8a686fa82af055c0cc8da5075237220ccc3ab03d1055e6d08dc4826f15e4006407180e2017a045c5fb0a96152470d40338066184202dce150bf61534784405981160032016c05b005a4084260862911520a6402c815700bd016631480592042120426085ca80bb072c13081370361016e8d880591836016c2998629115206da02dc629115214dc0db402da042130431488a9053232dc02d805900ba048c0308f11005a421a09bc2610d2a1a6c78e405d853218a44549021098236aa02dd021098218a44548299038a016c09b819900ba398a09bc05b2042130431488a9053207f40e881371df207c4709419984ae078a02dc1c52042130431488a9053207e40cc8dab00b6095c0fd81f51bed07e681084c10c5222a414c8dab0532016c09b81fb1cd5016e02d81c5a042130431488a9053232da02dc6291152078c02d81c483a318a44548d38838b095c69641b7842208b20ccc19903f6123a011c02309ba00320d9c1b30d361a7473441b39cda1a7c75541999aea07cc698407780ee139410f849480ff019c02f8bfb0a8e222c446807f213206646ec8e6303f239aa0ccc29f03c5050e0ef81631c3104c6012805e824301c48fa805e8223019c032409d83ce0272082c0fb079a0422061c4db03a20032057c0a7001900ee075802504110036006872308ae0d8c1ae80af007603bc33b81431b2502be05792290e4e00365ec80c3001a02ba061cb99049a02ba05cc6fd02421c02054c0a901f204240be81528153071408280d8807702a45b8400d8e421e7439092110e42101421188c30fa628c459b8f9501ee003411d80c3049100462d485b7084a085420281110892066467a8ced0fa61f543358f95048a1ddc11f8767036e06cc05c803b002204c426584e7001a0b0426f87a50f6e1ab41c1876283ef101420780de81bb037407f840301b103761ff840901b9034e09180d283d30ec46d140d381a6039a096c43d025a0b720eec41b04320db47e586f111b643643258665012a003c1cd41d183a207a40ee81f71ad906c678c86911e35034e02f80d3011102a651880d315e500860d880211baa07cc6f7409d8152027456c422d83c6018210fc5ab22e9000631d800082db0f441e98168818305b41d08217041a373c00f92830182018410f8225884601f210fc34f043b019410dc3d31b76009a0cfc677037a39ba0c1c347099105b61fd819e827f446407c858d02d9028e0c180a3027d067e10680651b9e0184956824b0112007c0cf8c90820b05d408242179116017a106c88b0413019c02f40bf825202fc8f0813e81af100c67380d6840f0d1403e41ff87f2022403e834503fd08062d484050e1631cc100886302d61f7446182ed142605da100c5a9080a1c2c639886302e61f74461812883ff09e403241fd9c4235640f88f2c83ef07a42518d7a83d307440ee84b9094235ba0eec4bd09760f9208cc721023107460e88f53097e12a47aa41db84ba3caa0ecc4250331075e0fd8e0083a703e40cc81168387077c8c0851f05a906662029066832316dc078417f82d631ca0b3c345033e02fc64881288293052406f8345031505560aa8d1b005d05261a0834b016d050e3378b708223109468287ce821706f476540e3898a0412068c66f1585028e0bb858d025102460b38579029100fe1648090801f09c4007402582fe028c1af819900de0d7c05680a3083203441348c51246e11fc04185a7059a038c3388025028600fa012c15703a6009408540d1815a034415f850d1b060a340c8848d075e200a051c0ad041e03440e180a3022201040c88210822303440e681c30146038c0e781510222084402a82fd05f2404c7304199871a02b4072841d033208ba0e5c21d04c21a643508f82839304d4633816480030eac3558c5b0db600048874007800e1f32002c0050bcd07160028c7c838300141884041800a0102030c00500c106fe002857e82c700140b141bd800a33820d1c005198d067e0028cb8833b00145eb4193800a29720c7c005123506360028a6a831700145a94189800a2c7a0c1c00514f105ee0028bf682ef00145c8416d800a2b9a0b4c0051759059e0028bcc82cb00145e5415b800a2d0a0a9c005154105260028bd4828300145f3413f800a2e9209dc00516fd04e60028bf4826b00145f44133800a2ada097c005165904ae0028b26823f001459a4117800a2a52089c00512a904360028b5c821300145424105800a2f0a080c005178903fe0028bb481fb001455140fb800a2a2a07cc005149d)) (q (ReplayFast.packedGroup 6 0x374a040d27d080a3e543e990f280f7020403d801511160d7c020818315862aa43378903241a2cea040c88b06c62cc403d804111b2222c00a80410102023e2d68fb3029a0f52040c54703ce077c55583d1035e1c84714407b802a222c040808f00f605ac0ba8b3b0d9a00541cf82a503c501ee00a8411067601ec21083d12572110a03dc35f1116010463988d900f5023e4458363166102064458063167600542b6888b06be0204885877f10c6023c7e28b0681030054445836306be2c2c0558b22802b010446c801480c701042d590bf008100560018061015a0054031400b814a002a00ac88b041e06dc040801480f3352c74c80bf1d4d018e0018061015a0104445820f036e057c0f2807900c62012063c0c71ae235f40548d66818f031c7a380e31e71031e00680bf1eb902de09f8f4a80c7143c020403986c60d7c01c40599d323afc0068d4a807f066401f8e91014e3a7a01fc0f7018e3a2a004c01f007e017c1a78089000609241048c7f0dd201641d28c5d0022018c4298ca1038e002407a84f50cfa09ec11280890b52100c2248ced0fa61f543d787770636370c094838902d9018e04485a900be100c002807d0256112467680d70faa1ae40b5821100c60c4a01fcc7f00b2000c1d2804100de2fec05b803f029102de445800500de0104044807f04e600ea03fc40321e60a3c3ea8011090a04ea02ccc7f00c202240018059041201044458075000a09cc1b8814900fe04ea03ac0b7023e04d421589310f063e6c2428fc501bd016607e80610dd2022403a888b00be214c03b811101ea05cc2c08d1f0eba1ae464c8059020a04f203ac0fd00c2000c044818d011200141e98075022604440948191020106362d4811f000606aa07ec08901fa007c445805f00ee0f643ea87771b8601840b9811081fb0634044800301fa047c002807481fb16a41d281ab1cee01f41a2801103b203f40b981008357045c05b80ff1c8204d20c6c0890412000c445818d022e02dc09a811f0f7a1e0c7cd8fc50ce6037a0c6c411000a39dc22387d50ce60524075818d066a04ea0cdc0f300b2080a016c0c3005a008a0b4c0ad117a054428080c906ad054e3918070827f041c0548f6080d701ac0cb81168213222c02181ab009103e607285a681b3036407c81532232042206cc027027e03640888c1100be1dd44458f9502d2000c080413f827e009a0ccce9b1d1a02e4755419780d605941e780fe832b36040838d68809f013c84341698256319c0b44019803209220c9c34d069e037a0c3c347172501de1a78347016d0136026847d05ee179403b4183a4ce01020b6c25b02da3ca42a98f3282db152c0ed415b9a7239f40f88dfa80d33d5c0548f40808301044458042808301041b1815b02da007c215806882db0d6403e415b86be039a020c88b06c60d64020835f067606f40138c2302b6037c00283f919e9056e44583f9003e00149484155837a47120a7c411081e2b0a099c1331d3e3adc0548e90828b3afc74c81071d8904ce09980dd020e3a2a099ce9d01723a3a093c0030275003625a800c821f12dc006410789660032082c507001903de257800c81e715cc00640e38952003206ec4a70019031e251800c8183128400640bf893e003205cc49d001902a624d800c814f12640064095897e0032029c43702a900c621292b08053048c0184017842a0df2007c4ad0019000e6698003001e014c02f8061012a0d3c044811107f209e2007c0c100a6000c02f8029069e1b9c86881a9001e0fec00b88e901ba068c22487d31f2a010c11d80f7250601f2014c0c100a6000c02f800f07f61b9c941834f000a025406e84490fa61f543ec8f950eee3e6c3af80bf014e00a407b812b184e056a014c005069e00a40d481cf047604bc0958c8302b500a6627800d0a0e00a4042820e814f037422487d90ebe1f4c7ca80a903a601d407b823b030606a4627800c80eb01d40954095801e000c02f83fb0062014c941834f012a031c16a800d0a220194283806107a639ea04ac1bd0cee0d94737407583263244099406b82da041201ad253056d000e9418035004a01f44458053000a003c373834500c207fc001821c80a70fec00f403580a60fec445811f029202dc06f800f01fe00d400780411cc5014e00783fb00a601ac086818d07a6052403a406b91160014007840500fa0cf403a84490faa0ba4032405387f6052405681e7001e01043738053021a03cc04a83cd01d9014e056807d1116014c03590f5025d01ae19e800f00d600d4170406b815a43d40b4405380fa0aec19e80ad03ce003c202888b00821b9c1d28095079a01ac0958053051e0362035c0a71ffa0a5c370856721fe163c2cb81cd0172404c03584fe814f02b402082ad01c619bc12f9204812b3be477d8d55037e3bd47fe82ad0f82306400684b51de501d603e800f00ca0b84073400f99a60824669800f07f61b9c94180a70e3e0fbc1f3839900ea09a40a440758dce029c38b871f07ce003c1f7839d0df21b341cc88db1116025403a800d2356041c15281b6814f003c18a4095a46a003e669800f0412043c669800f0412222c3738c47207e0cb411580758dce13540e18c4e801f4a0c0b58cd307f608340a28cd3014e0834104800f0dce07740938c250cee0712007c0750dce40e40078cd3041a029c006816b07f6) (q (ReplayFast.packedGroup 6 0x8602286f7011e001c02f80ad0cb2197c32e801b002a000c030911d02c6077c02d8149025a10f4010804080b7001c02f80151352016c0ce40418dee0c0418f80630081008600d80450dee01cc047800700be02b400181df02c6018410c809b0cb2197c32e83e907ea00840ea8091060232bc035808b1c490246003805f002a04b41bc8149193626a40488e1680430fd41f4800700be00540b08c05004204b40a4408f800e017c056801b011b0f1c21c800307860dcc06740738dee001c02f801500e600242168f9080e70114003805f015a0184022800700be02b437b808905521be4039808d011e006c0848093013a025c075409d808a0aa437b86f9000e017c05680730112023404781090126025c04e809f18e605ac0b9839f0219027e064804505521bdc37c800700be02b40398089011a023c08480930d3e183c13283030f16000c39181571f4e447404580df028e028474d409d8b52104411387750eee3e543ea80030e46319c6448134812f19bc169897081271834704408f8112006c09780ed051e1c8c0b2408d800e017c00a89a901da03ec337817f004101ce00d807320220e7c4b280d88077001c02f800300de022400d8055007600440c580df031e04ec2db83be8117001c02f80151c26362416b8e230cbe03cc09d405580363f1442b8f9500aa072408f40558036068c139404580aa001c02f8045011648e430b801b000e017c00186710bea00940c2806100d6077c0b1801d1a5d022e33b804480ab01149238676808b001c02f8015055a001c02f80150116115c02281bd0dee3b240db80550cbe471c4739021011e39bc04683ab1aa23bbc0068eea811b03b41a081768117001c02281bd0036017c00a808b0dee06dc00180550cbe19644469021018e3fec88a8f810292050a045c155008b18749238659008a001c02f801504fa00940308009010b006c003805f00d6042400191c8808b001c02f8015083a03940ac8151011a0bfc27682c7008a1b7c38f407b8356047a034c9e500d101de371922680d3045c03481348087006c021845b0271019e003805f069603b4032c381013e00aa014c1490051012600d800700be00540b181ec8053001c02f80151ce9004e4258013226d006e0038216802304c4003c011000e01dc0444011800e491c0de86770246088406980ef1b25001e00f806700ca110409180110472012400181230036018400c808908060f348e887d50eee3e6c3e987bb08420da410982490c9a308462e8dc30ece09143d2866b02f205bc065800705821ccc26584f703761b4c40440078eee1d9c0658dc302de05e47cd864d0d7e1af42d487bb06d2084c06680d50aa21b4c2a780068037006c11c807a803700a400f81230006092400d81af0091006e0338029007e26e40918003049204443eb8321069e006c0cd80490086108419786d11942022c10d85af0d061a240b885410a7e11c4049403f83ce065c1e9803f025501ee01481230021006e091802900224394001803f03ce07844fa801b10a501de904802880ab0ab415a805524f500a60918152803b02140ad81ef03ad004602f80670006092400e8089003e0d3c032801100850076001824900be019c014806100f60d3c03b819300d21074074801d21121acc88a407b80be019c01480610006092400f8081008500460928c5d002101c604a800d1e99014e0ca8d7e807b19dc0634031807a286c0189171145500c602f88d9144601c44f0803d1436014c4f8887b00be000c51c828f0b6e06e450080f10062283c0b5905f012d01c602989f100be23640388a22807b102c02989f1042a017c46c80031a9e288c51c89e106d210a40dc85b70b52049451584330e4a49c48ff86d1082a28dc5008e530d8214540be870d10ae217443087bb100205743e487cd0f721d141dc8559017a0aec1c88229007a1d5a029c05f0e42014a038c4050006092400c85b70ca60182029c79d00bd01260218049007f45ec03d800901c201c4429811b022a0eb437482e5030a14e4029868309da13d43648477036a00fa045c08905be044203dc88b041201944458fad00c2000c1248465004d01a60a0846501fd018e09b80f302f5016e045805a801f0aac15183308003018c03482a90002447404e800f0df20a8c03d400f80c600047b8800f1e9d0276797800f1e4901ee2a386f7023a3b22000c06300d20aa488e85471dbe0a8c7778f311efa1bdc76486f900023dea034c07b00d2003c0608f3880f73d9c7a380a71eb9018e05280150296134c15484e90546051c04e807b115e018a052c4e90162029409f80b701ba3ce2052cf471eea02e47ae40a187a2429472b409d9d2602a4750408f9e623c940068d5a80f73c0478380a91e25018e7a38edf1eba373441e8eee808f493c1874041837a38ca01cc1bd18e50056020850f0cf600e4023800306c60d7c00a818316da2f94577846b0efe218c01c835f00060d8c7e28b6c808f00e40018183008223645f88afd0006222c01c8459002a0cec05083d117a100e62a3888b002a079c02088d903be01ec0d6835f0cee00e41af809d0cee023c2a3888b002a079c02088d903be018c03d81ad008e380a047c08f0081011e93e87830eee03448858046807300e4701409d83060cec00a807b010206b42a3801503ce222c1b1804111b2018c0ef81a1013a) (ReplayFast.packedGroup 5 0x2240a785a9037a1c2c42b8f951262049a002c01b001e001401a800b03ce000c0088273001202240b1894d0039002622080090006004400d800f000a00d400b801d83120aec337801b252a4a4440687d50b4a03241338b3b193604aa00bc66f0006002c13f894d0fa61f540d481ad0f563e6c5fd80bb20ae005c08040118036003c0028035001603ac0c5813b0f7e24c2007cc7f000e017c01a800b03ce4a0c00d800f002a19bc33b8142801f1104005801b01d603b40fb83d108b64a0c09d400b80c2003c000800700be005405682b70022308c8d8800a8023001c02f8015015a000415b80111832002e003805f002a000405682b5004a004433b805d037a003c00d801d01320a2c001843d0016040c017818124690076003805f003a05242868020804b001c02f8025000e19f4000805f002a009c05682b7056a1a3412f802d0a0206f435288350f56039c30c807c804f0074346814880430004003805f002a3c646ab810f1e01003e007801d0011003e0018061000e017c00a9261001e001c02f8015000202b40378c51029200ea007c00700be022400d801d001e047c032805501d5003e044801d0042001c02f80270056009400e8135037203fc1b48429000e017c00a8001015a0ad413d82b701be003c7e2402781120074010800700be02b4000801518a2009c01480358696039a014c01d000e017c00a80ad000231442d4813501be3f1442b88611f2a1d1412180f5055e0324111816b0421009e003805f002a02b40008c51003a009c09a80df1f8a19bc42b885f1f2a1eb43a1824301ea05a2013c00700be0054056800118a20a3c07340218112006c003805f002a04bc0b2802b00ce01fa00ec0071d2a017a007c8571f2a1eec12183b901ea1b4415780510069000600780010546008400d800300c2058c0ef801d1a59003e0008289074a009c007814900020a74003805f002a38f41518e751cc634dc37c80371cd647cc738400f80020a740078009004f009c003805f08ce022400082a30c2a078c0b58038804f0184010c00300020a8c32f80830cba001c02f9235000e017c0128849037a00f2000c001008a006c003805f002a02b4154800300c2009c923800f01120214921827d00ea19a4100400f800e017c00a841d01f10006003805f000247d40108001001e10d4014400f808a008400086590cba01dc01488e3001e442408540278dd20232010c001008a001c02f80ad0cb2197400a8021000601240a4843d077a04b2010c1210003001c02f8045013602b432f82a9002a1be437b8073011e008406d861f008e06f433b865100c2028c0008027026e3c4c777830d1ef1)))) (q (q (ReplayFast.packedGroup 4 0x3c01a80788083008426680408087010c26380208087190c0018ffb041d00c60048030808347740db4009801200ba01fc009001500f6001911c8077014c0388f77021e3d2201cc67705520aac2d34037801e1c02000c04d000100d67e48000805f2194000402d9efe0002015c119000100a69148000804f0934000402591b20002010d0970001007e8fb8000803b495c000401b8b56000200bc50b000100463908000801f1c9c000400b8ba20002004c50f0001001e26c80ae800b4a5c000c00700be0014004861500060004005801b001e047c01f8010801f001c02f80050012185400f800f0816000c00583d30085003e00180050012001c02f86150002002c07f810101020d142ee807c80130014003805f002a49bc002800700be490c00581e70002065c0018009001e00462028042801f003c0038001000a002c0f3806900bd003e000800b03ce006c04481670b5201ea004c00b03ce006c0ef8163000e017c00a8df880030014000800700be00541348c5100120324072814b011206cc4b84009800a1064003805f002a08f2002c1bd0012001c02f80050016079c000801b002a1a3488a867700ba143493180030dd20e8c0e081631c65002603e80090682001c02f8015033d002600280df000e017c00a804b0316006c075842b0016) (ReplayFast.packedGroup 3 0x38dc0058e3118ea041c06e80951c5638b40008d32801b002c718800d09a619447158e35015200f4716400d801638c400b8d3318ea38d400680e31c5638b4043801300363ad2005c501001500566719104800f0814001c011007e000c12480b30052082c00e8007005a1b7c1e482f70266197401580c504560f9c0d3898f009e00e2003c00b0e2e13a401940058042005c003926105560012003c0050006001c09983c9006d001e002806d05ed00169308003002a00640208007000a005c2c9801b0046030c2468211041e057c02b83e3034a079423a82a6800f010400780370e06084410782910abe001a020c0430082)) (q (ReplayFast.packedGroup 2 0x9400290110001001e0078007001a078c1558456800f003c0018133001200dc0078029000a001c00a855f21620032003c00f0076000e0438c490e05000600080070026002c0018060800f002c003806100023a240f98ebe80273a240f58dec801b0014030400b816a083c0304001801638c400b8e35001a) (q (ReplayFast.packedGroup 1 0x7400d8005004e061c00140058062007400d834f000700bc00880170006016473a82ab02890006007801f006a003c0148005000e0684671855b001e) (ReplayFast.packedGroup 0 0x10062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30553 : (runProg 6 (evenMask 217) (s30553,get4 s30553 0) p30553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),(R (R Z4804 u38 38) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z4016 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z955,(R (R Z4982 u38 38) u102 102),Z955,Z955⟩,⟨(R Z1763 u102 102),(R (R Z6310 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2794 56),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z328,Z4314,Z328,Z328⟩,⟨Z1146,Z5173,Z1146,Z1146⟩,⟨Z2030,Z6594,Z2030,Z2030⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7647,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z486,Z4527,Z486,Z486⟩,⟨Z1316,Z5511,Z1316,Z1316⟩,⟨(R Z2268 u60 60),(R Z6873 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3460,(R (R Z7831 u64 64) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z671,Z4838,Z671,Z671⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R Z7345 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4075,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1022 84),Z5037,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1823,Z6362,Z1823,Z1823⟩,⟨(R u56 Z2859 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z347,Z4372,Z347,Z347⟩,⟨Z1179,Z5235,Z1179,Z1179⟩,⟨(R u109 Z2128 109),Z6694,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7686 u64 64),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z508,(R (R Z4595 u38 38) u102 102),Z508,Z508⟩,⟨Z1358,(R (R Z5553 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7055,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R Z6126 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,Z5092,Z1065,Z1065⟩,⟨Z1845,Z6434,Z1845,Z1845⟩,⟨(R u62 Z2965 62),(R (R Z7474 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨(R u56 Z1205 56),Z5292,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2186 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3333,Z7743,Z3333,Z3333⟩⟩,⟨⟨Z541,Z4736,Z541,Z541⟩,⟨(R Z1407 u92 92),(R (R Z5620 u38 38) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7094 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z904 u20 20),Z4953,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6206 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z4200,Z284,Z284⟩,⟨Z1119,Z5122,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6518 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z3028 124),(R (R Z7551 u64 64) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,(R (R Z5445 u38 38) u102 102),Z1241,Z1241⟩,⟨(R (R Z2236 u108 108) u111 111),Z6840,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3399,Z7782,Z3399,Z3399⟩⟩,⟨⟨Z562,(R (R Z4759 u38 38) u102 102),Z562,Z562⟩,⟨(R u29 Z1475 29),(R (R Z5719 u38 38) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2504 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4814,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z5998,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z7307,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z148,Z4028,Z148,Z148⟩,⟨(R u84 Z967 84),Z4995,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1789,Z1789⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z332,Z4322,Z332,Z332⟩,⟨Z1151,Z5210,Z1151,Z1151⟩,⟨(R u56 Z2050 56),Z6610,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7658,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,Z4533,Z492,Z492⟩,⟨Z1323,Z5522,Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R Z6921 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z696,Z4849,Z696,Z696⟩,⟨(R u29 Z1565 29),Z6078,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R (R Z7352 u64 64) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z4080,Z182,Z182⟩,⟨(R u84 Z1031 84),Z5060,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1827,Z6382,Z1827,Z1827⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z357,Z4380,Z357,Z357⟩,⟨Z1184,(R (R Z5249 u38 38) u102 102),Z1184,Z1184⟩,⟨Z2152,(R Z6737 u92 92),Z2152,Z2152⟩,⟨Z3317,(R (R Z7698 u92 92) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z512,(R (R Z4600 u38 38) u102 102),Z512,Z512⟩,⟨Z1368,Z5587,Z1368,Z1368⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4911,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6142 u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4142,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z6462,Z1851,Z1851⟩,⟨(R u124 Z2986 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z391,(R (R Z4435 u38 38) u102 102),Z391,Z391⟩,⟨Z1215,Z5420,Z1215,Z1215⟩,⟨Z2197,(R (R Z6791 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3351,(R (R Z7753 u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4740,Z545,Z545⟩,⟨(R Z1411 u92 92),Z5657,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7126 u92 92),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3938 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z920 84),Z4960,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R (R Z7426 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z294,Z4208,Z294,Z294⟩,⟨Z1132,Z5138,Z1132,Z1132⟩,⟨(R u103 Z2009 103),Z6546,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u124 Z3032 124) 127),(R Z7577 u64 64),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨Z455,Z4486,Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5455 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2241 u111 111),(R Z6847 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3418,(R (R Z7802 u64 64) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z567,Z4770,Z567,Z567⟩,⟨(R u93 Z1485 93),Z5738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4819,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6030,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2530 49),Z7320,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4055,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z972 84),Z5005,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1808 103),(R (R Z6334 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2843 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4334 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1160,Z5215,Z1160,Z1160⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6638 u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 Z3244 127),Z7663,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z499,(R (R Z4553 u38 38) u102 102),Z499,Z499⟩,⟨Z1332,Z5527,Z1332,Z1332⟩,⟨(R u109 Z2315 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R Z719 u80 80),(R (R Z4859 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z6094,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R Z7376 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4087 u38 38) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1038 84),(R (R Z5064 u38 38) u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1831,(R Z6398 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2927 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z365,Z4384,Z365,Z365⟩,⟨Z1196,(R (R Z5259 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2170,Z6771,Z2170,Z2170⟩,⟨Z3321,(R (R Z7713 u92 92) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z524,(R (R Z4604 u38 38) u102 102),Z524,Z524⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7073 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6158,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2617 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z259,(R (R Z4156 u38 38) u102 102),Z259,Z259⟩,⟨Z1101,(R (R Z5106 u38 38) u102 102),Z1101,Z1101⟩,⟨Z1860,Z6474,Z1860,Z1860⟩,⟨Z2999,(R (R Z7486 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z400 u80 80),Z4447,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1228 84),Z5425,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2208,Z6813,Z2208,Z2208⟩,⟨Z3359,(R Z7767 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z550,Z4746,Z550,Z550⟩,⟨Z1419,(R (R Z5674 u38 38) u102 102),Z1419,Z1419⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z7171 u64 64),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z924 84),Z4968,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1752,Z6270,Z1752,Z1752⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7431 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4218 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1137,Z5143,Z1137,Z1137⟩,⟨(R u103 Z2016 103),Z6562,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3044 127),(R (R Z7617 u64 64) u108 108),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z466,Z4494,Z466,Z466⟩,⟨(R u93 Z1287 93),(R (R Z5464 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,Z6851,Z2249,Z2249⟩,⟨Z3433,(R Z7811 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z574,(R (R Z4775 u38 38) u102 102),Z574,Z574⟩,⟨(R u93 Z1490 93),(R (R Z5796 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z7230,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4827,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z6046,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7338,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z172,Z4068,Z172,Z172⟩,⟨(R u84 Z1016 84),Z5014,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1819,Z1819⟩,⟨(R u56 Z2850 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z343,Z4347,Z343,Z343⟩,⟨Z1170,(R (R Z5226 u38 38) u102 102),Z1170,Z1170⟩,⟨(R u109 Z2115 109),Z6662,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7673,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z503,Z4562,Z503,Z503⟩,⟨(R Z1354 u92 92),(R (R Z5542 u38 38) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,(R (R Z4870 u38 38) u102 102),Z724,Z724⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6110 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2589 49),(R Z7396 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4099,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5088,Z1042,Z1042⟩,⟨Z1835,Z6418,Z1835,Z1835⟩,⟨Z2946,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z375 u16 16),Z4399,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1200,Z5272,Z1200,Z1200⟩,⟨Z2182,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2182,Z2182⟩,⟨Z3326,Z7736,Z3326,Z3326⟩⟩,⟨⟨Z531,Z4656,Z531,Z531⟩,⟨Z1386,Z5610,Z1386,Z1386⟩,⟨Z2435,(R (R Z7077 u16 16) u80 80),Z2435,Z2435⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4930,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6190 u92 92),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4171,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,Z5116,Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R Z6494 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7520 u92 92),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R Z405 u80 80),Z4451,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1233 84),Z5436,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2215,(R Z6831 u92 92),Z2215,Z2215⟩,⟨Z3382,(R Z7775 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z557,Z4755,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5708 u38 38) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z4974,Z934,Z934⟩,⟨(R Z1759 u102 102),(R (R Z6298 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7435 u16 16) u80 80) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z314,Z4231,Z314,Z314⟩,⟨Z1142,Z5152,Z1142,Z1142⟩,⟨(R (R u103 Z2025 103) u111 111),Z6578,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u124 Z3089 124),(R (R Z7636 u92 92) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z476,(R (R Z4517 u38 38) u102 102),Z476,Z476⟩,⟨Z1304,(R (R Z5475 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2257,(R Z6862 u64 64),Z2257,Z2257⟩,⟨Z3454,(R Z7823 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z581,Z4800,Z581,Z581⟩,⟨(R u93 Z1496 93),Z5954,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z590 u16 16),Z4806,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1503 29),Z5982,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z4985,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z329,Z4316,Z329,Z329⟩,⟨Z1147,Z5178,Z1147,Z1147⟩,⟨(R u56 Z2047 56),(R Z6598 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7651 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z488,Z4530,Z488,Z488⟩,⟨Z1317,(R (R Z5512 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R Z6882 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,Z7833,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R (R Z4840 u38 38) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z6066,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R (R Z7346 u92 92) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,Z4076,Z178,Z178⟩,⟨(R u84 Z1025 84),Z5042,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1824,Z6366,Z1824,Z1824⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z353,Z4374,Z353,Z353⟩,⟨Z1180,Z5236,Z1180,Z1180⟩,⟨Z2136,(R Z6698 u64 64),Z2136,Z2136⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7687 u64 64),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z509,(R (R Z4596 u38 38) u102 102),Z509,Z509⟩,⟨(R Z1359 u92 92),(R (R Z5554 u38 38) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2333 45),(R Z7057 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z750,Z4908,Z750,Z750⟩,⟨(R Z1627 u16 16),Z6130,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2604 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5093 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6446 u64 64),Z1847,Z1847⟩,⟨(R Z2970 u60 60),(R (R Z7477 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z383,Z4426,Z383,Z383⟩,⟨Z1209,Z5293,Z1209,Z1209⟩,⟨Z2187,(R (R Z6787 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3335,(R Z7747 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z542,Z4737,Z542,Z542⟩,⟨(R Z1408 u92 92),Z5633,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7096 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z905 u20 20),Z4954,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4202,Z285,Z285⟩,⟨Z1121,(R (R Z5129 u38 38) u102 102),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6534,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3029 124),(R Z7567 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1244 84),Z5447,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6841 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3401,(R Z7795 u64 64),Z3401,Z3401⟩⟩,⟨⟨Z563,Z4761,Z563,Z563⟩,⟨(R u29 Z1477 29),(R (R Z5720 u38 38) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4815,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6010,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2527 49),(R Z7309 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z159,Z4030,Z159,Z159⟩,⟨(R u84 Z968 84),Z4997,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1796 103),(R (R Z6326 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u127 Z2831 127),(R (R Z7444 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u103 Z333 103),Z4326,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1154,Z5211,Z1154,Z1154⟩,⟨(R u103 Z2061 103),Z6614,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7660 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,Z4534,Z496,Z496⟩,⟨Z1327,(R (R Z5523 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z714,(R (R Z4850 u38 38) u102 102),Z714,Z714⟩,⟨(R u29 Z1567 29),Z6082,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R Z7361 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z183 84),Z4084,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),Z5061,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,Z6386,Z1828,Z1828⟩,⟨(R u49 Z2895 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z359,Z4381,Z359,Z359⟩,⟨Z1190,Z5252,Z1190,Z1190⟩,⟨Z2156,(R (R Z6749 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3318,(R Z7703 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z518,(R (R Z4601 u38 38) u102 102),Z518,Z518⟩,⟨Z1369,(R (R Z5589 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u109 Z2356 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4912 u38 38) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6146,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z4146,Z249,Z249⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z6466 u108 108),Z1854,Z1854⟩,⟨(R u124 Z2987 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z392,(R (R Z4436 u38 38) u102 102),Z392,Z392⟩,⟨(R u56 Z1216 56),Z5421,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2198,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2198,Z2198⟩,⟨Z3352,Z7754,Z3352,Z3352⟩⟩,⟨⟨Z546,Z4741,Z546,Z546⟩,⟨Z1412,Z5658,Z1412,Z1412⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z7136 u64 64),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z921 84),Z4961,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4210,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1133,(R (R Z5139 u38 38) u102 102),Z1133,Z1133⟩,⟨(R u103 Z2010 103),Z6550,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3033 124),Z7592,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1278,Z5457,Z1278,Z1278⟩,⟨Z2243,Z6848,Z2243,Z2243⟩,⟨Z3422,Z7803,Z3422,Z3422⟩⟩,⟨⟨Z568,Z4771,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4820,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z6034,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R Z7332 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4056,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z979,Z5006,Z979,Z979⟩,⟨(R u103 Z1809 103),(R (R Z6341 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u56 Z2844 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z340,(R (R Z4335 u38 38) u102 102),Z340,Z340⟩,⟨Z1161,Z5216,Z1161,Z1161⟩,⟨Z2083,(R (R Z6650 u64 64) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3246 127),(R Z7668 u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z500,(R (R Z4555 u38 38) u102 102),Z500,Z500⟩,⟨Z1341,(R (R Z5533 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u109 Z2317 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4861,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6098 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2579 49),(R Z7378 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4088 u38 38) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5066,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1832,Z6402,Z1832,Z1832⟩,⟨(R u113 Z2934 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,(R (R Z4386 u38 38) u102 102),Z366,Z366⟩,⟨Z1197,Z5262,Z1197,Z1197⟩,⟨Z2171,(R Z6778 u64 64),Z2171,Z2171⟩,⟨Z3323,(R (R Z7716 u92 92) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z525,Z4650,Z525,Z525⟩,⟨Z1381,Z5602,Z1381,Z1381⟩,⟨(R u45 Z2383 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4924,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6174 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2628,(R (R Z7413 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z261,Z4162,Z261,Z261⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨Z1863,Z6478,Z1863,Z1863⟩,⟨Z3019,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R Z401 u80 80),Z4448,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1229,Z5426,Z1229,Z1229⟩,⟨Z2209,(R Z6817 u64 64),Z2209,Z2209⟩,⟨Z3372,(R Z7769 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z551,Z4751,Z551,Z551⟩,⟨Z1425,(R (R Z5675 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u49 Z2490 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z925 84),(R (R Z4970 u38 38) u102 102),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1753,Z6278,Z1753,Z1753⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7432 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4219 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1138,(R (R Z5148 u38 38) u102 102),Z1138,Z1138⟩,⟨(R u103 Z2019 103),(R Z6566 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3079 124),(R Z7633 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨(R u93 Z1292 93),Z5467,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2251,(R Z6855 u64 64),Z2251,Z2251⟩,⟨Z3434,(R Z7816 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z575,Z4777,Z575,Z575⟩,⟨(R u93 Z1491 93),(R (R Z5797 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z7231 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4829 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6050,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z7341,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4070,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1018 84),(R (R Z5022 u38 38) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1820,Z6350,Z1820,Z1820⟩,⟨(R u56 Z2852 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4349,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1171,Z5228,Z1171,Z1171⟩,⟨(R u109 Z2116 109),Z6666,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7674,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z504,Z4563,Z504,Z504⟩,⟨(R Z1355 u92 92),Z5544,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6991 u64 64) u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z745 u16 16),(R (R Z4871 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z6114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4100,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),Z5089,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z6422 u108 108),Z1836,Z1836⟩,⟨(R u62 Z2952 62),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4400,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z5278 u38 38) u102 102),Z1201,Z1201⟩,⟨(R Z2183 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3327,(R Z7740 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z532,Z4675,Z532,Z532⟩,⟨Z1402,Z5612,Z1402,Z1402⟩,⟨(R Z2456 u64 64),(R (R Z7078 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4931,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨(R u124 Z2668 124),(R (R Z7418 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨Z1116,Z5117,Z1116,Z1116⟩,⟨(R Z1869 u108 108),(R Z6498 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7530 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2229,(R Z6834 u92 92),Z2229,Z2229⟩,⟨Z3385,(R Z7776 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z559,Z4756,Z559,Z559⟩,⟨(R u29 Z1470 29),Z5710,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4013 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z4979,Z936,Z936⟩,⟨(R Z1760 u102 102),(R (R Z6302 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z7436 u16 16) u80 80) u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z317,Z4232,Z317,Z317⟩,⟨Z1143,(R (R Z5158 u38 38) u102 102),Z1143,Z1143⟩,⟨(R (R u103 Z2027 103) u111 111),Z6582,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7641 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z477,(R (R Z4518 u38 38) u102 102),Z477,Z477⟩,⟨Z1307,(R (R Z5476 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2260,(R Z6863 u108 108),Z2260,Z2260⟩,⟨Z3455,(R Z7824 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z585,Z4801,Z585,Z585⟩,⟨(R (R u93 Z1499 93) u125 125),Z5958,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2518 113),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z593,Z4808,Z593,Z593⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5990,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2524 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,Z4023,Z141,Z141⟩,⟨(R Z959 u20 20),Z4986,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1786 u39 39),(R (R Z6318 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u127 Z2828 127),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u103 Z330 103),Z4317,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,Z5208,Z1148,Z1148⟩,⟨Z2048,(R Z6602 u108 108),Z2048,Z2048⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7653 u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z489,Z4531,Z489,Z489⟩,⟨Z1321,Z5516,Z1321,Z1321⟩,⟨(R u45 Z2298 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z4842,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),Z6070,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),(R Z7348 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4078,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1027 84),Z5058,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,(R Z6374 u108 108),Z1825,Z1825⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z354,Z4376,Z354,Z354⟩,⟨Z1181,(R (R Z5238 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2150,(R (R Z6716 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u127 Z3300 127),(R Z7692 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z510,(R (R Z4597 u38 38) u102 102),Z510,Z510⟩,⟨Z1360,Z5567,Z1360,Z1360⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7066,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z4909,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z6134,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5095,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6454,Z1848,Z1848⟩,⟨(R u124 Z2975 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z385,Z4428,Z385,Z385⟩,⟨(R u56 Z1210 56),Z5298,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2188 u108 108),(R (R Z6788 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3337,(R Z7748 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z543,Z4738,Z543,Z543⟩,⟨(R Z1409 u92 92),Z5638,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7105,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z906 u20 20),Z4955,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6218,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,Z4204,Z287,Z287⟩,⟨Z1124,Z5132,Z1124,Z1124⟩,⟨(R u103 Z2004 103),Z6538,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7571 u108 108),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4478 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u120 120),Z5449,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6842,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3412,(R Z7797 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z564,Z4763,Z564,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z5732,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4816,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z7318,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4032,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z970 84),Z5002,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),(R (R Z6329 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7445 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨Z1155,Z5212,Z1155,Z1155⟩,⟨(R u103 Z2063 103),Z6618,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7661,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z497,Z4535,Z497,Z497⟩,⟨Z1328,Z5525,Z1328,Z1328⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6934 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z715,Z4852,Z715,Z715⟩,⟨(R u93 Z1580 93),Z6086,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),(R Z7369 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4085 u38 38) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5062,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1829,Z6390,Z1829,Z1829⟩,⟨(R u49 Z2913 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z360,Z4382,Z360,Z360⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z2158,(R (R Z6764 u16 16) u80 80),Z2158,Z2158⟩,⟨Z3319,(R (R Z7705 u92 92) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z519,(R (R Z4602 u38 38) u102 102),Z519,Z519⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R u109 Z2359 109),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3856,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z776 u111 111),Z4915,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6150,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,(R (R Z4154 u38 38) u102 102),Z255,Z255⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1856,Z6470,Z1856,Z1856⟩,⟨(R u124 Z2988 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z395,Z4442,Z395,Z395⟩,⟨(R u56 Z1217 56),(R (R Z5422 u38 38) u102 102),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2199,(R Z6805 u64 64),Z2199,Z2199⟩,⟨Z3355,(R Z7758 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z547,(R (R Z4742 u38 38) u102 102),Z547,Z547⟩,⟨Z1414,Z5667,Z1414,Z1414⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z7153 u108 108),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z922 84),Z4966,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1735 u38 38),Z6262,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7428 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4212,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R u103 Z2013 103),Z6554,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3034 124),(R Z7596 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z460,Z4491,Z460,Z460⟩,⟨(R u93 Z1281 93),Z5458,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2246,(R Z6849 u108 108),Z2246,Z2246⟩,⟨Z3427,Z7804,Z3427,Z3427⟩⟩,⟨⟨Z569,Z4773,Z569,Z569⟩,⟨(R u93 Z1487 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4821,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z7334,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4062,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z980,Z5007,Z980,Z980⟩,⟨Z1815,(R (R Z6342 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u56 Z2846 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4336 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3255 127),(R Z7671 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z501,(R (R Z4556 u38 38) u102 102),Z501,Z501⟩,⟨Z1352,Z5536,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4862,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z6102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,Z4094,Z189,Z189⟩,⟨(R (R u84 Z1040 84) u92 92),Z5067,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1833,Z6410,Z1833,Z1833⟩,⟨(R u113 Z2939 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z369,(R (R Z4387 u38 38) u102 102),Z369,Z369⟩,⟨Z1198,Z5263,Z1198,Z1198⟩,⟨Z2179,(R (R Z6779 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3324,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z529,Z4651,Z529,Z529⟩,⟨Z1382,Z5603,Z1382,Z1382⟩,⟨(R u45 Z2386 45),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),Z6178,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7414 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z264,Z4165,Z264,Z264⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R Z1865 u108 108),Z6486,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z402,Z4449,Z402,Z402⟩,⟨Z1230,Z5432,Z1230,Z1230⟩,⟨Z2211,(R Z6818 u92 92),Z2211,Z2211⟩,⟨Z3373,Z7770,Z3373,Z3373⟩⟩,⟨⟨Z555,Z4753,Z555,Z555⟩,⟨(R (R Z1437 u20 20) u60 60),Z5688,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2493 49),Z7176,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4972,Z926,Z926⟩,⟨Z1754,(R Z6290 u64 64),Z1754,Z1754⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z300,(R (R Z4220 u38 38) u102 102),Z300,Z300⟩,⟨Z1139,Z5150,Z1139,Z1139⟩,⟨(R u103 Z2022 103),Z6570,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3080 124),(R Z7634 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z472,Z4514,Z472,Z472⟩,⟨(R u93 Z1293 93),Z5468,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2253,(R Z6856 u108 108),Z2253,Z2253⟩,⟨Z3451,(R Z7818 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z579,Z4779,Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R Z5802 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z7233,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4831,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6054,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R Z7342 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z174,Z4072,Z174,Z174⟩,⟨(R u84 Z1019 84),(R (R Z5023 u38 38) u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1821,Z6354,Z1821,Z1821⟩,⟨(R u56 Z2853 56),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4350,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1172,Z5229,Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z6674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7678,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z506,Z4568,Z506,Z506⟩,⟨(R Z1356 u92 92),Z5546,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2329,(R (R Z7038 u16 16) u80 80),Z2329,Z2329⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4889,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6118,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2591 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4101,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1056 29),Z5090,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z6426,Z1837,Z1837⟩,⟨(R u62 Z2953 62),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4402,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1203,(R (R Z5279 u38 38) u102 102),Z1203,Z1203⟩,⟨(R Z2184 u108 108),(R (R Z6784 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3328,(R Z7741 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z536,Z4733,Z536,Z536⟩,⟨Z1403,(R (R Z5618 u38 38) u102 102),Z1403,Z1403⟩,⟨(R Z2457 u16 16),(R (R Z7080 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4932,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6198,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z276,Z4194,Z276,Z276⟩,⟨Z1117,(R (R Z5118 u38 38) u102 102),Z1117,Z1117⟩,⟨(R Z1870 u108 108),(R Z6502 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7538 u64 64),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z429,Z4470,Z429,Z429⟩,⟨(R u84 Z1238 84),Z5438,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2230,(R Z6837 u92 92),Z2230,Z2230⟩,⟨Z3393,(R Z7777 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z560,Z4757,Z560,Z560⟩,⟨(R u29 Z1473 29),Z5712,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2500 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4014 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z953,Z4980,Z953,Z953⟩,⟨(R Z1761 u102 102),(R (R (R Z6305 u16 16) u80 80) u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2787,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z321,Z4234,Z321,Z321⟩,⟨Z1144,(R (R Z5159 u38 38) u102 102),Z1144,Z1144⟩,⟨(R (R u103 Z2028 103) u111 111),Z6586,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7642 u64 64) u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z478,(R (R Z4519 u38 38) u102 102),Z478,Z478⟩,⟨Z1309,Z5489,Z1309,Z1309⟩,⟨(R Z2266 u60 60),(R Z6864 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3456,(R (R Z7826 u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u16 16),Z4802,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4813,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z146,Z4027,Z146,Z146⟩,⟨(R Z960 u20 20),(R (R Z4993 u38 38) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u39 39),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2829 103),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z331,Z4318,Z331,Z331⟩,⟨Z1149,Z5209,Z1149,Z1149⟩,⟨(R u56 Z2049 56),Z6606,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7655,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z491,Z4532,Z491,Z491⟩,⟨Z1322,Z5521,Z1322,Z1322⟩,⟨(R u45 Z2301 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4844,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6074 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z7351 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4079,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1028 84),Z5059,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1826,Z6378,Z1826,Z1826⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z356,Z4378,Z356,Z356⟩,⟨Z1183,Z5242,Z1183,Z1183⟩,⟨Z2151,(R (R Z6733 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3309 124),(R (R Z7696 u64 64) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z511,(R (R Z4599 u38 38) u102 102),Z511,Z511⟩,⟨Z1363,Z5572,Z1363,Z1363⟩,⟨(R u45 Z2336 45),(R Z7067 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3852,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4910,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6138,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z4138,Z244,Z244⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z6458,Z1850,Z1850⟩,⟨(R u124 Z2976 124),(R (R Z7480 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z386,(R (R Z4434 u38 38) u102 102),Z386,Z386⟩,⟨(R u56 Z1211 56),Z5419,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2189,(R (R Z6790 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3339,(R Z7749 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z544,Z4739,Z544,Z544⟩,⟨(R Z1410 u92 92),(R (R Z5654 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2475,(R Z7120 u92 92),Z2475,Z2475⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3922,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z907 u20 20),(R (R Z4957 u38 38) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6238,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2731 u125 125),(R (R Z7425 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨Z1127,Z5133,Z1127,Z1127⟩,⟨(R u103 Z2007 103),(R Z6542 u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7576,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4479 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5454,Z1254,Z1254⟩,⟨(R (R Z2240 u108 108) u111 111),Z6843,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3417,(R Z7798 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z565,Z4769,Z565,Z565⟩,⟨(R u93 Z1484 93),Z5733,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4817 u38 38) u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6018,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2529 49),(R Z7319 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z4050,Z163,Z163⟩,⟨(R u84 Z971 84),(R (R Z5003 u38 38) u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1800,(R (R Z6330 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u56 Z2841 56),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4333 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1158,(R (R Z5213 u38 38) u102 102),Z1158,Z1158⟩,⟨(R u103 Z2065 103),(R Z6630 u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u127 Z3242 127),Z7662,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z498,Z4536,Z498,Z498⟩,⟨Z1330,Z5526,Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z4854,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z6090,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R Z7370 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z185,(R (R Z4086 u38 38) u102 102),Z185,Z185⟩,⟨(R (R u84 Z1037 84) u92 92),Z5063,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1830,Z6394,Z1830,Z1830⟩,⟨(R u113 Z2921 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,Z4383,Z363,Z363⟩,⟨Z1195,Z5258,Z1195,Z1195⟩,⟨Z2159,(R Z6768 u92 92),Z2159,Z2159⟩,⟨Z3320,(R Z7707 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z522,(R (R Z4603 u38 38) u102 102),Z522,Z522⟩,⟨Z1378,(R (R Z5599 u38 38) u102 102),Z1378,Z1378⟩,⟨(R u109 Z2362 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4916,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1647,Z6154,Z1647,Z1647⟩,⟨(R u113 Z2616 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,(R (R Z4155 u38 38) u102 102),Z258,Z258⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨Z1857,Z6473,Z1857,Z1857⟩,⟨(R Z2997 u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z398,Z4446,Z398,Z398⟩,⟨(R u56 Z1221 56),Z5424,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2205,(R Z6807 u92 92),Z2205,Z2205⟩,⟨Z3357,(R Z7762 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z548,Z4744,Z548,Z548⟩,⟨Z1416,(R (R Z5673 u38 38) u102 102),Z1416,Z1416⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7157 u64 64) u108 108),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z923 84),Z4967,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1736,(R Z6266 u108 108),Z1736,Z1736⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7429 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4216,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1135,Z5142,Z1135,Z1135⟩,⟨(R u103 Z2015 103),Z6558,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3035 124),(R Z7613 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z465,Z4492,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5459,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6850,Z2247,Z2247⟩,⟨Z3430,Z7808,Z3430,Z3430⟩⟩,⟨⟨Z573,Z4774,Z573,Z573⟩,⟨(R u93 Z1489 93),(R (R Z5756 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z7227 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4826,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),(R Z7336 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4063,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z988,(R (R Z5012 u38 38) u102 102),Z988,Z988⟩,⟨Z1818,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u56 Z2847 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4343,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1169,Z5223,Z1169,Z1169⟩,⟨(R u109 Z2110 109),Z6658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7672 u64 64) u108 108),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z502,Z4561,Z502,Z502⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,(R (R Z4869 u38 38) u102 102),Z722,Z722⟩,⟨(R u93 Z1591 93),Z6106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),(R Z7387 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R (R u84 Z1041 84) u92 92),Z5068,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨(R Z2942 u125 125),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z372,(R (R Z4388 u38 38) u102 102),Z372,Z372⟩,⟨Z1199,(R (R Z5268 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2180,(R (R Z6781 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3325,(R Z7718 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z530,Z4654,Z530,Z530⟩,⟨Z1383,(R (R Z5608 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u45 Z2395 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4928 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6186,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u124 Z2662 124),(R (R Z7415 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z268,Z4170,Z268,Z268⟩,⟨Z1111,Z5110,Z1111,Z1111⟩,⟨(R Z1866 u108 108),(R Z6490 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7511 u64 64),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R Z404 u80 80),Z4450,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1232 84),(R (R Z5434 u38 38) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2212,Z6824,Z2212,Z2212⟩,⟨Z3375,Z7771,Z3375,Z3375⟩⟩,⟨⟨Z556,Z4754,Z556,Z556⟩,⟨(R (R Z1438 u20 20) u60 60),Z5693,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u49 Z2494 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4973,Z927,Z927⟩,⟨Z1758,(R (R Z6294 u16 16) u80 80),Z1758,Z1758⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z308,Z4226,Z308,Z308⟩,⟨Z1140,Z5151,Z1140,Z1140⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6574 u108 108),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u124 Z3083 124),(R Z7635 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z475,Z4516,Z475,Z475⟩,⟨(R u93 Z1299 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,⟨Z3452,(R (R Z7822 u64 64) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z580,Z4799,Z580,Z580⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z7265 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4833,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z6058 u92 92),Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z7344 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4074,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1021 84),(R (R Z5024 u38 38) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1822,(R Z6358 u92 92),Z1822,Z1822⟩,⟨(R u56 Z2856 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4351,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1173,Z5230,Z1173,Z1173⟩,⟨(R u109 Z2122 109),Z6690,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7681 u64 64),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z507,(R (R Z4593 u38 38) u102 102),Z507,Z507⟩,⟨(R Z1357 u92 92),(R (R Z5552 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3845,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6122,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2602 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z5091,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,Z6430,Z1838,Z1838⟩,⟨(R u62 Z2964 62),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z380,Z4404,Z380,Z380⟩,⟨Z1204,(R (R Z5280 u38 38) u102 102),Z1204,Z1204⟩,⟨(R Z2185 u108 108),(R (R Z6785 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3331,Z7742,Z3331,Z3331⟩⟩,⟨⟨Z539,Z4734,Z539,Z539⟩,⟨Z1406,(R (R Z5619 u38 38) u102 102),Z1406,Z1406⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,Z4952,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨Z1118,Z5121,Z1118,Z1118⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6506 u92 92) u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7547 u108 108),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1239 84),Z5443,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2235,(R (R Z6838 u64 64) u92 92),Z2235,Z2235⟩,⟨Z3395,(R (R Z7781 u64 64) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z561,Z4758,Z561,Z561⟩,⟨(R u29 Z1474 29),(R (R Z5718 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4015 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z954,Z4981,Z954,Z954⟩,⟨Z1762,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1762,Z1762⟩,⟨(R u56 Z2791 56),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4313,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1145,(R (R Z5160 u38 38) u102 102),Z1145,Z1145⟩,⟨(R (R u103 Z2029 103) u111 111),Z6590,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7644,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z483,(R (R Z4520 u38 38) u102 102),Z483,Z483⟩,⟨Z1311,Z5494,Z1311,Z1311⟩,⟨(R Z2267 u60 60),(R (R Z6868 u64 64) u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3458,(R (R Z7829 u64 64) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u16 16),Z4803,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30553 ok30553)
