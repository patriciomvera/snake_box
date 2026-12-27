import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134992876326420508) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 8265096213702441074752) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 1108016360619688046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024123)) (node (node (lf 11476770955) (lf 12214452278) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1130485979237498892) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 1008901985317683246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058205) (lf 137998776008726) (lf 12685058205) (lf 12685058205)) (node (lf 197919140266056) (lf 8560226080294565445652) (lf 197919140266056) (lf 197919140266056)) (lf 3309929)) (node (node (lf 100617059377319) (lf 9372080991117006307372) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432077) (lf 138005084799024) (lf 14027432077) (lf 14027432077)) (node (lf 132507124957392) (lf 1107976775717486630) (lf 132507124957392) (lf 132507124957392)) (lf 1008901984982138926))) (node (node (node (lf 729663413244969092) (lf 12215189558) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 167130062790702) (lf 9371900864724097204300) (lf 167130062790702) (lf 167130062790702)) (node (lf 1827037) (lf 7674521149379438624776) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 13758603405) (lf 13690830920) (lf 13758603405) (lf 13758603405)) (node (lf 4362543157) (lf 1130534357749841932) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 6051207674188580175886) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 153935386165268) (lf 1135012670488936512) (lf 153935386165268) (lf 153935386165268)) (node (lf 12819292335) (lf 1130537656955863062) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 1107967979624464406) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 128104447402121) (lf 1008901980485648430) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513254010252525640) (lf 936857584546742342) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443662549) (lf 118761215098928) (lf 16443662549) (lf 16443662549)) (lf 131955086876748))) (node (node (node (lf 1220741) (lf 11543363628) (lf 1220741) (lf 1220741)) (node (lf 31339638464533) (lf 698136016694919176) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321741) (lf 972878683709046792) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 14026924173) (lf 14362001486) (lf 14026924173) (lf 14026924173)) (node (lf 1548467) (lf 936833944174329870) (lf 1548467) (lf 1548467)) (node (lf 1941733) (lf 972886380693209102) (lf 1941733) (lf 1941733)) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 1135030262674980960) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15302557828) (lf 137999849750566) (lf 15302557828) (lf 15302557828)) (node (lf 139104127590605) (lf 9076545771971115532324) (lf 139104127590605) (lf 139104127590605)) (lf 131952335355932)) (node (node (lf 11745452171) (lf 7822284277342989189172) (lf 11745452171) (lf 11745452171)) (node (lf 1089988771796639890) (lf 1130531063778312272) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13798732086116386258998) (lf 972891882009526342) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 10469621788))) (node (node (node (lf 13355786375) (lf 16107552814) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 138003205914632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832738461) (lf 1062968268442927112) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 891797948303196180) (lf 4362575925) (lf 4362575925)) (node (lf 16040927463) (lf 7674584206371291693076) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 99517413531813) (lf 1080969475228434476) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1130538757541249062) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 8707755005684329529380) (lf 132507192058031) (lf 132507192058031)) (lf 123156577935456)) (node (node (lf 846771849111306380) (lf 1144014369366540342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1062977065811017832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896681) (lf 1108004269548552272) (lf 16577896681) (lf 16577896681)) (lf 7084324429206577840156)))) (node (node (node (node (lf 90119) (lf 9298077833243826683932) (lf 90119) (lf 90119)) (node (lf 105015105872015) (lf 1080981571198697536) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061472918) (lf 8707493781512778776584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056435)) (node (node (lf 42333143932939) (lf 16107618358) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802505322663) (lf 85221546786828) (lf 135802505322663) (lf 135802505322663)) (node (lf 876645) (lf 936825693676109836) (lf 876645) (lf 876645)) (lf 3457325)) (node (node (lf 5838659603) (lf 864790095776448564) (lf 5838659603) (lf 5838659603)) (node (lf 16980091037) (lf 936831191234076694) (lf 16980091037) (lf 16980091037)) (node (lf 15638257833) (lf 9076861015148939018260) (lf 15638257833) (lf 15638257833)) (lf 3244397)) (node (node (lf 127004935774343) (lf 7084369475098456277038) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898132620) (lf 1130512370469748792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986896947) (lf 1071975469710950438) (lf 7986896947) (lf 7986896947)) (lf 954862087988478004))) (node (node (node (lf 2483101701) (lf 1376334) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 9372081008709192351820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (lf 1148555359906676926)) (node (node (lf 112711552966797) (lf 15033172040) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719529) (lf 1130538755796418572) (lf 106115288719529) (lf 106115288719529)) (node (lf 1089999768121016482) (lf 7305649321597894688782) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3522871)) (node (node (lf 237595) (lf 123156577386568) (lf 237595) (lf 237595)) (node (lf 4362575921) (lf 828752501791981604) (lf 4362575921) (lf 4362575921)) (node (lf 139104396091627) (lf 7674737329858134196246) (lf 139104396091627) (lf 139104396091627)) (lf 3441021)) (node (node (lf 128105521160329) (lf 963865983540903982) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353741) (lf 1044943975603830854) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549861) (lf 129756868476976) (lf 16980549861) (lf 16980549861)) (lf 1144037461594194016))) (node (node (node (lf 1543577607) (lf 16107536428) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 1130485978969063432) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 972886380290555912) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 1155209) (lf 17046683726) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 1130531059349127182) (lf 1564851) (lf 1564851)) (node (lf 1876133) (lf 1071975468100337678) (lf 1876133) (lf 1876133)) (lf 3227975)) (node (node (lf 15033958556) (lf 1144052855092527228) (lf 15033958556) (lf 15033958556)) (node (lf 98531217821735768226848834) (lf 936839992360697894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167084) (lf 118758262046756) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 11544059948)) (node (node (lf 26941055131685) (lf 98961281581108) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262509879316) (lf 1098992668690514000) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 1044953874094161990) (lf 16577880279) (lf 16577880279)) (lf 16107405340))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 1130533257969762312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338127) (lf 8781695088973470040072) (lf 6510338127) (lf 6510338127)) (lf 3440925)) (node (node (lf 3557007381) (lf 783720904437121068) (lf 3557007381) (lf 3557007381)) (node (lf 4094074925) (lf 1044920335634071572) (lf 4094074925) (lf 4094074925)) (node (lf 16577847527) (lf 118757188304916) (lf 16577847527) (lf 16577847527)) (lf 3539291)) (node (node (lf 125906229469349) (lf 94563235069996) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 108862053597232) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374758) (lf 8560226089090658467876) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 783720904101576748)) (node (node (lf 8707709974640019669132) (lf 1135007169977630774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672278) (lf 1130537662458789992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577798329) (lf 9076861048134287851600) (lf 16577798329) (lf 16577798329)) (lf 783712101901647900)))) (node (node (node (node (lf 1204357) (lf 1080980469271134236) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 1144046259633373248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 6789068426640514777096) (lf 15101272279) (lf 15101272279)) (lf 8389566525)) (node (node (lf 9887797112474035109892) (lf 112163071557696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 891797947766325260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 972886380558991372) (lf 942187) (lf 942187)) (lf 3211569)) (node (node (lf 117659959222418) (lf 954863187835650102) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592303) (lf 118757658902550) (lf 4362592303) (lf 4362592303)) (node (lf 16175145129) (lf 7305649325995941199894) (lf 16175145129) (lf 16175145129)) (lf 3178869)) (node (node (lf 8486285992611741450374) (lf 9371765740242601426990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028331806735) (lf 138003206307896) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 118759604289584) (lf 16577880243) (lf 16577880243)) (lf 864791194952532022))) (node (node (node (lf 9463472261) (lf 1966248) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 1080981572540874836) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 972868788104249352) (lf 1826971) (lf 1826971)) (lf 8523620417)) (node (node (lf 1216014781350232070) (lf 13690847308) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12953526453) (lf 738675560569667598) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 8707601871202370748430) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 1286173) (lf 116559507521614) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 936838890701586468) (lf 12953559225) (lf 12953559225)) (node (lf 139104127639725) (lf 8560226081394077073430) (lf 139104127639725) (lf 139104127639725)) (lf 3383707)) (node (node (lf 8560118005452542083208) (lf 1080981569990737966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 7674737348549831868472) (lf 16443547829) (lf 16443547829)) (lf 11275567132))) (node (node (node (lf 2617368583) (lf 100067235512366) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740197) (lf 85221278351368) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369885) (lf 9076689871766028861448) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 114358739894408) (lf 138552693194836) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466539) (lf 1107970730014720014) (lf 1466539) (lf 1466539)) (node (lf 7047274567) (lf 6789077440436839301140) (lf 7047274567) (lf 7047274567)) (lf 3457357)) (node (node (lf 1351843) (lf 783720898397323308) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1044926383417786406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007367613317292) (lf 7305739405685070168100) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 589859)) (node (node (lf 59926672416781) (lf 8265096207105371308084) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416787) (lf 127557845606504) (lf 16443416787) (lf 16443416787)) (node (lf 17114783927) (lf 1108004268877463622) (lf 17114783927) (lf 17114783927)) (lf 810740302372831260))) (node (node (node (lf 4899020807) (lf 117659824472116) (lf 4899020807) (lf 4899020807)) (node (lf 65424767508503) (lf 1130537656016338952) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114603743) (lf 9076861008551869251592) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 99516339626131) (lf 94569274916908) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 1130534358286712852) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 972878684514353172) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 8412490009117514285188) (lf 131952938696748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285802504266) (lf 14496784432) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1144045712696983726) (lf 9076734923155465437220) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 819749701120606252)) (node (node (lf 26941189349391) (lf 9298122883533751631926) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415303) (lf 1099008061853302892) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443449529) (lf 1108013066178445416) (lf 16443449529) (lf 16443449529)) (lf 8264952078723155656732)))) (node (node (node (node (lf 1335431) (lf 9372080982320913285148) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 138546787237960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 761931) (lf 8559955857719852957704) (lf 761931) (lf 761931)) (lf 1139548161054572732)) (node (node (lf 13758472331) (lf 123158187999296) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 1044920335097200652) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1044953870201847820) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 1543675913) (lf 954868685393788992) (lf 1543675913) (lf 1543675913)) (node (lf 8523341871) (lf 1062934734277804054) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 747680004737122326) (lf 16040960235) (lf 16040960235)) (lf 3252619)) (node (node (lf 92919941079177) (lf 9298023799943902789678) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1071957876786708536) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329415221) (lf 936857579513495600) (lf 68727329415221) (lf 68727329415221)) (lf 1008911880586788928))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1144052859924365436) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 118756382998536) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 11745222791) (lf 16107798604) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 137998239137806) (lf 516147) (lf 516147)) (node (lf 16443580645) (lf 972868788506902542) (lf 16443580645) (lf 16443580645)) (lf 3244349)) (node (node (lf 10478164998020038606860) (lf 131955758006358) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295867525) (lf 1071946881670430756) (lf 14295867525) (lf 14295867525)) (node (lf 132507057823917) (lf 7305658340891777351716) (lf 132507057823917) (lf 132507057823917)) (lf 10940022812)) (node (node (lf 3154485291) (lf 1144046258425413678) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 1130538759688732742) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 972891881070002232) (lf 139104664330421) (lf 139104664330421)) (lf 100066027552796))) (node (node (node (lf 4765048839) (lf 11677581358) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 1130512367248523272) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832804045) (lf 8781587002582412951560) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 747682760227078164) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 6125057704176870785044) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 1071947981182058534) (lf 126458200121478) (lf 126458200121478)) (node (lf 13503516619794991923246) (lf 8707691955289546227748) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1966243)) (node (node (lf 90673421238057828838834188) (lf 9371810780636921724982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771093) (lf 130856380489838) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421687) (lf 1044953874765250640) (lf 140204310421687) (lf 140204310421687)) (lf 954855490448949276))) (node (node (node (lf 11342520453) (lf 139650057355316) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855638) (lf 1130481581190922252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348688) (lf 6789140486433576091660) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162407)) (node (node (lf 117110136348821) (lf 1144008874627416108) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 738675561106538518) (lf 12953559213) (lf 12953559213)) (node (lf 1621353597059760200) (lf 972886381095862292) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195235)) (node (node (lf 10846928735012479320070) (lf 9298122878036193493036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906480331) (lf 129752774836272) (lf 15906480331) (lf 15906480331)) (node (lf 132507057856721) (lf 9003056033251550101540) (lf 132507057856721) (lf 132507057856721)) (lf 963864889196724268)) (node (node (lf 34637904994319) (lf 7896125303430559924288) (lf 34637904994319) (lf 34637904994319)) (node (lf 118211661586583) (lf 1108015258960576620) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306548920) (lf 9076870070726705397868) (lf 135256306548920) (lf 135256306548920)) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 90117) (lf 7822338307344378200092) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169894) (lf 9298113881832055013440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 1130538762373087342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1040507)) (node (node (lf 7453250302387237781643) (lf 116560447045686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 738675560435449868) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272273) (lf 9002749775282748817420) (lf 15101272273) (lf 15101272273)) (lf 3326247)) (node (node (lf 954862087519248516) (lf 131953073651758) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 1130504671606538262) (lf 16980091061) (lf 16980091061)) (node (lf 197919140249672) (lf 8707800032884510294036) (lf 197919140249672) (lf 197919140249672)) (lf 3342697)) (node (node (lf 127005338443943) (lf 7084360467899201519662) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611405) (lf 135250333057072) (lf 15906611405) (lf 15906611405)) (node (lf 132506990739664) (lf 972886382303821862) (lf 132506990739664) (lf 132506990739664)) (lf 131953073610798))) (node (node (node (lf 1089541) (lf 12886278208) (lf 1089541) (lf 1089541)) (node (lf 167130062790700) (lf 1080981572004003916) (lf 167130062790700) (lf 167130062790700)) (node (lf 1810643) (lf 972859992011096072) (lf 1810643) (lf 1810643)) (lf 1148555360443678942)) (node (node (lf 13758734477) (lf 639048) (lf 13758734477) (lf 13758734477)) (node (lf 1405158271937331252) (lf 1098963530625744908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1990891) (lf 6125057700878335901710) (lf 1990891) (lf 1990891)) (lf 3522869)) (node (node (lf 153935386165256) (lf 1144019869743693888) (lf 153935386165256) (lf 153935386165256)) (node (lf 17114325175) (lf 1130538756467507222) (lf 17114325175) (lf 17114325175)) (node (lf 68726792233005) (lf 7305739397988488773654) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)) (node (node (lf 101716168319113) (lf 131953072865326) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076940) (lf 1130517868967493702) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662517) (lf 1044949469739221040) (lf 16443662517) (lf 16443662517)) (lf 1008923975214694486))) (node (node (node (lf 1351813) (lf 116559775957036) (lf 1351813) (lf 1351813)) (node (lf 64325255864357) (lf 1130481580922486792) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (lf 3514795)) (node (node (lf 1171593) (lf 15033172046) (lf 1171593) (lf 1171593)) (node (lf 1548459) (lf 1130517865209397262) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 972891878251429902) (lf 15906676901) (lf 15906676901)) (lf 3522881)) (node (node (lf 1581213) (lf 1144037461929738336) (lf 1581213) (lf 1581213)) (node (lf 125358554316932) (lf 1130504672680280102) (lf 125358554316932) (lf 125358554316932)) (node (lf 139104127590573) (lf 828752495148138532) (lf 139104127590573) (lf 139104127590573)) (lf 1134996726765027356)) (node (node (lf 15772016811) (lf 7896071253637961613364) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1062963871671484496) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 8707800060372300988486) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 116558702215196))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 1044920334828765192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353181) (lf 1071975467697684488) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 1946329107) (lf 16913399932) (lf 1946329107) (lf 1946329107)) (node (lf 4362575917) (lf 1130512368053829652) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 95119098552453) (lf 9298023798844391161900) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 101165472088112) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735727) (lf 9002902910864219226148) (lf 140203907735727) (lf 140203907735727)) (lf 138549740724348)) (node (node (lf 1062952877763674276) (lf 8265060179407863906358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 1071984265065775208) (lf 1761367) (lf 1761367)) (node (lf 16577896665) (lf 8707908152260916215888) (lf 16577896665) (lf 16577896665)) (lf 774704902646890524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131951864954908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 9298122889031309770816) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798001593970114710) (lf 7674485120582419595272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056427)) (node (node (lf 42334217674757) (lf 138550679928886) (lf 42334217674757) (lf 42334217674757)) (node (lf 135801968320663) (lf 137998104920076) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 118756651433996) (lf 942183) (lf 942183)) (lf 3359023)) (node (node (lf 5838921751) (lf 954862088324022324) (lf 5838921751) (lf 5838921751)) (node (lf 9298023808193998979228) (lf 936833944711200790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16175145189) (lf 6125057705276382412822) (lf 16175145189) (lf 16175145189)) (lf 3162479)) (node (node (lf 100617059360903) (lf 819750794525327406) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 936849887965347896) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1108004266729979942) (lf 16577896691) (lf 16577896691)) (lf 131953476263988))) (node (node (node (lf 1409392645) (lf 14228455508) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 131955623100494) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 972867688592605192) (lf 1827027) (lf 1827027)) (lf 9408965512754617893054)) (node (node (lf 7527046286980775231620) (lf 1966152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 698139315632504846) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 7674584203072756809742) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 1286299) (lf 16107503688) (lf 1286299) (lf 1286299)) (node (lf 4362543153) (lf 891802896575283236) (lf 4362543153) (lf 4362543153)) (node (lf 132507057873101) (lf 972886381230080022) (lf 132507057873101) (lf 132507057873101)) (lf 3506557)) (node (node (lf 828755251310133384) (lf 131953072914478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15101206733) (lf 1130531063107223622) (lf 15101206733) (lf 15101206733)) (node (lf 16980549845) (lf 130856380121136) (lf 16980549845) (lf 16980549845)) (lf 138554572562556))) (node (node (node (lf 2617319431) (lf 138550008840236) (lf 2617319431) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 738675560167014408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701)) (lf 3227913)) (node (node (lf 14026907785) (lf 117661971955796) (lf 14026907785) (lf 14026907785)) (node (lf 1564843) (lf 1062934733740933134) (lf 1564843) (lf 1564843)) (node (lf 1892455) (lf 9076842997451894620174) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 1335331) (lf 6641611587432091074604) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1130517866820010022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855504637150434525356) (lf 1044925280483147812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 12080930868)) (node (node (lf 26941055082509) (lf 131953475518516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304852) (lf 1130537660848177232) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880247) (lf 1062968272603676742) (lf 16577880247) (lf 16577880247)) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 112162266251316) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 1071941932593037320) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 9003056017858387312648) (lf 8523620447) (lf 8523620447)) (lf 3473693)) (node (node (lf 5704491029) (lf 810742502201393196) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 16040911047) (lf 1098959680723877908) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 125906229502117) (lf 954857684640268332) (lf 125906229502117) (lf 125906229502117)) (node (lf 128656552321162) (lf 138001997414448) (lf 128656552321162) (lf 128656552321162)) (node (lf 1080995317913796782) (lf 8707800041680603316260) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 783720897659125804)) (node (node (lf 1062952877763625100) (lf 8265096208204882935862) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248573974) (lf 1108013062084804712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577667257) (lf 1062977069904658536) (lf 16577667257) (lf 16577667257)) (lf 783712102304301084)))) (node (node (node (node (lf 1335429) (lf 9298113862040845713436) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 9372081002112122585152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272277) (lf 7305577260705321746440) (lf 15101272277) (lf 15101272277)) (lf 114852565098911132447113276)) (node (node (lf 9887797121270128132100) (lf 12885540928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076626847213796245654) (lf 1130512367516958732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 106994141370981130044981282) (lf 8707754992490189996044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337)) (node (node (lf 963870385950048390) (lf 963870387090407478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 138003206029334) (lf 8523358271) (lf 8523358271)) (node (lf 1080992019110461608) (lf 7674584207470803320854) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195253)) (node (node (lf 8486322021408760414342) (lf 864786791201767470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197523471) (lf 1130531062167699512) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 1062950674377408560) (lf 16309182643) (lf 16309182643)) (lf 131953610481718))) (node (node (node (lf 10000343173) (lf 16912810108) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 1135039061855010902) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 8707610875103090622472) (lf 1728715) (lf 1728715)) (lf 8389402689)) (node (node (lf 9961593105863866925062) (lf 116561923440716) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416622761) (lf 747682759824424974) (lf 12416622761) (lf 12416622761)) (node (lf 7315693605) (lf 8781388847497343172622) (lf 7315693605) (lf 7315693605)) (lf 3473723)) (node (node (lf 33537050976269) (lf 117659019165774) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624304824) (lf 118758262923300) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307900154029) (lf 1044953870872936470) (lf 130307900154029) (lf 130307900154029)) (lf 3408255)) (node (node (lf 1044936279962468488) (lf 9298122879135705120814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5839167571) (lf 1098987171132375110) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 972886383511781432) (lf 16443416757) (lf 16443416757)) (lf 94568469331996))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 137997836484616) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305045) (lf 972891877848776712) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 1130538755930636302) (lf 1466523) (lf 1466523)) (node (lf 7047274535) (lf 7305586274501646270484) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 1368227) (lf 7895990184446622285868) (lf 1368227) (lf 1368227)) (node (lf 15436792007) (lf 1130531060959739942) (lf 15436792007) (lf 15436792007)) (node (lf 1957999) (lf 7674674287159932289060) (lf 1957999) (lf 1957999)) (lf 14228414548)) (node (node (lf 59926403915789) (lf 8265105214304626065460) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 138004280311912) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 8707908146763358076998) (lf 16577781975) (lf 16577781975)) (lf 819747501627588636))) (node (node (node (lf 4899020805) (lf 123157382692916) (lf 4899020805) (lf 4899020805)) (node (lf 30239992635415) (lf 1107970729612066824) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587351) (lf 6051171644292049518604) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 117108525670547) (lf 963864889532268588) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 1098963531162615828) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1135001672419491884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249052440094493458444) (lf 16846094384) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192107241) (lf 1044953871812460580) (lf 132507192107241) (lf 132507192107241)) (lf 864785697394393132)) (node (node (lf 34637904994343) (lf 918839882200711232) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 1130537662727225452) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 1108015265201700972) (lf 15638143161) (lf 15638143161)) (lf 7896026204447548293148)))) (node (node (node (node (lf 1204363) (lf 11544100908) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 139654083887176) (lf 35737416622125) (lf 35737416622125)) (node (lf 680011) (lf 8707529810309797806088) (lf 680011) (lf 680011)) (lf 1139548160517701820)) (node (node (lf 11610988677) (lf 16107700288) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558581) (lf 1130531059214909452) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 1062968268711362572) (lf 1876131) (lf 1876131)) (lf 3375413)) (node (node (lf 3825393685) (lf 963875884648546368) (lf 3825393685) (lf 3825393685)) (node (lf 12953575607) (lf 1130533258909286422) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 972868789043773462) (lf 15906726059) (lf 15906726059)) (lf 3277175)) (node (node (lf 128104447402149) (lf 9371810776238875213870) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 1130534360702631992) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 118760543928368) (lf 68727329169461) (lf 68727329169461)) (lf 131954281570368))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864371) (lf 85221278965768) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663131) (lf 1062924286098276360) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 95667109314694) (lf 138552156323916) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 1130504671069667342) (lf 417835) (lf 417835)) (node (lf 1908965) (lf 828740400520232974) (lf 1908965) (lf 1908965)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 1135024765116842070) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15302557900) (lf 1098968479434702884) (lf 15302557900) (lf 15302557900)) (node (lf 139104396091597) (lf 7674593222366639472676) (lf 139104396091597) (lf 139104396091597)) (lf 810737553593761820)) (node (node (lf 11745468587) (lf 9372080992216517935150) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 118761215713360) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 8560226100085774745656) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 116559910174766) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 936833943771676680) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353237) (lf 9002947931467330224136) (lf 16980353237) (lf 16980353237)) (lf 3293455)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 1130494775867523092) (lf 2056347) (lf 2056347)) (node (lf 7986798663) (lf 738671705970737172) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 10773132750418740527108) (lf 9371756731943835041836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126458200121478) (lf 1130534359494672422) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735787) (lf 7674737337554715590692) (lf 140203907735787) (lf 140203907735787)) (lf 16912769148)) (node (node (lf 95119232770189) (lf 100060793208886) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482325) (lf 138004682965102) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323383) (lf 1062968273274765392) (lf 140204310323383) (lf 140204310323383)) (lf 963862689703706652))) (node (node (node (lf 92368171745412) (lf 105565330604086) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107957927) (lf 698139315498287116) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321433) (lf 7305649320498383061004) (lf 15101321433) (lf 15101321433)) (lf 3211559)) (node (node (lf 810733704834072708) (lf 819750800967778350) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 747682760361295894) (lf 12953559197) (lf 12953559197)) (node (lf 197919140266084) (lf 8560181044298291658772) (lf 197919140266084) (lf 197919140266084)) (lf 3178857)) (node (node (lf 10847144912193109418018) (lf 9371909854331165917228) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758980237) (lf 130852286480432) (lf 13758980237) (lf 13758980237)) (node (lf 132507124990184) (lf 9076861023945032040484) (lf 132507124990184) (lf 132507124990184)) (lf 1008900885470511148)) (node (node (lf 61026184060943) (lf 9298077853035035983936) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804653068487) (lf 1130538762238869612) (lf 135804653068487) (lf 135804653068487)) (node (lf 1108019664322756792) (lf 9076897092324469669996) (lf 1108019664322756792) (lf 1108019664322756792)) (lf 9298023790048298139676))))) (node (node (node (node (node (lf 155653) (lf 8265060165114212745244) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 9371900858127027437632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 972854494452875272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827)) (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 747682759690207244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976714764496) (lf 828739301008605196) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375405)) (node (node (lf 1237015) (lf 1144009974139043886) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 891797948437413910) (lf 12684992669) (lf 12684992669)) (node (lf 16175145191) (lf 1098997066267262996) (lf 16175145191) (lf 16175145191)) (lf 3539307)) (node (node (lf 100616656707719) (lf 810743595270570030) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832738445) (lf 138005219033136) (lf 14832738445) (lf 14832738445)) (node (lf 1990771) (lf 972891879862042662) (lf 1990771) (lf 1990771)) (lf 819754099167117364))) (node (node (node (lf 872488965) (lf 1376328) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 9298122895628379537484) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 8559964864919107715080) (lf 1810635) (lf 1810635)) (lf 1148555360443678910)) (node (node (lf 95118293049477) (lf 14227767368) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 738668407435853838) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 153935386148872) (lf 11274928200) (lf 153935386148872) (lf 153935386148872)) (node (lf 17114325167) (lf 747687708499165220) (lf 17114325167) (lf 17114325167)) (node (lf 13429720636300764741676) (lf 7674674279463350894614) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391869)) (node (node (lf 128105521160357) (lf 918829986730311726) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513262256791076936) (lf 118760544624710) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664576213) (lf 1062963868517138480) (lf 139104664576213) (lf 139104664576213)) (lf 131956429054048))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 698139315229851656) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321693) (lf 8781478916191355863048) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 14026924169) (lf 1966158) (lf 14026924169) (lf 14026924169)) (node (lf 1548443) (lf 118757658837006) (lf 1548443) (lf 1548443)) (node (lf 2007269) (lf 8560226076996030562318) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 1843357) (lf 138554572603516) (lf 1843357) (lf 1843357)) (node (lf 1630279) (lf 891803996086911014) (lf 1630279) (lf 1630279)) (node (lf 139104127393965) (lf 891802890870849572) (lf 139104127393965) (lf 139104127393965)) (lf 1144003926019784732)) (node (node (lf 8633859947400709554314) (lf 8265006135112823734324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287651155091538) (lf 1071971070926241872) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 13798732086115580952630) (lf 8781587036667273412678) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 139649654702126) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 1130531058946473992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 1108004264716713992) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 3556941843) (lf 17047617662) (lf 3556941843) (lf 3556941843)) (node (lf 4362575901) (lf 936833944576983060) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 8707601874500905631764) (lf 15638257863) (lf 15638257863)) (lf 3408215)) (node (node (lf 125905692598437) (lf 9371810775139363586092) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 138001057775664) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 9076689887159191650340) (lf 140203773485231) (lf 140203773485231)) (lf 139649252352126)) (node (node (lf 1062944631225090188) (lf 1008906378532208694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 1130534363923857512) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 8781695128555888640080) (lf 16577896633) (lf 16577896633)) (lf 1080958479038251036)))) (node (node (node (node (lf 1106053) (lf 7896161312436369653788) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 9371909865326282195008) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509781) (lf 972855593964519432) (lf 123709622509781) (lf 123709622509781)) (lf 2072701)) (node (node (lf 42334217805837) (lf 139650191573046) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 828747552983023628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843843) (lf 1098955282677366796) (lf 843843) (lf 843843)) (lf 3457327)) (node (node (lf 100065692762246) (lf 1008905283852566580) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 936831194120192022) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 738672805482364950) (lf 132506789388457) (lf 132506789388457)) (lf 3285391)) (node (node (lf 127005875364007) (lf 819750794927980590) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 1130517868027969592) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 9076861025044543668262) (lf 16443662515) (lf 16443662515)) (lf 1135006073083625524))) (node (node (node (lf 2483134469) (lf 14362673238) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 131955757334606) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (lf 8523849825)) (node (node (lf 1171471) (lf 16912449608) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 698140415144149006) (lf 12416639145) (lf 12416639145)) (node (lf 7315726437) (lf 972867688995258382) (lf 7315726437) (lf 7315726437)) (lf 3277113)) (node (node (lf 1269907) (lf 138549740404808) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 1130512369127571492) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132507057873069) (lf 8560181045397803286550) (lf 132507057873069) (lf 132507057873069)) (lf 3539325)) (node (node (lf 1044936279962468516) (lf 1135002771931119662) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16174948557) (lf 1062958374113345606) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 135254426697776) (lf 16980549813) (lf 16980549813)) (lf 139654084190334))) (node (node (node (lf 4764803079) (lf 139649520484396) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 747682759421771784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389369933) (lf 8707754990291166740488) (lf 8389369933) (lf 8389369933)) (lf 3293449)) (node (node (lf 1712269) (lf 123159530176596) (lf 1712269) (lf 1712269)) (node (lf 1564827) (lf 1071941932995690510) (lf 1564827) (lf 1564827)) (node (lf 7449944167) (lf 9076861011850404134926) (lf 7449944167) (lf 7449944167)) (lf 3342663)) (node (node (lf 303139) (lf 6715398563727063498796) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 118758397141030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368015970476) (lf 1062939679261065252) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 12215148598)) (node (node (lf 59926672416805) (lf 131953475567668) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287651155091476) (lf 1107999867945271376) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 17114783975) (lf 1071975471858434118) (lf 17114783975) (lf 17114783975)) (lf 139648446742556))) (node (node (node (lf 13356032135) (lf 12080234548) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 1130534357481406472) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604055) (lf 9076842994153359736840) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 5704687637) (lf 94569274867756) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 1062934734143586324) (lf 8389107765) (lf 8389107765)) (node (lf 16040911015) (lf 7305739396888977145876) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 6641602578041397330052) (lf 131952938647596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 114359611818032) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 8781587017975575740452) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 810742501865848876)) (node (node (lf 1433647) (lf 9298113876334496874550) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 1130538761970434152) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443580633) (lf 1071984269159415912) (lf 16443580633) (lf 16443580633)) (lf 7084360458003596869660)))) (node (node (node (node (lf 1138823) (lf 1080981568782778396) (lf 1138823) (lf 1138823)) (node (lf 1071952929991475342) (lf 954875276826345544) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159866687700) (lf 7674512142180183867400) (lf 123159866687700) (lf 123159866687700)) (lf 1139548161054703836)) (node (node (lf 9887797121271134789642) (lf 116561118134336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9076653869361651826838) (lf 936833944040112140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 972891878117212172) (lf 1892581) (lf 1892581)) (lf 3309873)) (node (node (lf 117659959222406) (lf 105564391145536) (lf 117659959222406) (lf 117659959222406)) (node (lf 4228309039) (lf 1044920335768289302) (lf 4228309039) (lf 4228309039)) (node (lf 7449976939) (lf 972867689532129302) (lf 7449976939) (lf 7449976939)) (lf 3342709)) (node (node (lf 8486322024707295297670) (lf 7822284274044454305838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 1062950677531951160) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 1071957873766367280) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135007172595253302))) (node (node (node (lf 11074084997) (lf 17047027838) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 1144046261109768278) (lf 16308920467) (lf 16308920467)) (node (lf 2056403) (lf 891787497708060680) (lf 2056403) (lf 2056403)) (lf 211114554818624)) (node (node (lf 1216014783430647814) (lf 117661435084876) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526441) (lf 1130494775464869902) (lf 12953526441) (lf 12953526441)) (node (lf 7852564517) (lf 9002749776382260445198) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 138549740404814) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 1044925283906158628) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 9076861016248450646038) (lf 139104396091621) (lf 139104396091621)) (lf 3342721)) (node (node (lf 1044936279962452104) (lf 9371909855430677545006) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430150867) (lf 1130537660177088582) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 8560181064089500958776) (lf 139104664461525) (lf 139104664461525)) (lf 95667980976156))) (node (node (node (lf 2617434119) (lf 11677532206) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 828747552714588168) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (lf 3162383)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 1130485979774369812) (lf 2056371) (lf 2056371)) (node (lf 7986864231) (lf 7674521155976508391444) (lf 7986864231) (lf 7986864231)) (lf 3178833)) (node (node (lf 1400995) (lf 1080959579623637036) (lf 1400995) (lf 1400995)) (node (lf 14362927238) (lf 1062940781927301158) (lf 14362927238) (lf 14362927238)) (node (lf 69826438291503) (lf 972878685588095012) (lf 69826438291503) (lf 69826438291503)) (lf 14362632278)) (node (node (lf 90673421238059478307651620) (lf 1080981570393391156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443449557) (lf 129756868862060) (lf 16443449557) (lf 16443449557)) (node (lf 16577781943) (lf 9076843028238220197958) (lf 16577781943) (lf 16577781943)) (lf 864783497901375516))) (node (node (node (lf 1188989884648439812) (lf 16107601972) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633159703) (lf 1130538755527983112) (lf 65424633159703) (lf 65424633159703)) (node (lf 139653010940118) (lf 6051207673089068548108) (lf 139653010940118) (lf 139653010940118)) (lf 3227941)) (node (node (lf 117110136283283) (lf 1008900885806055468) (lf 117110136283283) (lf 117110136283283)) (node (lf 95509714830349899516968988) (lf 1130537656821645332) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297)) (node (node (lf 8412526040113556504708) (lf 1144008871808450604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 127553751547952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107217) (lf 1062968270321975332) (lf 132507192107217) (lf 132507192107217)) (lf 94568939323436)) (node (node (lf 26941189316623) (lf 105558351347776) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 1108015258624950299) (lf 135804250415255) (lf 135804250415255)) (node (lf 135256306680024) (lf 9076861061328427384936) (lf 135256306680024) (lf 135256306680024)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335435) (lf 11678318638) (lf 1335435) (lf 1335435)) (node (lf 1369129474381430828) (lf 131955086180428) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 679963) (lf 675614714117668872) (lf 679963) (lf 679963)) (lf 9335178535360133824700)) (node (node (lf 13758472325) (lf 138551351017536) (lf 13758472325) (lf 13758472325)) (node (lf 3825655861) (lf 1062934733606715404) (lf 3825655861) (lf 3825655861)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 3825393673) (lf 1008911880922333248) (lf 3825393673) (lf 3825393673)) (node (lf 12953575599) (lf 1071941933532561430) (lf 12953575599) (lf 12953575599)) (node (lf 16040943787) (lf 828744798566744086) (lf 16040943787) (lf 16040943787)) (lf 3342711)) (node (node (lf 101716168335497) (lf 918829986596061230) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 1098979474550980664) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724904574675183108148) (lf 1044943972181000240) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10939383880))) (node (node (node (lf 1155205) (lf 105564659515436) (lf 1155205) (lf 1155205)) (node (lf 29140480991253) (lf 129752774959212) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956932425629850) (lf 7305739390291907379208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3219847)) (node (node (lf 9597722761) (lf 139651667968076) (lf 9597722761) (lf 9597722761)) (node (lf 94905178124558540946620442) (lf 891797947900542990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241445) (lf 118756785651726) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 10537312397) (lf 1144031964371599446) (lf 10537312397) (lf 10537312397)) (node (lf 14228750468) (lf 1107975678689460260) (lf 14228750468) (lf 14228750468)) (node (lf 139104396091565) (lf 972868789983297572) (lf 139104396091565) (lf 139104396091565)) (lf 864780749122306076)) (node (node (lf 11611234443) (lf 7896026217641687826484) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 138003206504528) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8781587028970692018232) (lf 2023543) (lf 2023543)) (lf 10469572636))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 1130517864806744072) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803997) (lf 9076734907762302648328) (lf 14832803997) (lf 14832803997)) (lf 3375385)) (node (node (lf 14161207443) (lf 16107962464) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 85222083657748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798631) (lf 6789140490831622602772) (lf 7986798631) (lf 7986798631)) (lf 3424597)) (node (node (lf 10773348923200854310916) (lf 864785691690139692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 1130537658029604902) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 972886382169604132) (lf 132507192090799) (lf 132507192090799)) (lf 17046986878)) (node (node (lf 103915460010125) (lf 1008906378532159542) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803989) (lf 134154915373172) (lf 14832803989) (lf 14832803989)) (node (lf 140204310192311) (lf 1071975472529522768) (lf 140204310192311) (lf 140204310192311)) (lf 1144006674798854172))) (node (node (node (lf 1006739467) (lf 12214403126) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 1130484879725854732) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321425) (lf 7674584201973245181964) (lf 15101321425) (lf 15101321425)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 95668786495534) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980123837) (lf 1130494776001740822) (lf 16980123837) (lf 16980123837)) (node (lf 1621353597059760200) (lf 8707754996888236507156) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211625)) (node (node (lf 10847144907794593103878) (lf 1135039059036438572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832771277) (lf 138004682096688) (lf 14832771277) (lf 14832771277)) (node (lf 1085498367919587536) (lf 828753594659766310) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 131952939393068)) (node (node (lf 25841409253391) (lf 9371864829330008408128) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976533143) (lf 1099009161364930670) (lf 122609976533143) (lf 122609976533143)) (lf 135255501242552) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 286725) (lf 1080976071224557596) (lf 286725) (lf 286725)) (node (lf 131403384971431) (lf 8265105220901695832128) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076770979996205891734) (lf 8559919828922833928200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 24740957888523) (lf 123157516910646) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968418983) (lf 1130494775330652172) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 891789696731316236) (lf 843877) (lf 843877)) (lf 3391789)) (node (node (lf 3691175955) (lf 819754099502661684) (lf 3691175955) (lf 3691175955)) (node (lf 16980091053) (lf 1130512368188047382) (lf 16980091053) (lf 16980091053)) (node (lf 132506789404841) (lf 9003074038853966594068) (lf 132506789404841) (lf 132506789404841)) (lf 3195245)) (node (node (lf 127005875314855) (lf 7527082325669036064814) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906480269) (lf 891813891691561016) (lf 15906480269) (lf 15906480269)) (node (lf 7986913395) (lf 1044953871946678310) (lf 7986913395) (lf 7986913395)) (lf 864790095440904244))) (node (node (node (lf 1409359877) (lf 13691584588) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 9371909871923351961676) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 7305649318299359805448) (lf 2056413) (lf 2056413)) (lf 1148555360443547838)) (node (node (lf 112710479093893) (lf 14362001480) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639157) (lf 1107970729880502284) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 6789140487533087719438) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 1269787) (lf 117659019165768) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 90170355744804) (lf 1581121) (lf 1581121)) (node (lf 13429788191944442740780) (lf 972878684648570902) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3416479)) (node (node (lf 128104447385737) (lf 7822338317239982850094) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513262256791060552) (lf 138003206422598) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 127557845188656) (lf 139104664576181) (lf 139104664576181)) (lf 1135030262339436640))) (node (node (node (lf 1006706695) (lf 123156845821996) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299797) (lf 698140414741495816) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 1712271) (lf 16912449614) (lf 1712271) (lf 1712271)) (node (lf 2056381) (lf 1044920335231418382) (lf 2056381) (lf 2056381)) (node (lf 16443547813) (lf 1044953870336065550) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 1843393) (lf 139654084231294) (lf 1843393) (lf 1843393)) (node (lf 47834058006599) (lf 1130512369261789222) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298240007368016167116) (lf 936838887815643172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1376419)) (node (node (lf 1417261) (lf 1080969475765305396) (lf 1417261) (lf 1417261)) (node (lf 1531274456545771540) (lf 1130534362313244752) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17114783987) (lf 9076734941847163109446) (lf 17114783987) (lf 17114783987)) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 1062934733338279944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 8707908112678497615880) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 29139004465171) (lf 139654889193596) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 1130517865612050452) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 828743699055116308) (lf 15638257831) (lf 15638257831)) (lf 3359067)) (node (node (lf 99517145063557) (lf 918828887084433452) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 108856349163547) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 972891879727824932) (lf 140203773452463) (lf 140203773452463)) (lf 783720896249823267)) (node (node (lf 1062952877763674252) (lf 131953609785398) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12617996332616565440534) (lf 1099005862830047336) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577798361) (lf 9076843033735778336848) (lf 16577798361) (lf 16577798361)) (lf 7084333436405832597532)))) (node (node (node (node (lf 1138821) (lf 8265096193911231774748) (lf 1138821) (lf 1138821)) (node (lf 131404458745999) (lf 1135039060378615872) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384981) (lf 666607514862911496) (lf 14564384981) (lf 14564384981)) (lf 8389566573)) (node (node (lf 9887652997285959254020) (lf 12885491776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925158) (lf 1130504670935449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843811) (lf 8707691942095406694412) (lf 843811) (lf 843811)) (lf 3178801)) (node (node (lf 117657878806662) (lf 864791195288076342) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362592311) (lf 1130517865746268182) (lf 4362592311) (lf 4362592311)) (node (lf 15638241449) (lf 6789140491931134230550) (lf 15638241449) (lf 15638241449)) (lf 3482023)) (node (node (lf 8486322024707362447522) (lf 7896026214343152943150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523106831) (lf 118759605100600) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 936849882931986480) (lf 16577880275) (lf 16577880275)) (lf 1144013272338382900))) (node (node (node (lf 2483200005) (lf 15033761888) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 138554572243022) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 7674593206973476683784) (lf 2056415) (lf 2056415)) (lf 8523849793)) (node (node (lf 1215997189164187654) (lf 17046683720) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288703145) (lf 1130485979371716622) (lf 106115288703145) (lf 106115288703145)) (node (lf 7852597349) (lf 8560027918612425900046) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 1269899) (lf 139649252048968) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 936838887815544859) (lf 12953575609) (lf 12953575609)) (node (lf 139104127639757) (lf 972891878788300822) (lf 139104127639757) (lf 139104127639757)) (lf 3359103)) (node (node (lf 1044928033423917192) (lf 1144009971320078382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 1071965573368102982) (lf 16175079633) (lf 16175079633)) (node (lf 16443547861) (lf 1108015258624950320) (lf 16443547861) (lf 16443547861)) (lf 1144052854756982908))) (node (node (node (lf 1543626759) (lf 98967723868206) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337364) (lf 1130494775062216712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241755165) (lf 9002902895471056437256) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 1712265) (lf 16107864148) (lf 1712265) (lf 1712265)) (node (lf 2056383) (lf 1130534357884059662) (lf 2056383) (lf 2056383)) (node (lf 7986815079) (lf 675621311187435540) (lf 7986815079) (lf 7986815079)) (lf 3391821)) (node (node (lf 319523) (lf 783720897994670124) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 138003206160422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 1098968476816900132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 12886237248)) (node (node (lf 33538393350157) (lf 7896161325630509187124) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564368595) (lf 1130538760359821392) (lf 14564368595) (lf 14564368595)) (node (lf 17114783959) (lf 1098997069622706246) (lf 17114783959) (lf 17114783959)) (lf 783718704608559132))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 1098963530357309448) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321431) (lf 8781713103371979554824) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 46732801187861) (lf 918828893258481708) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 1071941933398343700) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 7674674278363839266836) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 8412526040113757855906) (lf 1080976072298299436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928820162573) (lf 138002668585008) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 9002947946860493013028) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 810742495423397932)) (node (node (lf 26941189349415) (lf 1080981570527608886) (lf 26941189349415) (lf 26941189349415)) (node (lf 122610110881991) (lf 1130534364192292972) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580601) (lf 1099005866923688040) (lf 16443580601) (lf 16443580601)) (lf 7896017197248293535772)))) (node (node (node (node (lf 1204359) (lf 1135039057962696732) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 16106766408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761939) (lf 972858892499451912) (lf 761939) (lf 761939)) (lf 1139548161054703804)) (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653868811560468630) (lf 118757658820620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 8707800028486463782924) (lf 1925349) (lf 1925349)) (lf 3326257)) (node (node (lf 963870385950048390) (lf 105564391194688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 1130531059885998102) (lf 8523341879) (lf 8523341879)) (node (lf 109412288176133265261412394) (lf 8560027923010472411158) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162487)) (node (node (lf 101716168335525) (lf 1080969475362652206) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 1130533261190987832) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1107986671322202160) (lf 2007157) (lf 2007157)) (lf 963875884313002048))) (node (node (node (lf 1122437) (lf 95669054717996) (lf 1122437) (lf 1122437)) (node (lf 8929043885775664726162) (lf 9372081014206750490710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 936823494652854280) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 11745222795) (lf 123158993305676) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495992488) (lf 85221681004558) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15906709733) (lf 9076536752677232869390) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 10478164998020038606868) (lf 963886879764824148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15369674957) (lf 1062939682415673380) (lf 15369674957) (lf 15369674957)) (node (lf 132507057823949) (lf 6789149506826970382372) (lf 132507057823949) (lf 132507057823949)) (lf 98966985793588)) (node (node (lf 1400875) (lf 1135039059170656302) (lf 1400875) (lf 1400875)) (node (lf 16309199059) (lf 1107994370387132486) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 8781541992974418231352) (lf 139104664461493) (lf 139104664461493)) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 112161863598126) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 891797947497889800) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980386013) (lf 8707800026287440527368) (lf 16980386013) (lf 16980386013)) (lf 3211535)) (node (node (lf 10134659219) (lf 16107880534) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 738675560972320788) (lf 1400987) (lf 1400987)) (node (lf 7449927751) (lf 972859992816402452) (lf 7449927751) (lf 7449927751)) (lf 3244369)) (node (node (lf 1466531) (lf 7527082324569524437036) (lf 1466531) (lf 1466531)) (node (lf 15436669062) (lf 1130533259983028262) (lf 15436669062) (lf 15436669062)) (node (lf 69826438094895) (lf 8560118002699601379364) (lf 69826438094895) (lf 69826438094895)) (lf 15033720928)) (node (node (lf 90673421238059478307651596) (lf 9298023804341949300790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564368533) (lf 138004548747372) (lf 14564368533) (lf 14564368533)) (node (lf 16577650871) (lf 9076861042636729712710) (lf 16577650871) (lf 16577650871)) (lf 92369446354972))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (node (lf 93694038668630720082395158) (lf 698136016963354636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843297) (lf 738667307924226060) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 117108525670533) (lf 131952939434028) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 1130538756333289492) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 7674737328758622568468) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 1368103) (lf 1080981569856520236) (lf 1368103) (lf 1368103)) (node (lf 14027432139) (lf 138004279394352) (lf 14027432139) (lf 14027432139)) (node (lf 132507192074449) (lf 1108004266595762212) (lf 132507192074449) (lf 132507192074449)) (lf 94568939372588)) (node (node (lf 61026184060967) (lf 918839882334961728) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164807) (lf 1108015261108060268) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306679992) (lf 9076897090125446414440) (lf 135256306679992) (lf 135256306679992)) (lf 7527136358968959959068)))) (node (node (node (node (lf 1335443) (lf 12080971828) (lf 1335443) (lf 1335443)) (node (lf 167129056133164) (lf 8265096220299510841420) (lf 167129056133164) (lf 167129056133164)) (node (lf 104576584825608356753915930) (lf 7305586267904576503816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523800687)) (node (node (lf 11611119757) (lf 139650862661696) (lf 11611119757) (lf 11611119757)) (node (lf 4362543159) (lf 1071941932861472780) (lf 4362543159) (lf 4362543159)) (node (lf 1990887) (lf 6051198666989325418510) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 3825377289) (lf 131954281611328) (lf 3825377289) (lf 3825377289)) (node (lf 17114341567) (lf 1130534358420930582) (lf 17114341567) (lf 17114341567)) (node (lf 9224444023324234301610) (lf 118757322522646) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 128105521160359) (lf 95662746697774) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395977) (lf 1130538758749208632) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 1062958370958917680) (lf 16980549875) (lf 16980549875)) (lf 16107462728))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 698134917183275016) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749)) (lf 3227907)) (node (node (lf 1171597) (lf 14227767374) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 1130512367651176462) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 7674737325460087685134) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 12684861589) (lf 131956429095008) (lf 12684861589) (lf 12684861589)) (node (lf 15302492292) (lf 91269867372582) (lf 15302492292) (lf 15302492292)) (node (lf 132507057627309) (lf 8560036937906308562980) (lf 132507057627309) (lf 132507057627309)) (lf 954852741669879836)) (node (node (lf 15772000427) (lf 1080963978207084596) (lf 15772000427) (lf 15772000427)) (node (lf 16309182611) (lf 1044949473161969744) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 9076861034940148318264) (lf 69826975031351) (lf 69826975031351)) (lf 112160655638556))) (node (node (node (lf 11208302727) (lf 123156980039726) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 118757658787848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353229) (lf 1044953869933412360) (lf 16980353229) (lf 16980353229)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1130504671472320532) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 7305649324896429572116) (lf 6912794663) (lf 6912794663)) (lf 3490133)) (node (node (lf 10773348927598900822020) (lf 8265006130714777223212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 1107976778201088038) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 8560181053094384680996) (lf 140203907735783) (lf 140203907735783)) (lf 94569275613228)) (node (node (lf 130303739076749) (lf 1135007169977581622) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 138005219836022) (lf 16443416725) (lf 16443416725)) (node (lf 9372058511608756486326) (lf 1098997070293794896) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 6641602571436743295004))) (node (node (node (lf 9597722763) (lf 112162400469046) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 698140415009931276) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305049) (lf 972867688861040652) (lf 15101305049) (lf 15101305049)) (lf 3260711)) (node (node (lf 954862087519248530) (lf 95668786544686) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 85222217875478) (lf 12685058221) (lf 12685058221)) (node (lf 1621353597059760200) (lf 972891878654083092) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009)) (node (node (lf 10847144912192639614982) (lf 1144046258291195948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906513101) (lf 134150821412912) (lf 15906513101) (lf 15906513101)) (node (lf 132507124990160) (lf 118758396264486) (lf 132507124990160) (lf 132507124990160)) (lf 95668451000366)) (node (node (lf 34637770711055) (lf 131954280874048) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 1130537662861443182) (lf 135804116066455) (lf 135804116066455)) (lf 134155989614776) (lf 85767142047772))))))
set_option maxRecDepth 524288 in
private def p24684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5a7a4cd5309b630a47a4806b1e613d2626d8e3b1ad13c06036835689b735a47808d6709b63d24614805f1a760174689826d1ab6137c0228d690bce17b46b88d6f07ca161c2e1871b0e1a19fc7934f519e32144a7a4cd691ace17cc79b8f491aa53d2e391870689b735a477f84db1acd1aae0d0807a89b7354c6ad8f4b1852351c6b485ed1ade179c6b884db1ea234ea26dc32b0b0e136c02c826f1d361a0c33c86bb0e421c7435585c305460f8c1f282451a263aac6704f519ad23d3e0d08f4d806e01ea7a5cd531ad23cdc7a4c11f19c1195639086549e8f183c2934f4586da02427a1ce85043d3d0605d8f3f83da087a79ec14f1df205f413581ed021a3cee00d80ba9e2f053c78b4f39806601ea79bc4bb1cf51c56341859d0d761c52797c1d11e5d3cd674d8f338cf21c8477ac68f1de939ee1eb8e7a8d5f1cc435782bc9e6304746894f2f819231f2777c14f1ddd3cb6085834e9e5712dc28c85730a953ca626b839306993c9e1368ef89e4b054c4a44f239d7602ca37cc5c30df21a0a790c2f903c13c7e2eb84069e3b02cc78dc6590d913c6624b856a9e2f05f41108e859d0a19e278ac26d02fd0a0e1fa828302213a6e0a78e9a9e2714542924f1189ca38e2787c4a100413c3619a82751d923be4771cee30d953c2e25b8385807a0e1c19f437b870a0dec21e43f787ee10f2144c5c709510a1e143828905b91be635d871c89271c8c37c84928327054c0c94f098e421c5a74dc4dd1d353c1e28c854a85030a040c94f058ae63c0e270856a9e03354c77fc5f31acd3bf62b98e30843b0cac10e45c58ae615aa2e0c1c305b9122e2e2848b0b813bee0a784dd04ea05fa77cc14f09be05fa72ec4e71cb93bde39386ef08f13bd619582209de70f8c0884ef189760d02777c1f502f93bb60f680ba827b1b2c771817c807304f401c8e709dd712ec068803d06813b3676686829dd3003426283d506813b9e00680171dcb0f5c07e4ee38dd61a02770c4ad09fd3b7e27485df1dbb128c2b84edb89fe0d3476cce790df53a360fb817c88133a341104407880e10ac2044ed780da38ba76ac3b508093b4e2c584c509513b4626283d51cfd3b3e13a8e249d9b1aec38184fa9d9700a40128c7c9d93136c1f2834e9d8f1bac3264ec580ba01ea14ac4ef00c20d62149c29305920a52761c04f00fa002a739c14d1ce538960a78e249d8307b42b64ebf9d0e140275ec14f03ea05f40578ebb8cfa196638c86589d730044006810c9d6f00340874e2589a601540bf426980ce0d5a132c269058209924a4c06d1c49250e1f88352928325043198631129125064a0862f1285045621384210646189a088c115002e044275ac5d107b5154606b80fa8a9b154424b854c8d131c3c3444eb389a213fa758c4c902e93abe145828303590f4e1e9843c9d5b0c841464eab81ae043a754c6bb0e0505760a6802d03a60572753c0d702013a9607c82629d47054c0cac4f103293a86229845506851ade15e86c50d6d3a7e1db85949d3b1c8c38941bd82aa06f40104e83809a3a0a74dc26f02fd3a6626f834d866a0d3274bc33500b20d3a74ac2c505ae0782749c04101f93a460a984ed09513a3e2b786468ce701d433987230c913a3637f8e8b8e321a4a744c4fd02fa3a1e2b786fa9d0b1c843474e83866a0d3403a86c70e42191a740c36306ba2962394c7290dbb1c7c36e4e7f806e0d0273ec4a90c12163c21e4e7b80820d021a4c335069139e639086c69cef05340ae4e758ca619d2739c241096200bc0af45b98b721862738c0d701f939be1b2844106e5177630384730bba189a2dac6070b8e189a2d2c5b50b4a12a2736c60508b616ac30e461b88be186a081c6050c32186c2c584bf095103fe07f8011020539ae0a88035098e095c0d181729cd3010419e4e67801618f631e863a9cc701ac7314e658c0e171c313842b0b29198638f86609cc70ffc277835a8c570c943154e6189760cea72fc4bd0336144a72ec15304fe067c0c94e5b896205721edc3230c490f461e883db0879396627885fc9caf13342804e5584660b72729c459071139462d985fa9c9f13941ac4e4d8082040271bc12b1c6d392e06b81128c57181c31546ad8e1a1ab2724c15100860082723c3b50879391626083830675390e37d870b8e421c2a566cacf159a10f2720c4c900860cfa71fc7230ce538f61f983549c7713941ab4e3987e60d62041c12f010538de21e82c7028138d627982129c670c7419946298c0e18a2718c5190ad138be27983569c5b054c0ca4e2b81ae0432079c0f701e60082714c4f306b51c260a984f30329194e38c86528da71cc436946a38e321c22322c6450d45389e302861a9c4b13cc0c946e38e621b8a711c6670ddd1a1e39386869c431a7c38f86688c4b181c3124e1f893e128c2b44e1d892a125c2b44e1b8c861caa70cc15502ae0b7270bc6bf0ccf1c9c3334e1582c20bfc0f04e13849e1afc34ec7270d393846113824e9c1f0ecc1f44e0d89d601ac1ab4e0b8456382a400c2e705ca2002705c1bb05fe0b72704c12908a204da703c311061e262a702c4c506811bde338856f8e4219e22b6c56d093a15ba361c6450d8518e631c86f709251a36387868c8d171cc43454e03876a0f82392c7270e491cbe398872e9c030b041474dff85fe078a321c6430cd937f628f82d70879) (q (ReplayFast.packedGroup 6 0x1ec4a48cab1d5e0442655c2991e612526655805d06aa25246ae838f195932c62ff858b0bf925261aa89491ab932ae14c81ad00ba0d5438c82991da217dc145811098fb0a0c6568d491a7a31ce26f81f50d9b1b3431e4c2989a2140437d86ff1cf21ad41a683a100a60db4639836f165e32c2598c36d06de3584597c4c1067d25266b984d10a021bec73c834d00a632b2246c50f0bce17b42ca84a881a735146548d3919be31ec0a781f500a200ac03e80b30cae196433e817902fa09ac246811301a6399a398c1ad1c521c62393c28319b6327c66c87238e06137c0fa86cc8e431384718471f871e0e34659471b81663aec0be47199aba0d746b946cd8d9a3cbc0be471389da0642387cce306ba337a386c0511d791c262698e88827b135c09e47058c1637f2379c0470c991bae0258eee8dd3016478646e7866a3b2236fc0591e4d1b5e0a68e5a8b7318142dc46c5873639ba09bc129026d184e300861282b705340ad415f829a057a09cc129027104ee094813a826b04a409a4179829e05e21a7c335069d05f60a7817c82f7053c0bd46218c0618821a5c33506950d4619a83508d531b14354466f8d8a19ba35dc6f30dbd198e37986628d2f1aec34b46418dd61902365c6eb0d95196e375865a8da31c3c368469f8e3e1a7a31fc7270c7d1b3e39386ce8d671cc435946a58e621a9235cc70d0e350bd638c82f48d6b1c6436b46518e46194231bc7210c6d145e3828516883f1ba420f46b38dce107a17ac6b905e90af635a82bc8d631acc15e463f8d620af2005c63f001518de31b800a8c831904005470789461522381c4df00b20e3c1a646c789d60d4a34cc0531e511a4e02c8ef88d07054475846798c123a7a0aec4b302b918f602c8e988c37181430d463b80d638f2313c06b1c71188e2738e5e81bf04b406f45958c1216520e2c1550389187630386228c33181c313419182a606420c7c153031d0506095814082eb05440ba417382a205ca0b7c15102dd05c60a881708a3f182c28f46178c0a186230ac6050c2d17763028614846f055c11b416d82a205b2248c6050c3910260348e5c87f70c8c2ee438580da1c22141c05300b2328a114c381067d00e616882cb051d001601c8d5b000a014c11441eb876a100201cc03903d601741aa83f31acd08a64a48caa82ff134c0a78c2902fd07ae01c8d130452017c0618cab009e38bc00241e583ca0b0c0f542299a2634ec6b3803900aa00141fd84d301ca35c413a8e250d061aec3818f5909f60fea0fcc4eb06ad03961f88294812b14642a340059ace351c0fc800519c1001e2608384800b00e41fd8d5b006e08a40028ed11ade001c7ac814f09a20cd406480c318fa32ac015807d03ea05f433d82830e4635c431d85870016039404a4229800a0fec0a78d5b09a20cd401c8d1301aa030c0648cab18fa07d4015817d1d8618f433d41f9800a0fec6a380391ab600dc7ac814f09a213dc1eb8341092a125c26084fb0df61c8433c817d03da07dc6b685830ad507c60a784d1066a3acc37d87210cf21b1c796817e832b0c8470540079eb200140bb83fb1ab6134478a400587f6356c26880391a76017c6b38f59006e3b4403d819d1aa6351c0028ce10236001c689409580561944389859d078603ac7a2833c800f354c1fd84f70bee0cac0ca84fb03da1022002c039006e3d641fd8b31165e03841eb8341067a13041b68d6b09f61bf437f87230e32032406187070ca21a643498c7d19563b2c03e81d103f207c404a82230126149c292845105ca0a8414f8007000a124409b82290cdb19b415e86f30d693d6601c83fb095e3b446b74f319da217da797c6bb0d053c561fd8d3b1aa600e427b81ad09f6385c37d8d130e4219e43274ecb80723cbc10f436986d20e22744c14f03ee3a2270bc0371d8918ae239862a98533a1c27f4949818600e2140c1530501250e27789428db71c9c36d43dd9c2e0cb21e9c3dd07a500e601c8d468e2f053c0bf464f829e134c78a413d829e3ca4100813c832b01a40a9828b03290d660208020807330a41fd8d671ebe00e476585eb0be2193c6b88d6f099e12bc2c384fb0df61c8433c871712923cc41ac83e307e6170c689826b04ea3c9469d4f3189e613ac69d8d6d1d1b053c7464ecb8072359c6148d531d960fcc7984ecb9aa600e4614811d023e344c670806b1d5525261fd806d00ce34ec3268caa8c9f012c32781531a75193e02580491a76344c13f89488c9b134c77740399ace30a41fd8d5b06c200e42f88d6f1ec21c04375864d1eb2013419a85eb1ae20fec1b085f11ade3d8437d87210d8e3b2468984d1069e0f8c38086eb0c9a19e406b83d7008204041538f5d022634ec0318eef195500e66148d53023e359c6148d5b1aa60474689804d07f60d842688ce107ae00e476580750c9e1aec38185009def3bdc36d4f61895e3aca140c4f105013d7e61483fb09ee06bc0da85eb0be20ab46b88d6f099e12bc27d86fb0e021c8437586c70c9a3d7476b8d5a9ebb0fec267833506c201341a78ec907c6344c034811301ae3d667ac8ce09eb713cc71c4f59809a0fec1b08f57804e01d277fc6eb0c9a01d2754c06d1c5135a63278ea909f9136e754864e87f7136c77f8d6887ef0fec1fb4f558c9a087c37586949e2301ac7884f4988b20f8226dc4db1ad213947a48f5380c2) (ReplayFast.packedGroup 6 0x2732614c1f511f92cc62d9867893a712f40b842838d6a0a0c72049cd818633321d2ce3f0749272e7178dd693871c042814949819e37a20eec1dd02d924961c08de88e470d5c6eb419589ce12f40c9819102e606540b84719899205c2389c1f91bf11a9e6eb80611c7508f632486471c7e15bc0af8e7702fa1c5c174823d03720c5431f86a704f11b3626f805903ee0e34366470f841a1b262768e2c8d1f083438946598b3e12a232bc31b0665193e029869903f63c7227cc2330cf1123e0e184a8874b1bf427c434b83f61562084c3df0685034e24e85468103147404081c4816b11dc0a440b188ae1772045c0550c9d00ae028872280170014069800b016a017c0158ca11e9a06840ce8caf194e140c37f86b5195a00dc08d8c9f07ae105419e847706da0e9a015c0b500be3d3c05a805f1e9a0014069800b016a1c3c027805f1c520674015838f124a01e406489491386046c1c7804f18523204671808b06961b2435a87190749022e027807d071e0cd408480b10cae195432c868f0daa1b2419583a1069a088c247808b1ccd270e6148d56929330a46b9492781ea037a492cd4b1a9213441a68e790df63b446a78033895e13fa015cd5f005600cc6ae80c918f62cc428186ff0d6a0e9c38cc47707ae1052387c05f1c523444029838f1a2d02d600580d3016a1c3c6b38ca9194632843748cb70bce32b2387c0b50016034c002870f0e321c9e1c789248e33034c05a8d671a22342c6ae470f83521c3c1c78e010e3234dc08d87271e6e31f238cc05318e627346a1470f8352359c6558d10852b042c43e40b58016034c05a8ca1194632bc02a84d3052a249c08587170ade35c214ac0b5194606b40698ca1001635ac65486e9052a32da386c7171dc60d3a14ac5eb195902d600580051ad602d40648925071e357c69c8d4518f6134c03e870c816b35ac00580d3000a02d41c78d5b1abd02d614a804f035a01e4064870f0e320d2c3648e790d6a1bec05a8d3f09a20e84398c4fd06da38e238cc3e518fa02d42f58d408e1f357c69c8d4518f6134c39842959a220e3c705402b8e1e3542005c005001600ac651805f1c523d3c4e5402b81a6002c6508719000a00ac2f9800b000a1c640698ca100563cdc64f811b194d00ae4e58caf052a134c7688cb7196a09d42578ecd1c49002e005805f1e9e00aa387c11b19bd00ae005805f1c521c640698005129200dc03d819d13a6270c015838f0e1e105473f81470982160c19589fe8e1f274c1eb811b0e1d00ae00280c91a2a270c4e9832b02361c3c1eb84151cfe051c26081e51ac2160c0e8896080171c6469d85f3000a1c646b58d3b01a6032463a800b1a6e3cdc08d8cd88017001438c8d6b1a76034c0648c751a1600141c783351e6e336c0a7804f03ea31dc63c8cdd00fa0354015800b0165336e6a1811b19b5342e2f98cab9a72013c6a8826d1a7931d66888d0b1a1a31d41c7805319551cc603e87309aa700dc687c4bb067d31de0698d0f009e09b469e86df0cfa19640648d53009e31dc03e80b09a7b393c6a24d0f9a22343c6858d0d00a6354a69dcd6b000a35546b180050e323b4469e80d31292013c0648d15138601f40fa873102fa0e3c2b78d5f0df634ea6b1c4d309be357a6aacd3906ba34fa69ecd7906ba358a68acc8106ba31ea398c1f50e351c6600287190e6232b238cc03700be38a403d81a10e311cc600280d30e6235ac38c8d15009e03246a48c7f00fa17a46ae838f1a7a35dc26f81f507ca02cc78d83508e63001406987311a2a35540278d49019231fc03e8e5b071e34f40fa8f230dbd396e0278d3904da393e0fa8f3302f11cc601b80611c9e1cc403d4e0180a638046854e3989560cfa68bcd1709a20d3476c85029c17342c0288d111c0331cc68649cd84da27326fec42b0909002e32c800a9ae31bec281c503090e14026b7c0d5005601f4733417f895e05fa6b6c3df1c0935ae03083549acf01847274ce188e21212596cb2b165a10f24a4cd1706ba3442069c0d30022017408740b580a61c0c3648659016202d403e81f518ed034e02e800512920d54069807b034206a46a18d37194e354426f805103ea0e3c67040d380ba01ec02e83551292001406980c91ace06746538d571aa20e3c6144d67835a359615681109ab734e46a284d31d7e1932069c05d06aa252400287191396274c4e1819d0192034c1c78d5f1a721934269856f0be21bec6b18d3b895e13ea670c17d0cfa1964059807d019231e2141c36d0741034e4e589c301a60d741418d3f19563202326c0510c993296269817c93a7355c1ae8d50939732bc1ae8ca8938735141ae8d4a9293017400283551292338476281a1138634ec4e9838f1d561c9c14c85110bda32d413282451395274e2888a16939b18f477186929387017476281a106aa0a6469d89cd073a0e3c1a38ca51da23cdc1958cb504ca327c12289d3028e270a4e6cec51e6e06842f389cc9aa7137c0fa89e786563c5a4e6c2990a2217b413289cd053a0a844f389ff0636351e70083329a7732a469c8d4500a207d42f38f351ac93386002894900ba0d5403d80c903423382689c67f0d5a0a8e19582a299c300146ae8283195a352463f8d3d19670e3c655c1f500fa137c38d40d3995231ec03e8d391a8a07d402880d30166035c32c81130cfa09ac0bc494980ba))) (q (ReplayFast.packedGroup 6 0x57c3798ca50e2e089c17481fd03fe1abc34281d687df032c02081319be60f5c2648340812337cc1f78df5019601046b68dfb095e04fc6c684d3000231c4666807d07ae0d0419e84c906da35ec048867b0aa102460008c71004a194471f809102be04c411c80fe8aa31bac6d743ef995a032e0008c711a12032c0c742a38482056a065cd09054637d40658dae850b13241f740cb827e36340008c71004e333402382830c9a1a04763807502320d8469a8df30196375a13ec5771bd109ee01f8cb2827f04fc6fa8cb5027e32ac6fa418f823e36fa09fc13f031e24ac14184ed000234dc638420b807e131c12e8172831f063c1058dd684b700f419e418f800231c46668df3031e00a46bd819704b636fa0c7c18f095612c42578d7b19b637ea0c7c00118e20d842688ccd008e0df209fc00118e23334023813f031e082c6eb8d3f1af6065c6df8df304b7000463880471a7e35ec02184c90682000463883d70351082e14184ed1e01081e25889ca83b713240218342831f14446fa413f999a04fc65b8df4827f0004638828309da011c0c781db027e1c8c6bd413f800231c409f803f0353047c684413f850613b40c8820b03260a640008c7103520b04148811f1a1204fc12d855083b700046388069194d06a614184ed000231c45fd8bf70416081c16e811d1a6a01a41428192831f0004638828309da011c5fd8bf71b7e076c0c78f250326082c1038dd7002e003469f8d7b03520b741288237093205ca0edcdbf000231c414184ed008e2fec5fb827d04f6076c103818b05ba352c6a880431af535460008c710e4734fc3914d4b9b7e06a43914d4180ea270e76389c28e633a2c10f41a9800231c40238d3f1af606a41298c9d02da071c3984d3f89a20d8469f41db84f609f414184ed000231c40238191002a00340368dd706c213440ed8d7b1a7f00a4258837c83b72fec5fb8d3f038e1cc464e81a903b51cc6268800118e20d84012807d1a16192476386510e021cc40494d3f82da05c41298497038a0b7269ec51d038934e625d85129a6f0d847808dd6874b12c426683a51395342e012804700e90a0e69b8d391a6a00046388283008a012c0268d8d1bae3d6c6f9428386ee000463882831a1534ee01280749a730ddc0008c7105063274012804900ea34de763870106ee37e465b8e571be9336e1ea83ef80860d021f6c025099a0df66b4807486ef0df41bb8d3486fb32dc6fa800118e20d846eb863b1be50dde65b8df5000231c41b18de906c2375c6f98bfb17ee046468483d7090639a420a837706fa0e061f783ed08790a0e65b8df5000231c4141836306c237a46eb8df3007a0e04114833d092a0f5c3138cda8913046469a434b800201d463842838506000463880bf199a011c03a80bf199a37e465b8df5099a191c763870b0e0236bc27e848909560d2c11483911bd134561008ca483b7076c16e42839bf2000463880291af613241148de905060e4405f8ccc850732dc6fa8023000231c40148d7b004e342468a8dfb095e37e426684fd05061bfa68bc25501f5345626483df04ba0d0c05181749a2713241144d11899a0e3476d4d0d897608a2685c075004a32720cac0430329338e0208d6c845300f41144cdf896a272a0cac19b0329337626c8e8c99b734d408c8d0899b30f8c1ad4cb7995632d61518dbe9967069425e8caf84aa05ca654c027195132b679b8df299570004638811f195337cc79b8d08994f047469a4ca380d638ea650c5ef1bf51a9e26b80250d4d327e1b3851e939b01d4747817c9293135c353c38d1d050a8e2f98df283bb0004638811d023236fc12a8d088353094c0ee400181921a9c0008dbf033a36346d782a31a6a01540d48df509a6068c6bd8c9d005a072c36b86710ade3bbc666805b02fa07dc6fc8e3f0dfa27340fc8dd70d5a03146f446ad86ba13f2353c949193a3d346d7804500c2017c02d8dd71b1a32cc66642a3993a385c0008dbf1be636bc0d181a9033a35ec6fa8d8d0962072c26989cb0ce219d471f856f1d161bf43268ccd018a37a427e821f06ba07dc6eb8df901970fcc3634001800236340658df50546137c35342a38d5a0a8a4e5c02d039639da356cdf309561ab46bd84b513951ab60658df51b5e00046c68035034e328c0b98d35047209b468987128547032c6fa8daf000236346508d3504da1c4c33d867f1c7e1ab464f8d7b006a069c25e817304720a8a64fc0cb1bea37cc7688f371bf634241228c9e9943032c6fa8daf000236346f98f111bae01640618ccd1dde19ec71f8ca0994700d40d38ec49943032c6fa8df31da23cdc70b8dfb1a12069c1228d7b193f00bc0af471380aa09b438b40cb9b5e00046c68df309a6032c6eb8061139a13ec37d856f0e26015469a8c7787e635aa4e6cdf3095e272a389c4d302fa07dc38940cb819637cc7688dfb095e00046c684d31b5e273427f400198ee06646bd80011be6090c4e5ced11bf500064e58df518ee06646bd84b100be327c0008d08993f31dc0cc8d7b139637d4258805f1ce638fc37e8c8109f613443914c81899613ea63ec4c702e531de02f8f4c9397017c7a740019396017c6bd8f39034237d400080cb86ba2522000c4d11d661bf437d8e3f1cf2057c000802d069a327405e80cb199a0e3c6f44c7588421012639c03500f5273637d856f0c9a) (q (ReplayFast.packedGroup 6 0x1dbc4a5863909aa155455385d912b5397e26684fd06c22a4454b80411eb629ec08c8a7e9af70b1416b81e7025e35ec4744e5d806e1d2272dc1fb043d393e3bc881b153e10ec2148037008229ac5778e3907122f141b7883e9c7304b4095811f02322e645ec8b1d0906043415481489c53139c0c84e2583ee23a2705c1f709b2012c10f8e8502f91d26096812f1c921d22700c0c7042d37a60638aca9af707ec05d8a768ef338046bd8a9c8e931de43a482c505ae079c09682cd025e00840a982131bf237ec6c68e011bd22a72700c1cb03a22cda6fdcdfb03f607d45ac4dfb887610c42148437156607dc5664df9825e02ea3bcc749058a0b5c0f3812d059a04bc5bc8a8916f62c9c0e9802102a6084c59f8d8d040202ec55b4749858a0b5c0f3812d025e1de45bc8a891bea2c9c0e987489beb04b40978e489bd32a1453b8a8303ea07346c64dd7825a04bc6f447798ef204b40978dd7039a07446f9ce491505273609780bb03da27326f4c1510041375e16282d703ce04b409787498e9200823bcc2c505ae079c6eb843b025a10c41668429025e2a745aa802102a2126c25084a5166e072c1ab8bad0eee0cfc3ba8389068e37a43bc867b1c7e081c5f085770ad2173c30c4de9825e137c02c8eef02fa3bb45654dd7825a04bc0a980209b7f38fc6d7c6fd09f53636096812f0ed200826bdc1cd150516e622d83030b7135e612b816e9aef023409c452b8a5614dc2544d71873611040468139091231c26b6c30908c634dc713859f0b6d358e22286729ab7097469a4d578382085a638c44118e116de29a85290951169e2d385b7095135566718140814f13146718341014e05026a8c46b113d352e2ba8f069a7b11742d58d368e5311242cd86130e520f2269bc3090c2d0f261d983c89943118c6504d35898e05d2684c41b078d336e19282198b9e11cc30c421584320b2c10a4ccd8ac632d265bc471196b0c943144cb388ae389a656c2fd1c4d329e261817082770bbc09d859b0cde1cb465345918392092a06cc59101b132ae2e886189953131c26184908d37093c34d86a10d5e1aec20e83c8994f148c226861299430c247134c9d8ac63ad2638c36506e92fee2d6861697f312fc7834bf783163ab25fac5d90bb614b629c852d0951205e1838816943b10b41c44955837602ea494c4c1068110ce2198388924b0c1c22b8616922b0d941b8481788ae1ac2391c16104c11c361da84028dd70384131428389320a0a358c53d1c4d1a3e29f80a303cd1a360358e2a8d0b13bc1a9467381d204da2a8c2d103c5147629188168a03042c1a383ea82770ba4223808d01de04ea244c6d10cd50fbe2778f5286ef199c32f434b80822cba141c4a30a8d08f6424808d0f9107760c08210835325542ab897e831f12f40b7413192e22874046880a819701ac1aa4091806a05c2000c091000231c40c783770696032c0d481dd1b5d032e0658d09035212d46718dfa819706a41a58283012205fc6eb818f0262032c0008c7117ea2fe41bb83ef1b7e067c6c684df0912140411e80748a030fbc6df81a9026212d465044898002046463843ef8002047c63841a98262032c6bd81a51b7e000463881a9195a04c21a5c131000232a4638427d81ae392211bc4df02f9083e33989ca83ff0f8c08b418f85060244000818f18e104c60488283000231c4098818f809a05fc6eb41318262063c6eb40d981b208da098c1ff1af60004638820f0046009c0988d0884a734f416e425180ca1c3a08bc0631e76045a107c00118e237d41b0834b1d8e1c046fa800118e20d84268850082e712c401486490c8e38fc2b786d702be329417481b902e508160148673040d07fe0008c71031e375c0268d3f1be9063e14184eb04d202420b9c4d30096329438b8227062a081434686b081970a0c048817f1bae032c6bd818f1bea05cc25a8dfb0bda37ca0f8c915028e24a20b9c2831b5e024409f8d8d000231c40258173019635ec01481dd80ea192471f89cb017e32720ebc4710c31063e0658d7b0506024409f8d8d000231c40258d3e82e70244141800118e205fc6eb836102e637d20bfc06703f105ce14184e1000231c41af827d1a71032e141800118e2075c06581f91bae0d841af8df51bd2138425e85770a25032e0eb8283019607e46eb40cb83ae02440bf8df5097a063c065817304a6010c0b88e49037a01fc0f3417382fe37d425e81f08197063c0008c71019634240bf8df5097a0a0c270809103ae05445fd8bf7002205cc128825704a6122400d80dd0b2a12a428e82dd041e02ea0c7c00118e2032c0c78d08819705fc6fa828303ae024409f8d8d007e32cc06580d709be0004638804b021e38ac1f1826b0e1905fe0eb800118e20a0c048813f1b1a012c0ee8dbf0196047c684820b1c5637ec135817e83bb0a0c048813f1b1a137c0eb800118e2012c0fe81dd04aa34d46848f3d000231c40138283012204fc6c6804b1dfe1a020fec4c903e3010c0b941d7800231c41418091027e3634025800d00ce018c6eb8d3503ae37d41b081dd02e612ac0f841d78122018c69a800d097a07740b9413f80ca1a3a065cdbf0002329c6384091819604fc6c6800118e233340238bf517f2024464e8df31e6e0f5c6fa83ef1af600a40eb807506c6249473441d7896200a426980470c92191c71f856f0dae) (ReplayFast.packedGroup 6 0x11c6008b5f0e0a2b4239bc04d069d1b5e28c8e90831f19dc5b64087810e2dd40c786d716e204c416b82c508521cdc01b8a5106c60d845b68b69008601041bf81e115ba0cec1ea8959093a185c2a74b63825a0fcc0874737831e00dc0438b75031e35e40118b7114a21cdc03a8b7f1ad22d8a6bcc4b100862c9a6b4cd690bd62e0a6b4cec70e0213fe26784fe96ff192471f804300822c9c7398adc8e6f0134025804916d22cfc57f84f30c4d1b5e2608130831f2dc4098818f0cef1304320c37f067d063e0438b75151204c4096812f16da00840a88153164e2cfc01684b109a6063c27e86fd1c7e057c49483d707aa2b741248b7e831f126c5ee835d06822da4207835a810f04b4097818f004204c425b82d7058a10a40a884a503c22dc404385790a92052e2f68616810f2dc416282d702a207840c78131096e2a245b68151164e00b4162812b05a63cdc56e834107aa2dfc13384b504921cec3b680870e6e04ac39d8153167e0544593814b0dae057c528867701862adc07180510c8132062d5861697bb04b40978f0e973b12dc2894b29842602ea579c49d0a9d063e01b804114a22b745b885f3031d23be2b98519091a144a36bc04b0dae2da426f835f1d060e3c4e68ab68edf0b14214857906fe17b43a4c6170a991b5e78886d682bb16ac1f041318e9204c45bc8a8916e2010c0208add006e008c3b78b75164e057433b8ec714a223bc4ac8b69009a0d8403a49598c4e1b5a477cb75164e057471f86fd096632023b7c0431512010416282d703ce2c9c5bc81d315ba0b1421482d30bda12445bf82670492183c4ac46d782322bfa0c7c11f16c504c63a48131031d15de0678bc2831f008c021803700821de459b8a6715da063c5ea8119163215dc5f086d70ce215bc096811f1d72043c5ca826b07e609fc5d6869316a915de0118119163204ac7888bad009a01d41af811f17863ae45ca8483055605220c7ca9d0c9238fc73b8207054612d45f08b950bde2fc2098c749006e04c40c78a5e8a4f01f40494131858a0b5c0f387490262063c6bd81d1087610a401b85770712296c1b780d10ede12cc4b3817f02ba295c33a835d0d46298c2938e6107aa183c53745778e9204c40c780371af60744011876f029a01040ae81f914ae0cd447780c7148201f42bb48ef80a613522bbcaf31489063e098818f0aee07e45484577831e04c43a48023058a0b5c0f3842906fa2a64594835f152a2a5c02185770ef217b424888ef15452ca6011804d00ea192471f8df5150612cc3bc8e77150525fe026812f01760834542897d89be27320c7c1310e92008c0c7897d009a25fc1be8ac71bf207b41068b5109be05f433d8e3f02ba010c59a437d809a12b41b084d106f925fe026833503a2008c03e897f0086010459a8ae9029a0574579c6710cea18dc32980e3011d25fe256836109a235a4685497d83f207445d4897d0cf61a4410f81ed00822b846fc8abd0c9a2d1408c811f09da38b4582827f170d25f621d812d086210a421b812f1c7e05747248b2c92c30d8c0bf8ba88e63160c4b7418f83a204c43a48023058a0b5c0f3843b025610a4169818f02b2053425989cb0ce21cc44b0838912fa0cd4026820f06be2f24020826715ca09243ef89570112038c31b497d8e6212cc4e586750d46074403780d102fe2e845d9836f1e8d25860c781310e9215dc21482c50e6212440e882d703ce25844778bdc92c325840208af30be6047c5ce49618aee10a4162849111df183c4be47318966272c33a865303a2008c16282d703ce0b3447780930012083c4b085770bde17b41998731171d258603780d102fe17b44adcba506be2eea477c2c505ae079c1b7836d03a239841ea8bbb06da39841628431059a15dc2f785e11cda0ccc30c897d12c218bc4bf4731865625820c7c12d025e063c4778e4900de1cc40d548ef83a204c416282d703ce10ec2148df511ee15dc1c4800506de23ba0c7c1d100de04c416282d703ce063c09f80d10aee23da0c7c19b031d1c16097820d0175063e0c787050e91063e0c7819b033e2ca20c7c13109c21d2416282d703ce06444ad818f0aba188a4adcb290e6317cc599418f858a0b4c01f84bd031e3a4439885a304c51cc61698437050235e42ca4131826207b43a4873112b635ee01b8a3e95f338fc348495b83a2087c3488e3f02ba1dbe021803714951cc616b82cd0262084c0f68749004637d43bc8555096639dc31cc7310ce915560208ad7025a047c08c8b2915f209fc08641318e920b1416b81e71bea1de47278e5d0262292c2aa8e0b164915566fa8e5d0262292c16282d703ce1d2472787790046155431c8e2d0ede067c5948705823e1c123b7ca4b036a09fc57c81190e0b010456b4639899613cc2738b2b166a0134256836106f9155609788e903f602ec55844d5818e2902098c4d5058a0b5c0f387491bea393c28a87790966057433a86a30a4a0dbc7458e5b04460db43bc812f026202ec5604131858a0b5c0f38131064e04ac0d4c3af029104c60958431059a04c431481a889ab397416282d703ce1d246fa8e4f0ef210a4218843b086e1c140118a83147e12cc73b86710ade35ec26a8a850096337226ac515150612cc0118e771c7e1bf43388e5f1532139c0cf8e2d151a2a0c0a68013058a0b4c02084bb14f6097c25482410b0a)))) (q (q (ReplayFast.packedGroup 6 0x52e25b814a809304c404380e7011204fc3ef84b708760b5c09682c5086210a421b812f00920d7c4ad8a911e6e392457081e1165a072c10787e3175e052e28c8573029615223f1c12f1cb6087c7768abc841f009434880978ca238fc04b80e902b50126043808901ce04fc3ef8049041e2a42387c38d153d083e096812f1be6013409884b705ae0b140ac802903c201d4323864b1cf21ad44958a9f0a3215cc2a4894f150a1c0c26f89cd14ed01260248957058a0b5c0ac81e111da259c16282d702b20784096812f041e1dd40104339896a2eca107c2c505ae05640f08087011204fc095804106721f8c4b580d1041e03ac570420f804a04bc02686a7041e01d424386491c7e056c05d89cd01de2b6457781810e1d255e043808901ce04fc3ef813108760b5c1628431085210dc6fa81e1165a23f60268025096e1a9c03a8b390c8e14642b98e790a92253c47e492b871a0e8247ec04d12ad012602486471cf2021c0e581c7004a022409880e7027e1f7c25b892b11fa1a9c6fa8b390a3215cc2a4894f12af2c9438184df139a2ac24a7c2c50852057474848fd839604b409788fc925704fc096812f009a23f67248b2a8093021c0e5808901ce04fc3ef8d3b009a012c0248b4516562c146eb8409007e2e1c08f8ae08fbf2a645318bbf175201341af8025025a04bc7248b35039601d4107864b090e3a2c741838f1e822b1a09fc0e7027e38ec531812f025a054c010804115d2046458a8f5b17a11f3e2cf85948f3f29140cf8a55054619d4745832b044512ae03a8e8f19b90fc60208ae482cf2b9408f8b8a82bb167c30b413f9c760d1404480e7010e04b40978a9914c62efc5a88025009604fc5f18e49166a03444b0820f090e273209fc04b025a04bc0fb8cdd0cfa3a2c10f81cb1c922cd2044c08901ce05740438a99027e2f8c16b812d058a0b340978167042e2b1c0fd8e4903c22cd40e584ab11d10226073815d027e0b5c1668ba91c020222071c12d025600fc68b408981ce0574531879f02a6021c54c813105ae04b4162812f098239241bf802103c2010404483f117a102265748b35039605340268335004a0b1409582d317ce099c25a82491396255c3ef80e30ce2022431b479f827e039c0ae8be3010e2a6416b812d058a04bc5a88e4903c22cd40d781cb1c490576097812d058a0b5c0ae876f9c9207822a6c2131bf105760988579096e10a421b837f06960cec2a6876f02b9024e73a80928ed717cc52f47678bde185a0a5c2c50852052a382c029004a2a0a09fc131027e058a2aac03f1ab50e96241814884ff13842b4413f858a0b5c6fa81e081cf04c416b812d058a04bc073813f1c9207840b1413f81ce04fc13f8a5b06ba0e9452b427f827e039c1b18361074a2e82073c12d025e3924073813f010e09fc096812f06c60d845dd8a95178a00145d081cb040e19d4745821f03ee2d240a98f5b00422c2c02084cd82322b92073c13f010e04c416b82c51bea0784266836101ce2a5c548837f06962672073c2c505a607e40738b3917b2072c260837f06960cec57783d517fa099c71c84f7849223aa073c16701ce2ccc27b8ac481cf059c16282d3098219dc1bf804106760f5413380e715ae2aac27bc1cb040e2be472d40e785ae0b340b3821709ee04ac07381cb156207ec2aa808d01d2261a2aac4ab0f9d039e01285550ca238fc1038ab100fa011c0fd808f0ece1dac4a580e71ccd155634881191cb6087c5568f5b1bf507e621d8431085210dc59681f9175d13366fa808704ff28fc5358a4b03f313342588dbf040d059e16b82cd025e02ec71a8268827f04b40978e49027d058e2608b3c827f09fc0b1808716be13dc09881f9004a059c09f892b095738bc0d7416789a201340b3807516663b1c38084fd095612bc59d837f07e30f5419d41f9952e2a0c258802911fa07e454f84cd09fa136c4c2427f810e2d7c13f8a97129e268454184b100522614763870109fa132c26783f112b109fe097812d1c92021c5af827f027e15546a587048aab2d7c0b184f7025a04bc3cf892b004215540d743a582fe034213fc025025e13440268e83040a0014353827e82c7021c5af812f02c634fc0128afb1bea04fc268804d02ce3a0c002838d04ff0e3c59c8ab1139a02ec1068b24827f13dc21d8431085210dc5968205074a012c0238049175e2d1455e8b05027e1c3c13f81b495f72d7c0438d3f025a04bc57d87051c922cca382c205074a012c0238bd9169a1c145624afb96be058c69f84f715f616025b1c4a30a9d2bee4e180251a1601d4025804916c62bec3828aac9a97072c10382050cea011c0248e8b043e07b45b18df9155934fe54b894f13422a0c01489c3130b01d402489849343253c096812f02a2008401f899d94f604644c2cb6314fd253e096812f1c9223f20b1cb5f02c604c42ba8087087610c421484371bea23f44a78b2d074a2eba4a7c025009a059c03a8b391d8e1c0472b48fd95062a440b3c04d1a7d058e27b81310aea021c29082d702560b3409783af075a0d5c5ee84f3042602ec6fd87e911fa26844ce899f035e059c0b18985129e0bac6b84b7f818e296a384c0590e110fc61f8835a96bf28fc043812d025e39245258207074a38fc53586fd025e04b47248a4b09623acc0fc8a56967b0dfc6a54959954e2cf410283a50096) (q (ReplayFast.packedGroup 6 0xb1416b813303ce299c51f81d1103504ce071800901aa29040338a5700ca293426f8a3f14a2011400681330396149c52581a514aa07cc0e78a5e83e729345288a6b03ee279a099c0e3001203545208065149a294402281ef14d6138409941cf81c6073c00441ef83ee3d0c66e41cf896e0064169843709c223ba099c5730a3202e42b540e380120354520806714ae019452684df029e0cd40318a47147628fc5288019024e298c10e81f303ee07bc53584d514b60d743748a7309d213dc290851909823b4c2548a6f0b0a12bc35686fd0df61bfc71f84930ade39e410386df0d2618f45258a5504e60e2c0718517148a1adc0e78133048e0ca430882f489ef135452d8a51147e10ec16b82c50852079c533838903a20dbc39844d581aa135210eca4100ca29345288a6300ce295c26f8063008a0064006817d0cfa15bc74586fb09ee299c05c821d0b8a2dfc26f86ad0d9a12bc5358a6f0a3213a476945c594ae0d7433b8a5a843b291c5268a5708620b34169843714e60a5c20583e504ea263a06aca3f14a2002400680d514ae01b452681f5043a1714531864d0cfa3a2c27b8a670a4e087a2e2ca510012035452b806d00d60b3405682d7042229340fa821d0ed6291c52682cd05a62954146826d11f5087631b85c501aa295c528800900da29340fa806b148e0b3405682d704220114162821d14aa06942f482ad03c229cc13a894c843b07d4523826d02f219f4745821c8c6f171406a8a5714a200240368a4d03ea01ac52382cd015a0b5c1088a3f05a6072c52581a514aa0a3413688508b8b002406a8a5714a201b452681f5147e011400682c5025610a453181af0366134c326867d1d16190427b8a6709863c5c10f8327038e05240ba83ab075e095c3a444f783a2087a06ac0ad01a213dc2e28a5f066a28fc03e8009001a0b5c16282d301aa065c264867706823ba40f383d704c605d206ac00900d2291c51f8a51008a003452580d5148a0536096812b1dc9035601681cb029a035431b8671040e0a8c531819f14a913de05680d114be28fc5288009001a0b5c162812b05a619dc7738ee903ce299c5228a6f03a21c64525826709ed149e0e38526815f19540574641815a03422e2ca5f015a294400480450256293426f81f501a2120c0a483271e2d149e0e58ca714950fc6096812b004e1c1468b8a7a86b310146b54339898200dc3204009810e033c00440878012021c0a9835882cf18e410340e781da1ca2043c0e7010d023e21d8431085210dc54881cb1659021e04782d71bea00240438131059a084419c83f11bf615342e2802d0396194410386750ca6130401b833f06da149c0b38abc8ca32b1c0fa8b508b8b2c940fa8ab08a9b146478243f1810e0ce416682d70422023c1628df503c20fc4250876903960d5c59543f180120d66096812f006e008219cc08f00122a440b3c03717ba0d5a047c08f0012021c16b812d059a04bc073821102ce2a1453b838f03ea23fc3bf80790041059e16b80e7058a37d40f0808f0012021c09882cd05ae08440b3812d025e00dc01087750f3a072c1c78ab082cf04b4097803717ba008425281670b8a37ec3b4877f03961c7a0b3c2c505a60d744948b3517a20f541eb81cb17ce2ba413382490ed904fe16b82cd0a99039e0618008811f0024096812f011e054401a8020811f2d2454a8009010e0b5c16282cd03c200140e580c304222b040fa88e900f23632044c0351bad0126061821080130b5c166812f011201244a780890012296c09f8777010e2a5407387df05ae04b4162812f02a637d40f0808f033e0d640b3408f800a072c5d08153025a10c421b812f0042023c204828108162c2c5e683e511e5023e00281cb1742013416282d31716023c4ad85ed1792098412188ea811f072c03a86491c7e0a8c1f84049809204c428c808701ce022409f87df0ae613842b5800914b62e84026877705ae0b34047821112fa2d22047c1310a32021c0738089027e1f7c2b984e10ad608340684049811204fc0048a5b010e039c3ef813105ae04b4162812f12b61dbc0a5400980921d9c3bb83390732021c044836d01ce04fc3ef813108760b5c09682c508620b342148437025e39240f08f2b0e1e1e7c5968baf03961f8c1c886910d2a2af43288e3f1d8e02ec0ad8075042600240a9808f004203a40208ae08f3f10ec2188429086e04bc026838d071e2ce456681cb017601d40f68f548e1f1c3c5484777825a04bc724870486731d9c09f833915220d7c0448e8309ae2a7c4bf80d086731d9c04380890092039c09f87df02620b5c09682c5025e39240f0836d1e5604bc0968e49096e10ec2188429086e1ddc5968baf03961f8c4b4869112b638fc19d89cb07aa0ce23bbc12f025a39241af8969039623f23b3c04906da021c0738089027e1f7c09882d7025a0b140978a3f14ae39240f08a4b1e56072c535838d0eee0084020879f14890126096812f00921d9c7248a4a8ecf0b1416b815903c2012451f8087039604c40738089027e1f7c25b879f148a1d9c52b812d025e29ac1c6877706b11e7e16282d702b2078451f8087039600b409f8a5701ce02243ef82cd025e03844958a6b071a23c43cf894f96520342495c2c505ae05640f080870262039c044813f0fbe12dc3b3c5190ae613842a4894f058a10a428987670355) (ReplayFast.packedGroup 6 0x15cc28c8431059a2dc42b485e70c31008e0238023090e0dfc1f88b69031e135c1c54023804a008c544438b87163a0a243c04706fe19da0c7c35f031d0fc65b883f100d62bfc1bf814d09ca04b4095811915ba03f4207835287e305340238f0b00110fb632486471c7e39e41a6848709ae39dc59c437f801a00f4004437d858a10a41bf856884e7012c0bb80750c8e15bc73c8cdd09261c0c5d7414d829a08860038046804704ac0978022840b04ac09781f91561008e0118029164e07e61c381df015505360238009001a08141108065029a07e41398a85168a2d643538677169109ce004822100ca0534023820503f209cc031837d004a2a245488a7f07e22a7c384811d095e2a342f28aa286fb134c0048045001a011c03a86470ade32941be81f716d23a0c33b838a86fb00240318baf163a2f64374811d180217ac5cc4273801201145ba8a9916a22f8c01284aa83f3002400681f906fa09cc5d4437d86c20df20a6c221018e0fb40238519001208840318065040a13dc293814d17522d4458a86e900da2faa0a6c205044213dc0048045001a15dc3408ec700ea00940138a7b029a2a5a2bbc20504420fb429380470a320024031806500da15dc5a28b051d9e2eda2bbc0090442018c0328045001a15da27bc4f7177e0d845d04577808e0fc4012857704e62d4458a86e917d50fc654c8a7f150a2a9c1b086e887db00241108063001a0fb40128a7f023a0fc454643ed80120114102822100ca018c023857507da00342e2827316a22c5403a84df0c8e15bc73c86378d26042c1a745c5801201142bbc3611a810fb65d48a91174200941b18d40874f0b14214837f820610c4166861886fb0d8c0e48ba083f33a54004800d06fa07e41b082738cee0d7c5df41f997522a441b18ba102c607e2110c009001a01bc023867701a10816004806f00ce0344004800d0cee011a0f4c06701a102be5608a95169207a403e81f5015d07a603a8d0b07e107261bf8e4082e700ec0b94185808205320b9c4c303be05c205ec0bd001104c6100839310b1041e00680310011038e096812f094a0082043c0cf0192021a056c431020a10dc20582cd05ae08445b68ab716d22cfc5bd8b8304e608041f289a880db13a42b5404781c6041c0238acb00ce016c0318130808f01b45aa810701c600340238bc305ae0b1416682d3015a05cc58c805d00d6299c5d6836117c22f546868f371dd22bb45f88185166e07a4133824916f208440fa87791295061679b8d0d05ae0b140c281e70e31061616b82c505a606940f382630d0505ce0b980e3001a01dc533811915da05345ea4173815a01b45aa80e3001a011c5e182d7058a0b345bc821103ea03340f387190ef223a2036c10701c601b402f806902632eb45338b1906c22f841028bd4820f038c022800d008e2f0c16b82c50262299c0b9806500da01a45658bad16320cd40668b7903ce2a740128d0b00fa19240e481850ea221f40838e66839323b438c877882e7011c5e18de916aa04c453380e3008a011c5e180cd16f22a740fa8d0b00fa02be05786468263011c2bb41278dee39da071c047178602260668008808f011c09880c91539011e53383ed025e04c454e803d02560b5c04482c503c602ac1b68b3716f205cc5658047005228f409382cd00ea1924323864b1c7e15bc74586b501c62eb41d3851716aa084477781f5090e05e4110821f02be089c171830f03921fa435784450cca04e228bc12d025e054c036802081c7022459b802902e62b2c02380750c961ad40978131153a00f409582d7058a078c055836d071e0e82044c12d025e392428b8bad01c602245aa817315962de416b82cd015a0e3c0fa8211133d145e035806715960184533804501c602245aa82d7059a145c5bc82111851145e5658b1901c602245aa8131153a00ec28b8be1023a2e545bc81f50de619f43408e8b1d8e087c03a81c7004e1a0c12a8aec8a2f2c645658b5505ae0b3416981a516f208445ca828d03ea09b44c540e381c6299c1f6c3630b8a2f845ea8b19040b3cdc08c8aec81c737d40988a9d007601845d6835d17c2069c4e980a31aa502260718a6700be0222071c0e3025a04bc1af8bad00da3922071c20500ca017c03680691596299c58c80e30e4e2eb2071c19701c508160988a9d0076375a0b9c131017e2a72098c131072e10ec214808507123902098c51714ce009431e8a3d024e2cdc31b8be106c612c40988b5500960fb403a820502e504c631e8acb010a0194098463789760e5c21d8429010a0e2431b45178c7a2b2c04285168c7b021431e8a670c820e3c5d68061026119063208b55015a0e5c21d8429010a0e2416b82c502560b340f38b79042207d43f589a5011a2542320c63d14ce021402f81308c7b02b41cb808500de034231bc33f001a04c22e2c35f06c62eb45f08f1117a9161610084d907221c6a293c0b90011145e02d813089ef0d7c4b044d580ca02ea249cb6d178a33745a4438b96da0e345b4437d96ea0d845b44329958e0d7455e42f5840e09ce1c8838f175d091e35f832c843b264c4d6862f135d081e21d8431085210dc5608acd071a2af20f9c38f11fd073e2f88616826700941be40e3823a2e5206ac0e3039e144406a8a4114a204cc16282d703ce031c51f8a6703a210ec2148a5b07120dbc4b741cf94a2))) (q (q (ReplayFast.packedGroup 6 0xf1420d83708e0b06b40da805f1c591c0e2078e028def14444e946f38a22160a353c66f0d4d1b9e18f83328cdb04a433646cd8abe18921bbc37702491b0622586c08d471a8c37f46c988960b94360c0eb026d076e1a181db007a078235bc53d0af51ad61798e088d5b0eec2e485a30af11a9e3968612891b1174246416b82d6053232fc6db0cbd1a0e0da81ad00be3a8a33ec05f0d911976352865c899b1174266467586061942339c53d029d19c627485de8cc716b410346558a7e0792329c53d1941194629d861a8c9f0604147464b8a2215ea324c4211439151617f816b0b620982054c0a90a8919062888161035918f603481908c6f0c04752462b8622217a2e2c4951e3116d616882c305ae123a2c2c2d1058609822bcc22f0b2905c61308263007e05c22bbc6630d8115ae3d284a88abb08bc2d18e648aa3113422888048a8f173c315454588c20502293c5630b01124e2ed849289ff084c27f8216891f386424782dc8a2f0c3c443428180ca0a0227fc065032513de01e8342899b03e40a044ab8ace12a2249c5d90951123617f80f901520502243c4a9086e063414744378b961754254416982d206b220cc55d0ac212a21f8c4611aa90fb6028858487a7134c77043a7883234221d2c2ef1ae10e861ae8d108717134435640a7898a029a1c1c4af09fd02f625a80bc81cf0bb4073437f873631c21bec2eb0ce50cd617f8722854700bc151432980c6043a17ac04b1a290b360288eee83f30bbc0fc414f8606053a09cc2f3027108de02c82368513015c37342738726135c0fd85150ab104f6261813c81c71314071424980861c62110c2fd1965081e2318d36840b010c34141f9889e35da0f9ce41000e078207bc0f7028107a622480eb05e604da0eec1811d5906f62e585d50a55068623883230c31063e22a83a90909029e19d8461014d01de288807682bf0c840ee414f8b5a18520a6c2ff0aa2098209cc4510271052e02083d3125104fe2a2861a81e30c942b1862480f317341444077813e0c140b082b31c2a06d4168807700f2097c07881bc827b00ec0ef8174825f0de41c1843c821312fc36b410780963292071c0410211035602e8e4a817b09240af4031801a0d5a001c0030062297c06a805b0179035616682d7008e00c4043805f042201dc0308ba516e22b145a6833903ea07cc5dd403181aa00c40308086811f028c2a3403181aa021c06781070062011c16282d300be016c09780e3168a2af432681f50cfa3a2c10f84c11da239fc00381c7011e0f5c0b881750346098a071c031019e04bc166805f05ae016c10884310876017400c804708520b4c21b80e315822acc556835d0d9a1ba45668ad10a3213a42b884c11da2399425440e38062033c097805f00ba01140718335008e0d745a48b0b098239fc003814f0c9a0f5c54a867b1ade2b92097cb6916da0d74071c077104900c6018800314c6033c0188ba90006298c5ba82d7059a2efc043805f00b6038c19482110ca20e3c03b88fe81c7017c02d8b5100562b1a056c059027900c602384b700060b1416682d3015a00c427386230a2617b40d0819f04c229445378a4b14aa0ccc121832b138d00c60568047096e00c4270818f0296144c00481df0be602be06481aa806302b402384b700060b5c1668213006202bc06a805b1bf601dc40e40d58006011c00380d4815f04bc023403185ae0b3410982d3086e29445b48b7b167e02bc004813f00622adc0718bdd07260804289877f091902be5b48b7b00b604c455b40ad8006011c16b82cd0af215cc05784e709c6141c10982210012035402d805d103a37ec0568afe815f011c057812f800e0022057c047000e011c00180d50032003416984371da22cbc29585e70b29000e023837f000604bc057867712b502be0238003025e053403780af000e3cdc00480d100c605cc1af8ae102322c120b9c4cd161502be057814c825f01bc110800900ce03440a68221001201ac2728431086e02bc09785e9080a0d4a097cb11023a2e3a057c2c5059a17cc199812b0749008e30f89908007011c1bf8677000605347858046800701bc00481e906fe008c0018009015e04bc0228019008e053425b806f1522009403a86470ade03440328b4519ba2ebc28c857309c207e2057c0451742145c0358067161602bc08e8b8a825f0db4004806f03d200240228003004605340238a91031e009403a86470c9615bc35a8045175e33741d08b4500ca0bd2001c14d02e60094013800314f63cdc54b4003808e05341bf81730cee00a40018023096e04bc0028387017e0814015838f0c9e2c9459c815309ce14642b981f98ad20e9c2a3412f808e0dfc095812f03f105ce1bf80470cee0df41c5804d068a008c1bf814d008e09cc0b980bf00ea191c73c83ed040e0bd434c8bc487db013403a8047025604bc1f681c7070e02aa0b9c19b02e509ce05f83f1068a3a0c10382f504e62d221bec38b008e053425b85190ae60df42a380a30a910df60a684e1008e15cc28c838b096e0b5c166837d0ad602fc748821086fb13842b98519094e0df21d3c519074d0fc626b84df16b10e2e02680750c8e15bc004814d00de011c0c7848701a201940318493129239e42b7804d16b22c7426f8636831f006425b85190ae61384254856908620b342da4023808e05340118b7b09c2) (ReplayFast.packedGroup 6 0xa241a7834d16c20f8c2ef84e9156e2d6c55a838d018a2d2a029c04903322bf40d18b4305aa0b3c146803300a23c2416c805309de13ac5b0821316b609c44c581fb15f1014e06580610c1618240a884a9098e2d740298b6104e2161c56840cb899e2d84029c0e5169d012602484cb15c101260cc81a3006601442b786090c0e014c024864d0e2e09ac05680cb09de0ffc2ef40cb9cf215bc66e871704d6193421c8609085e109c30384350196177c27480c31599032e1f1834f01862afa056c1a3015a030c55d40ad806615bc74d80c315a501260298199034600cc0288e79059e0b540568b47069e0f8c0658049051e0442024c60b05b20b3c30384e9009215c2065cab715f102b60cc80cb07e62d3a029c0ad1cc606640d1803300a215bc02980c315e5014e0cc8b4700a62be60618ab4815b06640d1803300a215bc05680c315e62d1c0298ab495e7193402c8abe95d32e2402c8b4295972d2c02c8ba293c313ac2b840ad834e068c63b85fc80a315bc16782d516822d9426980ad051e2e141378e9b0d2605ec0288b6b1572181c0bf89e116fa155c4ed40ad8ade2d940458b011cf202b47318b6a815b181c11b8693153207b413583e31dbe2df405680c3157100ce0cc81a70df62b2c5bb8b4109a600cc5c08ed116e52b2e37d81a30332069c16782d50a062e4c5a98acb1756016457485bd0dd23a6c1478b170d021b2c577cef315312bb60678bc095d3069c0d186fb0a062ba477a8b9295d3069c5f6819916a6182c30381ed03ee2f94572c4e90ae12b86305860902a213242544acb834e06640d18aca95b307b42b84ad199b2170a563cb5304de0b6416784eb158d2b2e5a98b930c160b6421c860905b610bc167842705aa0544264895709522fb414784eb04de2b1e1098be503ee262a562c4d109a62d1a560cb9706722e3255ecbd706722ef255bce790ade19345ad8699168d2ace0e68e769563073463f4aad898a2a0a555c2b11c652a9e07587190d812a8e1d6853f0afd2a7e181845717f52a7602580749533137c74b4749802e1d2254bc0a303c92a5618f82f706652a4609a8a8d9c4611e2544c2f714d60cca542c43f08ce3bdc1e44a8388a610347014a7f8a7616424c2c2fd0ca114be192862489cb13941a9416f8a5e327a09bc2eb026d05b60b6816f001a12540c94641856619022a8c307130902f62218550805f00bc05e43bf85d6358a11ac235077d29ee18b898882d712e40b54a778bae10024c8c31306220c3c4c849a584c2338c12f4201840232e466481f7197908064d282011afd29ce235846711b529be262834289ef13cc2544387870e13da535c2c9057e098206dc0db01f9295e0a88a5694cf118c24844cd86021332493c3b9124d298e1178b30948f07dc5234a5782aa078a4d3c441087e269a52ac03d071129460e681cb192d2936720833b1cd213141324a4b897212f41304a4789b23c5a501c443087e280a401c445088210fc4014a4589322d8a51ec1511479290641e81f90f75027604e8020924f08b449340918986024251fc49515e52026221844508822022409c443088a10fc4094a3d82a606aa51dcdc11bb20d8462949e789820cea27bc4c109ed273616482bf04cd207640e8822935f0d6c24f83c0935b110c22088ba9353110c22089fa934b07ec0fa8d88840308046d549a19916074c6a4481d903a086c40d479d9b2230e408f8ce88b5f16842d7459188b61e72077c12901de16443b5499f840e2fe4650499d897e152a4c9c45b0b4a185a4c7c227129d1ca6394888680730ab40c0803902bd261e261817484a714242fe401b803608c412949858a8625fe2d4861492fb090c1208cea92df04a43e340f7897e16ea054c3050151029622e8305014a03da236c31708d91d9e2cb87668d4703a4351496b85fa214618d885092d3089c3b3496785fa1dda4b0c2e1049d25662e4895892b717242e9852c92b3174c295495789de39f24a8c0ed0791253e0dc82e90c7d253617686129297125426187049293127c76e4687853a093a11fc0a502810756343863f047e0752495c5d7081e17e20aec30702b923f6156828e82cb05940f2406d86ce01b247dc51103651d9e17587670ed520962e7882491e70a7413c48f1810a0782477ce2106f91da617580e90ed20df2476c31f0fd123ae29e87510c29203e119828e8e4718bc46f43bf877e1652236c46d0e451a8e076880e827f0c1c09f45258d461492474c15102a606b2428c2ab06651dde22d8c8085770aec11287768ecf03bc3b34825881e3b52402c53b0bb9150622f85408ef306b43bc81b28fd70c743f4c2b5066515062a087e38b52177232cc45f0c36185c29785410cb11f7e18d82a906651e7e27284a88f3b16ac2ee477f863617446a347198e3219a22c8c6650cd21abc34f85908ef300d469a4777851e05dc101477584661dbe2d086788ed70bac22580ef026d1da6334869f04951d9e710824e8b5f16bc25446a788a20bcc35381388ea3079c0f1803b18f912ae2b284aa8e93003407e473184c600fc13046eb8b661baa394c10b11a91c9e6c98d4303a63212391c5bf0c41170630585c08e070bdc719445988b21c0a38fc30317f51c6e22c8e468e33198409046378b6618da20dc5b308ba106a387c32319551c2612f84c704c5106e07c8702878b0984261817086e3)) (q (ReplayFast.packedGroup 6 0xac0548ae100fe030406a84eb1cae2df206ac0c116d63d845c084c90c12181412b85bb07aa2dca060cae109a6012c38b826b0df603045be84eb09d22dac5c28ecf01aa2c02060c2f515721c04763804b00ea009405f8a8a80ff012c01584d30152069466e80c100fe095c12a8bff15e212bc01384fd09b62a7203fc04b19ba193456784c909a61c5c305843905b610bc2138151020e300c4ab8bb1138634ec550813d17de0f4c37d8e791532042c58f806300fd041e0258cdd0c9a2b3c57085bd1d9e13d458f806700fe2a844e18d3a80ff012c09e807f17de39241e980d70e022bc47638f56818300ac281802b0152134c02587170c9a030457084e902f2041c0f689c302fa3b3c69d826b0c0e1bec73c8a9907c615b415980a9034a077c08b819914f1077e5408199827a160a0bec04b1a7609ac5698aa900ea009c57b8255027a00041e986fb1cf22a641f1810b1646018c725417995c213a4275864d157e2ee47678b071386018c0258d3b00ea2a4c013807f04fa2b8a060c02b0c9a012c66e80c50e023b1c69d80c1020e07b405482d9058e181c2b685751a2603960f382b30409030656780c115410316281802b815206945a9802314ca0b6416382b300562c5c0628043040a02b45d5835f1782037e689867703cd031615981a5004629940258b7715c2081405681c717561ba40628bec805702a415682b3034a008c5328b5300962ddc5708205038e00ac062c4e9018900ae5a980ad17562b84021804b05b20b1c27a802b1536079c33b8bc106be34ec32380d59cf22bba015c0ad17562b84265804302a2077c066804b16ee181c5e0835f00562b24031807f0042035c575802700ea191c2b785831d8205f2062c1ef17c902b657084eb17ca071c02581ef16ed02a601180a90365012608f828500922f4a054c50915c1022e30586090f3d020e5a581c916ad01465d38bdb09d62b82024c3d715d500ce25684fa804706640d180330092008c04183ef00a20b54167828d0c1210bc3038435158a100c2ef84e917222e9c1ae8b4f157a0314045405181ca2b8414283d700a22e2406f8b0680a303941eb8ed106ba01442748ac509f61bec2b780a916ca2d0c5cd8ae919b902a60458afd02362b6a045c0590dbe2c0466e8b1e8107008c0248033034606640d38083015a10bc21a840b006a0b1c16a84c9050a0cfc76883c307ae098c0ba80a901162e7c591811b15ed022e16382d504c60b3c146808b16862c0c5c48adf04ea0f944de80e90fe5022e562808b15fa2d1c56d8b5d04e20f9412289bc811709bc0458b2115aa2c1c25782450b0e1c54349408b811619fc35c80d507ca037e08d8ae281ab09bc302811b13e226f42e1859915e902b65628179050a2e24583811b15c60f7c2fd4083804610bc21a83590046018401a82d908720b5421a81510192030c041802101be014e2648e7a8047014c31d82d5059e06640d180531cc60a3c16c860715c213ac1098b4f16e62e445ef8bdb04de07dc0114053809200cc0d18199015a014c14283f507ae0ce2029c2cf05aa014c14780d5059a0ce6562803505b20b1c16a84c9050a0cfc76883c304c605d434780a303ce148419c834f06ba2f3c0288ac115962d2c5738bcb04de161c38b82450e290d3e16382d504c60b3c1478b89168e2ee45718bb504de09144df42cd958a2e9c0bcc35d169e2e445ef8abd00b23a6c062c4ad1d99014e02980ad974e0d740678bbc80a70b64167805316d62d1c57084e904262ec40fb8b6b17120b1c16782d50bc617541998bb501aa0cac571826302f1014e1ae8ae10baa13a424a803505b20b1c16a80d50bc6098c0ba81c700a2014c5b783390452079a029cac509f61bfc745822306562d0c5cd8ae903dd014625684af17960ce45f94049834606640d382d9058e0b3c16a8b9316a62ddc0248bab00b2137c028805304d609bc5f680ad09d2084c5f281f719ba1a0436580c501aa2bac5e985e306662fa4131832b02f309144c140c587c60d441c68aec815b182430385df07ea2f4a029c2cf05aa014c14785d515c1014e5d58b7716a60b6416780cf1782030c1088ac903ea0e3c4c64051834e2ddc0d18b930656069c0cc8b5303462e4c58b826d059e0b6416a828d018608445bb8ac903ea0b1c19989888093069c5bb819916a6068c028804901862d4c5c98b1704da0b54167828d05b2084402b80cf00a5015e305860713c101460d3819916a6068c5c9860b05b20b3c30382d51cc62fb4147826f00a2030c10880cf13c2014e5e08ac917ca0e444c64051834e2ddc0cc8b53009307dc0fa8be502fe2b22019c1a30332069c16782d5006615bc0248b9316a62ddc0288b1700ae2eac02980e517da0a3c563862680af01240d380330ade06645a98b771cf2181c02c84df046e1a4c54c8cdd059a07b413580ad07c63b7c5f24053834e01245e940518c16181c02a871304da3374265817915b22f92024c0331cf215bc0d181990c160b3c30382d500a20124146805309a6031402b8b12819713bc13440c58c9a134c0628b03155e032c591826f0d2605ec58381f702fe2c7a065c60701ca2c1c02c8237153233740f683e31dbe2c7a062c4d30c16181c02bc0550e263b3c0be8cdd17362e7c0f68ae480a7066416a82cf03460124146803300a239e4304860715fa014c5628b4700ae) (ReplayFast.packedGroup 6 0x11a446444358766119c1f341eb88de07aa213c03d070e0d0c2628490881711cc2e7861c87230e44664838f1b990e461c683911981059e01b833c826b253c35f409d81d604d204cc1cb02cd014e04c809c80a3014c028440380223ada1ffc39f0736285a1f9c4710c390fbe191862886930c7c1a443df813e07821eac2ef0d810f4e17e87e887430c7c312438b83a6072c6d24383876603ac1d386b286ef0ac42d68a8886b3118c2d58351820205020c1c2f703050d3e54681f8869b11a423c434985fa0cca1a2c11f19ad0ce6222827c85eb0b9455342db8cc6052216ac2eb154d0b3e546876a859b1b040758376851b0c9c05a41ef864a07ba144c0ed150909f623c8e23077d09ee0858aa684ab0bdc122c31f042d08a617b821785620cca109c53b1941082e183853d0c2907fe18386b083eb028426640fd8b7203f20f8c53d195907be2b1821683bf0c7c10c41c988c202840a0419988c603340cbc3090281062606684cc83070a9432b417d88be1c7a0bdc2b302c209920bcc0eb152102262188089090904ce22b8ce080eb01d46cd413188de100a08bcd9f1a8a074c643410789662aca072c65b0d29037e0e58c9a81ab3d2c34840c588e610f2060c2f91c6502b61578a9481530bdc555408b8cd2020e36e83c680ff11c40c740759b5a0f9468f4061819e032402dcc95000a072c6d040598a32146c10b4057892a12742a5405381da03a43ec4051921603ac3e84049870e038c0a0404583a207ba015c4b5039618e44e5402780563d22011c02700461814303892d125e18b431781f080672504491891d0c5a2482015c03f195d009e142802b004e008c13d820b15c23cdc27185f88057009c01181fd058e109c16a84350b660f842f98262804f00cc015802714ca2eac1af8051178100ce013802b1d0200cc1b080568067009c0158e8100a22e8a015c0cf0092009c01182491c820b3c16c805b00be084416386070d1e15b40158ba3157e2d1c5b58bb1072207d44d5402b859e0b6410886070ada00ac55c8b4102622df2015c6070ada00ac5a58ab516b60e3c0fd89aa8057181c2b6802b15862b3c0fb838d135500ae303856d03ea00ac5e3838f10b100ae0fa839311fd009e0138053004600aa013c033004e0544264804516a6008c056824880670d8c02c80230c1610e416d842f084e054412484c903fa2b847208285038e01144ab8239099613ac1b683c3006601845ed8c0307aa2ffc2c3859d0e2215bc767863b163d018657084cb09f6012c720836d004609240e386fd0df63d2c2b78f13068a037c2178151084e182c21c82db0992255c0e4800117ae3b3c31d8b1a8067020c5ad85150a4a00ca02cc02303fa0a142d980c080a7009c0118a6503fa0a1402984af0b6629c2029c151099210bc213860b08720b6c4ab8a75004e014c532405780a22972029c28507862b84265802303fa08e453083d514e2161c2ce8e9d1b5d014601180d5049101260118c7280570184639402782a212f404540238046009c015819702a213245708045030e06245c4811d160e047c7158ae2808b182c30484f68047009c01580231dae2962013c02b004e066c0cb8045098e17fa022c02b0336009c0cb81510c16182472c84a8804f0124015819b0046009c53284d10c1618242648ae11d22060c0c384f114da29d428186fb1cf21a641448a431492011452e838d03fe0d22022c02b032e0b1c16a8044809300ac0cd8023004e29941a28197058e0b547408a5d14c2011614283d507ae098c0834027804e00ac0cd819700922e4a013c3610a0601140158ae109e206240c381830c1618242648e9106c2134437d8e790e6e0f8c3808ec7004e0d84268804d0df639e41a6873707c60e341c7811d159e045c58f4027809a01d4012802700a60414089805101ae344c573405380a62aa41448a8080a7014c1448d13179d014e6898b0e80a329f47258a80808b00ac305860909923a44021836109a201340cb8b9b0a061bec73c834d071a2e346898677151e04cc5cb402b8046014452780a900560b6416384c900ae2d1c0228b4b039208a40724045885e054426484270c1610e416d895716c20d8c5a785f100a62d7456d8383004e1c04763811900ea2bf40228e3c80af008c0288a4f015200ac5a784c900ae2d2c11481c9150e04cc5ab40578be22d742578361009a2b8402183a107162d6c37d870109d239e47638b61051201d457e802715b609541eb8ea680a300ac054802300a20acc06280571d02041c52e405780a2008c015807f0df615bc52980c514b2016466e8a6d046e07b40bc84e914ea3b3c52484d30c9a290c02b826b1cf207fc54c41798c16181c2b840c580a2008c529802b00fe1bec2b7864d1486019c0bf8a6d19ba01545248e3d14c1015e0bd869303da07dc52c805714d901fe0288023015200ac26984fb095e29c42f88a6080a300ac03f856f0df601441b080c480a301fc2b786fb005605e40be8bbd00a20d8c72b417d82fa12b40e48bd682fb134c27d417980fe15bc37d86811d8e00ac26980a90be213ec02584ad095e03045f983631a76001c552407f809600ac054807f06c60d84159817881bf2dbc3268cdd01bd05e60bc810716dd05e63268cdd01be041e06a820481bf2f1c5d1817f1585035602182d9058e037a060c4ad095e2fcc0e48bca80ff))))) (q (q (q (ReplayFast.packedGroup 6 0x5540a88f21003900b603e802c87bf0ed420684048793089c14e87688763160428c8582871711bc31f435b8a2200d60d980350359041e08381cd0c710d6622d85ab0b2214d429486170bea0b04282867909510cc61848a66834712e425b85dc833b067403d41138022003408940279cd6068c013432f885a16ac24842fb99e2046462042ef871632220cac4ad1e25008e01181948423114c10841eb881a07aa14dc2cb053503be17780ee85770ae415d412d8642121a00dc12d00350b7625b894a82d712dc0b542d985561dfa14dc2d90b6909b6119859484870c040e441d381461952049c30507bd023e252849b02aa05440f0808f14ad00b601680931ced065e14d822712c1007e54f8088803303a427b40138936054c25381510026074c136814505660ab42f285ef0be206bc06482dd0b7600640cb801d0e9d006600f8019021a007425284a10936129c3cc856f0f5215ac2ea80f10f460d6c121807485bb0c2416e426f84360cb2136c013056609ba121c77b04361e0210bc45f10090846237840d0909074e00e874f003a004c15980890292081c3ab81978c661d6a0abc463032d004e4748511147a00740a9815502a2030c10b801304860844535832501120524103879b0ade0ec43d7401391d228f428882170192030c06784a50936054c0aa80131afa32146c78cbb00fa0fb46ca81570a92152c22f8617057e08442a6415782a21c9c3be401391d228f428882170186033c00e84a50936054c009801f02ae05440e985490a96081c22f86170e3e0afc13680fb11fa175c005897d0f15074e4748a3d0a22085c00e815103a6179c17d832f04da3cdc132426d8b8609b2197c8e90bce14440a98013003e055c0a888fd05260afc53583c90c2a02244958149020207243c5865b12fa353217dc15302ae05443b982fb054223f4535876c83a723a451e8511042e03243be849b00260d046d4815103a6164432342178936004c2f0821704de16cc1a042fb8ee60a7c3b8426f803a02240a4426d8f0a0a843c842178186032400e84a50936054c0aa8019003e055c0a8814504da0afc184830104220a3c2a48243021a085c3c287710f220a84393426d84da0b74137877c85bb004c00f835884df0074252849b02a215241f8865b0bf61e2c150879a84db00742d6879b0f5618cc3d242438f061df410d879a842f085c121826f1a39090e13a826d1af9085e6cb826d1a41007600e832f0e8e189c3ac40ab88a20df2043c227037219b200ec01d01560ad404380890c0a181c3b187650c5a1d82055c01d058e0cca043c01d058e085a00ec01302aa00640ab801d010e0bf42ce82dd00060024290861b0155021e121857502aa00640ab8331010d090e2ba82430efa0bec288865685f7054c0a884fc848715d412182fa8cb71eac29187a08caf004c00c807a85f7055400c8157010f021c16e42438aea090c0a9815702a203243a388e90a22191c0e985e10bda23f43c982fb05ee004c00f878b0e8203ec074829d19e1191e47485110c1e1eaa0e9c64703a607446a746479906073464645758aea0ccc15a87468487000c1218e188bf735646c981cb191d090e3a382fb05ee0b7c19888e90486165c288878b0e8223a428887ab08a2184c395864306f9090e47485fb094a126c28885490f16004c00f815101f603a46798d07048633922bac15302a21d1c19881aa8793006400f810e878716fc28f43b18c5e1eb2044c14507860ec41e18145028e022432380e90f121e1c3c6845308260f2423885748c8f022439f873d0e86114c209862f0e8a1d04238863f875e12121e1c145028e0f0c044874f0ea61d6c22984130c5e1d742388485075e1d62312c453082612122bac485075e1e2a1e1c01f002603ec39c83c30e950f26317878e878702241e1859b0eb50f0e3b5866f0e5a112c24d84a701120f0c2dd83c90aea14943a7457585d602243c887950542184c67a852111120adc1d786f28793112c3b586690dba0f2426385750f2e10446824575854233d415685750ec5022604484130936004c1a043b181d603b439d4089828a1ce400f801301f61d2c31f82eb08ae03a404487530b560f843128dfc8113115c00c80890c0a129400e844b0d8219a436e864708de12141d5836b087a0ec41e346478032007c3aa810f19e2335c085874d055a1d1a31fc2a1028e1d3a313c51111d10ea622b818f075214ec50e462588ae129424d85dd124a0ebc1d5854a8bf714443a042478c7e091a2eac4731049170e14e829f0f0d16760958605061238622ccc471199915d631787648adf18c431787a68a3f089c479442d8b9a171c2db8590884b14a42128629084210b471382c30a3d109615f82cb1c4e109428f43db89260f6a292c29b12d1140e2818c211a4a047c66a45038a06305408e8cee8a07046c08c8c3e89fb06b43af44f78e321ad227ac22b17ed027622780eb013a19ac33486d10dba34241b9416f838605ba277c5cd0ace14ba1b8c44706e107560ea894c824f11cc30e404b88c6328410384cb133900a6014804b024e1c5a26dc91f128e18bc4a2427189c6144c2f481aa84db09c41368d8084df34841378d1889a3185c21084290c32386403c44cb860e05742a88e270a6212a2263c5d1034112ce033835489231ddc2c882c1057e3994312855f0b6d118628885808873) (q (ReplayFast.packedGroup 6 0x20ca3b6c46b06711d9618c8603131d1d8e404896710051d860a187fe88d311a423588c88ebf050c3e6474b818e08021e2c2fd0b5a053c339822905620b241e246b783e21adc21184210e960ef239dc83703f21ed239cc84d03f21f32343c84903f21f222a1c3070a850536159814c85d70bac34346b9893a1ae21e1c31707851ace1708738895319cc254456f8b9615ba1e1c10b0785012e0a9804a879b086c225430386222182049c303012622841ce88b08607024c13ec39f0736228a125c0f313ee0e744f940f3873e0e6c4fa40e3860603cc30b40938126038c319886301c618c404988650126086415f8777134e2184213856b10b2054c427846904fa1ed2071c8530127038c3188633079a239c1e6863307f60c444d688e31116173c2058219084e0a7c2ad82cb118e175423488d108f21bbc37a86670d861b243e588330a2210e443b82e1044e0cb4125821b02b2024c42544398a1a0acc2fb43cd8c620f3445e88e50882004c46986b3087211e2359c3110dde1bd433386c30d921f34331865310f2213415082e104dd0f3610c82bf0eee1bec23b875f04320afc3bb83fb1112233c1e686ef0ec211e21e6c6670d3a1b243e482070cc6165c359887481c7038c1e686de8d8b276431689d6879b038c10c82cb057e0b2420585cf07f626a4448889d10f6226c213855b0eb6224c2ea889508f21bbc34e86cf079a165401089150d8a148c042873b10790f362cb850d10d20bb4076829d1c21038e448844101c6354444d84790dde199c36d83cc81c7086415f877701c602d21e6c013112a1d8c434875d01da081c2cb83cc8ec719cc3318a408ec311a4462475f884e054c0a4475d8f760df4434475b88d2224a0bcc44102f118e620786388eb32664316899a82f302340bc475781d627023aac6010b360a7411380ed0d35143635685b1004100ee0ba803f0076055a1a1c037068507ce72081f303c500a626e8028880f14340104351880e100475c83b506a1031630380c48ea711140bc474f823a34ba1ddc3bb025d150e2e485d30bca150a3a6c54b092617e22a1c5430c291d2e651840081a712540694747897a144a2c2c1610b0a38521c2c3851d46101a129c2b504a51d1641a862d10651d0e2c083b10ae11d06432862d10c51cfe6748d910236347a39eccff18a60464697468d88460ef434684008e77079c26181e08e730bb417587fa859f11141674687844e03a4343473793f618b44fe464585661292125c0ed08f2092c32286f48e2b1c54318863314711c56508862d141d1c4e75c8e708c730acc31c406b876a10040358ed48bab103c1da84730b9e1754093c1270e2338342004707888a10fc3fc4703850a0792380c037165d1bfe0b08dfe877b108c63a42598bea09642fe431386260c6453d435188460ef41a8459587761652080c00f0202055a374c43f0dd11bee21f844111651ba62208a208dbf227c316889c8a8f158c2a346cb91ca1b0631688e28833106407846b980f2157c1d046b381da065a358c29f054226f234cc3070eed12a6183853d041615442cf84a8884b158c2128ccd084203c42e685c7094205443f146958aa201e2250c0790a5d05762a884a102ba10b42e6852e8d27171c216468181da04822a1c5430a62008233fca090c6228d22efc4f10bbd19e624c87068cef11a4460466d8c1239522dac5b50681196e317897a8cb318bc4da46578c5e28d232ac2f910a1191e07480eb139d1906224859b129918fe04283728c73144472846278c5a18cc50645c3941618c451b45bb8c5a28ca2dbc5cd07e5129628884a50bf916d600883c08b5f0c1c09f833b13ce25fa2d3c5f90bfa15fc2cf850502a116961cb85808113116c04485dc8b3b0e7423c4575892617dc2858775004104562e8870f085615bc08a8eb50abe156c0a887e3004115be11987ce8ad7181438f814f060616b421184210a6a14a426880790592165430e855f02a1004e2c8840f002614d4294854b8ba6172401042a5854a1c0a2a4c55b08490cc6182809f0281029e1848331014e15240ab43318082338c49483308a930e1c19844278abe102a071c30908c6109c0ab804101c60d0c26083308a5b00dc494452b8756121227ec36700410f7e23783de899715fc256c59f07d912ae1a98355092a003419f434b88a6121421585ab0b220d2c1f0444b85ca0a841ee837c882f115c242408b889603ac04586c887970f2c20b83cc805309d401442478626180c0dc82e3048d0e2e208838a895306ec1f6864b0ea1129e0dd81ef01e202fc2e685c707e2079a252c1610d050bbe17c87e882d72944177414d8a1205846ff816b029a06fc2d1802086b312c427d401380260d62197c013065d0f6e00983da8943004c265404b8026012a029c01300a5126e00989928927004c2d7449180262562243c01312b510de0098658885b004c25544198026124a206c01317e901e60098078837b004c0de43f1802614b2096c01302590fb6009841882ab004c21b4153802635b20a8c0130b6d040e009852a81e7004c2d340af802603ca047c0131da5022600985a480ab004c0814021802612a200fc0130041007602a8efa80270074009801f0291004e3a3801302aa0544049401f803e02243a38013011e054c320408f81121d1c00982ff011d00763a3815302a2007415a80ae803b) (ReplayFast.packedGroup 6 0x3cc23c43d38dde199c3ae42d9864611dc16c41b78cee06dc23c40f981f20f4a049c0ef0286024c33181e6812703bc0a180870882225c04981e7040e34f42cb845b90f62254434810b04fa197c4a84093810e024c0778143112e116c1038d3d0b2e225443480ed150a0e5c1d3882288b7151c077441f83721a6a1e2c54302410e0e36e8382874f144415685810b060ec429a81550bee167c0848778870704a41c140ef812603bc05a410582aa17da077c08714e60414077896708ee25ac1a788db0e72234c44688790cd2042c330827c81df259c043847712d60d3c07783a70f861ee43db810b0786197413e43a78c061104094813b0cca19a433786a50dba0f1443783b301d60e9a1e2c1290c0603a41e1888307660e9e1d3841e869f259c2d682b1078a144420a85fe81df25ac301896701fe13dc3e28845119622144388317053a089c077882d056a339a082c087069e213447381050f990d3e53984410c5a0d3a0ffc59b12a1078608580188127024c0ff845b0b5d024e2a381e1010e11dc46c8149010e29cc17c865511ce11042b080a90fd6174c37680928ba71a9444583c310ed158622085610dda1dc423c45618e5e218c44588c70aae11b20f0c08703c2151e0a181e683c329cc0f04019853a00620f0c62d03ce11040f08479078f0e6c46441e185f21bbc33387cd078e08a415882c903c1150e085888a8833152420c85351c4d07063e481c1119d14f62af80208a630e6c51644f78c8e1fbc076880c85b30aac42882d90ba23ad416084ed01e2156c268c5750953105404e41b78dde199c0db44a785fe181c2d6814f0aa214c426844a585f2129a20ec7b906fa219a1e9c45d0c7e05021e3c7cd06fa21e21bbc36f18090c6e36d844103830ecc07583c6836f1f141be8870831706dc377409d8bfa0a4414785110a0a18f2043c09d010e336c1b8809d06362242057c1c1058611740a0818b017202ba1b8c63111790c6e04e831b11710d3631688ba8637021c04e831b0a8e22f218dc087013a18b445d831d07a6209a18cc7bf06fa21aa15cc2b912ca18cc4c042b98c6218b44b1427d853a1a0211dc1bb0c6620620ccc8490a46238a0c6c181036102760438cdb013a07c40c6823b013a110404381e702a615842828581072e11a423c418d813a07c4377869d0476027404381e7031a34f43318153040e32842b085050b2e14842c083970332038413e8631111a065c43c427d8db61b3c1b88894831b054c2b08505031a02de10a80c70b01007e05b80b9003d062e19082151aae062c057423b813a02d20f8c89b0c6223920f3c6df03b318c431988e683771fec31687fc813b050c043831d03be08a404e87c911ca11ac43a83ff06710276043831d013a06ec3e583d30f6106ee043831d0452077c04e81bb05fa259c4b583d3106a110404384a9027619a434f846b03b221bc41c8179073621b20ecc46b010e12a40ec82eb0b2e185429081e7074a20a20f3c1f11081076604384a91076220c0bc839b110106ee18e822903be239c43b88c707361db2049c093126906de333813b86fa079a04ec0870c5a077c3e6862d03be027442681058a460e94464409d8152077c3168879077e19a434f866b0da2110417c81bb0caa03040db888d05320ae446482eb0ed20d941cd860f02b223c41ba4093873611e2043c09303be021c42b808710c2021c4328093013a021c0df814308d611040828479073e2152082c6ef0cce1cea04ec741010f021c04981430ec5021e04981df010e22f404981df013a021c472409d8126077c0498105010e259c0df88d3115e21341cf81430f9a023404e4105820a021c04981df11790416043809303be239404981df010e09f442681b9020a0ac40a188e70f9a1ce429182f1011a19ac35386890b2e07640ac8a88820b077c47381df109a050c0828315111a22bc43c87cd073e04ec19c88d308ca1d4a082c1df109a050c0dc8105111a08ec0ef87cc84770bc4300812903f21994357822710f104160ef884d05e2148c300831b0bae0aac428814310f20b043e68739052204a404680e90cca041435386af047613da13ec1df05f21954473888d062a06dc158822902860b243e688c90736078433386ef069907860f486b50dd6234a0dbc65505f2077c43c875f05da2234113829d0c0204a41df87690cca19ac33481590d5e1b4434f81b705d60784307808506fe23220f8c39b0671021e0f888b903e2024c13e81bf041625ac4b383190c06050c459887f10d620fc3df80ed05d2021c09b427d8c5a22ec0f8c1f1012609f40a186c107fe11ac23c86ef0cce1f24343833910ea05841bb427d906207c60498143012612944b3896b037e082c0f8827d073e0e6c3ff427d83e211ac23c86ef0db61ecc3db87c30f7203b43b2841d078d082e2d686ad029e0ac41e281510a22174c2fb41f184fa11ac23c83390dde199c0f3c1f9107106fe17e820b0a7a19cc0df82cb0ea2079c06686f2837f082c2cf81f10842108c2a8867305fa1fa419988eb0a8617c40df84010d6e13ac0104771873e0e6c50c44a5894a024a3a9c40f0636175c15588510bfa01ac16085111c520a3a252c62d08d61dc425287cb118e23441cd87530672021443b822905963854419477188d60d3e3e588c710960e6c1a744a58caa103c3e588c707361db443b82b1094a))) (q (ReplayFast.packedGroup 6 0x23740df81110e52082c35188728417071c3068ccf0c6a1cd434b822281f7003407d4205849e1a8435d83ca8093012446e820504160d3a102c2db009101e622f853b0bba167c32882bf0a82152403c86cd00410126423887311ba0b8c102804905aa26144b382fd11c20af442f87eb105d0b5617e88ed105d0af611382e9062e180c4b781b9057a190c18787c6840b23741718985040a278c4b389eb00921fd40fc808d0cd61b444f282d513b90b8e0a4804991ba081c69e83090426118c0248ca0816f158c17180f109c613c405b431b88be14ec1d685410996177218cc21b1201081641788dd055a14441d380cf040a06d2062c3b501890c3e1ea81f9143d05be1928541061e10dc1608319085a05bc01043198b3e3992187c49d0ace1282177c2a11c26071201dc30908c632a401d42e38a9203c4666842100a90576192815d084232d430c85650d290b56223836507320dca14ac56301e2173427f428d864206041568155101d0a2622983e083430c8c0d08629081a17642ed855b080e160a13bc27706a509f64f38e610b0509ee209834a84f3157c2db427789d63aa410a80b906a909be00680ba831712f413340e38b9e0fca040c101044a15ac077886b01de092c0f08101044a020404388b503160c243bb887f084a194c14e889110ae20fc45981d90aee09f2040cca10a6a194c2318549061204ac303832301c61064040424d8a160082112c0ef044a092e0a181e183c202d2112c8bb0c6622420f0c1e1020203bc17e831f0fd2209a0f0c101063e08a404380ef116a20240f0810b0f7e21ac079c29d01e50786077887f010e03bc0808477032e22e2079c0f306f9065e2e882ab1d6a0c7c2af85630ab621442ba82c10951062e085887e81c715240718141892a157c1ed41018202048e07788b8820303bc0a081010246110c5148d3d0dd105060a08123020234f437d412381de22f408081410cc604040a084630612185c2cb863101de048c69e818b12d622420c5c86b116621fc4a883c30d521b82091c631020203bc0438122828318c408080ef02861cda091c14313f1040608080ef06e10406077812301de021c23b8101112222f41a7834c820304040778891117a0c64435862d0cca22ec352896b078621fa091c4450ec61fda080c087116a03be0c5808701de235c0918309040e198c3bb859707fe0402091c01901de045631988e281df0064043814101de15240c586531942081c29085350b2e04542b58425065e054c03c855f0a0a187423281230b4a065a0e2c2a105c20cb20cbc44108f21bbc34e86cf0db607141bf808502ae03845428883032e21ba0e2c86d12a222fa091c6b1024611041e941238dea1b0c42281d910b903be0a080190c6211040438a7301de081c2cb86631a7a236c1e384790dde21e409188d283830a840ec4141810e006431981c103161dc4220847702822364233847910961bb437a86a50dc61b0c0e281d910c6158c0788eb50b7a222c187810b0a3e383c13c887711a2089441982b30c6d0766171831104dd0716150829f10ee0b64445414191b2110423384790de2198446381c511160a7c1e280e102160c1404f814108ba234413e887700ee20ca0e2c3650882119c23c86ed0da63ad42a98395068e22b20e0c1d90031062e146801882f30a7c13d40f9874a28b200cc01901f2050c44d40f9803203e404388d707fe1f24233844108f20ce437788750db616e40e040f9803203e405a8179010e235c23384410d0e199c37783ff08f105e604388d70caa09543e488e310ea078444440f9803203e40a181f082471b6c4a8410190ea0a2446740f9810e00643658a7301f2040447284410c0607c43e4868712ce19943348383119d0406539867f12ee0bf43bb8a31102a14c40bc40f9810e00643658a73060e235c0f888e50f921ddc32a88cf11120ecc18d810b0b7e1b941f440f381d21c62049c5bb14690066043809300320404091847705b2050c09d84670882224c1b2839b08f21bb437786e30d9e03cc1808441086a03e444a41238286225a080c087012600640a18897020204ec23384410316048c07885bd049611e437686e307d606de07988928317050c22082070b2e0cbc22d4123828604ec2338441112621a443d8853113a0e6c14e8227062a0bb423c86ed0dde1bc4352869d0d9e198413b8123104605dc0378511035e0564126860f122904060a1818b112d02061ed855f0036126c0a8866d010204040e2418b88ce110475a855311260d941cd84790dda1b4c1ca80f3868e223a00cc09308ee006412a8148803303cc04984770032052209dc10b10f50066043801906920a6421281b708ce259c0c5839b02761ed419c884e83171f04440886d117e042c16a4019810e06dc233844105de129407885bd031611e41cf839b0ee20a544ed8761003227220c5c6ed03161b8c3e087b90a021ef2177c2ef0736231c43687c103c22202177c467088211e43778667083a042c09d88630f6a0064427413b8882119c23c86ef0cce107408586f10cc21bb4352831502761edc14e8227024609dc03781770f620ad447d413b8882119c23c86ef0cce0c7c09d833905de207a1e9c8a7073e11e20dbc8c1073611040db40f38126021c23b80f30306052216cc22b0646174475a82a701e2156c2af84d081e7110416c875b07a6) (q (ReplayFast.packedGroup 6 0x86c11380ed05de165c2ca81030de620ca090ca0310a6227441e889510f606e41e240b58736012e09080b5063a08a409a804b10e903d607a8100824304d4025812110e9012e02581350f92119c09e41e186060d34225413d869e0ce209ac0b5066a02d40258135130a078209ac04b04a2012c09a813d016a012c1f18477049a11d40f082db056a14443f586f30b020b141638537006a1b5c6588415076e04ba126c0b500960f8c23b824d0556078416d8511037a1bcc2c08779021232c42d0841485b704f43a242978f9a18b43e5424d827a02d4025815d06fa0b6c3d880b7032321e4316887682bb0ad428886f30b0200d4276815c827b04f40258250827b012c126847707c602d40cb83c7009604f40c8847707c602d40cb8445104202dc40f41578206055a0c8c04b049a0644128c2d503c1093607881e0832311dc1f180b5032e0f1c0258191027b0ad4288870503c20eb43798581006a04f433e825101a1064602587b082bb1c1401a82dd02ea003471641578afe160c0a0c55b049904ee2828580826b0eb40f041238eae03ce07480ed0ff102d602580b4816f042c079408190d218cc43b404b828602040f880b70246012c040889b00370c0c18481c901c204fc09082070b2e21d41a6801b05c20bbc113888880370c240e48d3d027e18141918eb500363932091c123010302dc109808081b3157c2c040b7861e151c04083ad0142012c1f1847701b202dc040804b02420b541d683e3022218cc0908863118e222c43b88ad1096042c14f8311073a089c0ec8b09161a04d205bc081075a028402583e308ee02dc06cceb50e1e17440a083710c9210542a68103125217f42fa858d001a100c1568191052d02de040814311260f8c08883ad111e208c09d839d068e144469485810abe0d4a02cc5cd0d99012e1e583d502de02dc6508207097e0c2419286070256198c277815d0b3e012c247899f0a5e3ad406c8157017e016205bc309016d0f560a1811507960f4e078808081eb03d44e343cb8286079c080821303e10dc675a870f0ba205042ad8649092613e408142d5875a14fc37982d4862b0dc443043138626266c18a89d884f729fc13d42d9898e0b62146c499051907fe22481fe828312740a043c7892a1ae2090c2390241006611c801881df0db407743c585da1d521e1c4210d190e7e207874c848f086c123416b82d6001206fc0df1342074455840df9aea037c6d440f1875a158c07885c7073d0e9e2b18527074e12dc250434d869a218214bc323052d0f0601e8648874f158c2bf4373879e04ba1a4ca3f0af50bd619284a685d30ba417a8080868b0a6c64f42f585d219d411c81210152079c19285630aba0eb41cf42e985d20c3c17a433582860bd2187c14302290bd611c8121015202d211dc3ed073d06ee11d86310375094e1af8dc88487108c21942258bda09920b8ca4b02e106de51580eb1015060e69783e51b81048609081830032048412182e9044a0eb40db825507c608a416482e905620bdc12985b315121cc41a48edf0dee1602129c4770e8a14442c087431dbe105412942db911a18b4445424384aa0ba436541f5868a308a0dbc2f704520b2c347412185b600641968477010206dc0fa8633010219d423b81e711a20b64445810b053e048417a87ca824319d4121833501c2212c090857703b106de0408477036e07d444a41b788ee020433a81e705b204ec44e844308ce06dc23c8893073a223a0dbc3b308ce1bb437181b707cd0b6e08a847705b5091646c862d11b50066122830f00320dcc46c862d04aa236a1b9c9850101091600c830f05d20bdc519862d048a28d2124c51104910dc6462855711c90c3e00c832d06e6021c0be81df028608a4186838306e20c3a1d2c5110bfd0e7e2bf8581072b141408143718c5a11ac1b8884b0f9622b44638557073a11e437686ef0e5e199c31083d50b7a20cc31c88d0861f021c1b888e70f9a22bc18786670dde11a42ce88c8861f07a435a88d301c20c3a1b9c08702fa077c365437186e2106c1be4019872a03bc1b98395073e00641d2863314490e962b58631144d006600c89f8873f021c1cac3730cea0e541cdc8970c6623621cac67503ce1ab42e784270816156c010850b0872208c319883287070b2c15f868e86ff1ab42e784270816156c28680210a1617d21bec443088a1f2a1b9c373141218cc1748a3286e7021c0be8115822a226a1b8c443087e23420fac1f502910d3e455839d11890d3644d821b10910cbe2ad850c865b0cb4427407980f20202196c32d05d20ac417b86e70e810cb6196810102fa0cbc3ac432d865a214c319856b10c50cb64cb82e906590cd6246833485b30fec16c4035835a00d44c3434b8aae27fa07ac71508be03d21a4c5f70dee29aa19ac28503a503d638f871481bb249c07a80dd1e910cbe318863313750cb631989b6862f172c3ba430f8b661162174c5ad0e3e081c22f81e085c70eb429f86f285ab07f40e942bd88a2112a0dec3ad055a144437981bd0bed0aee2e88eb50bee156c2af849284df1a2c15d424f8cf20f020eac2ed0c021c940ea41bf9ca60cdc27e417b80820cfa07ec00f04dd026e06b8e92809306fc024809b0ce624fa04dc1bf009216b4159817b066a1614116809f013603f2105c4e9004106fe02482e302860c9c4b3896b01fe) (ReplayFast.packedGroup 6 0x1cfc27f881c8163183409b83af02a6118204ec60d026e0ebc0a985810c1a04dc209850b0bda085c19d4069813a14d429481550092115c058813b0a0a17b42f981510c2e08cc15f828f052201a4087413b80920ebc0a985808163027402483af08ae054c242842b0ade04ec0a8409d8092054c2bd857f08ae02c471385ef0bda178416082bf0586380404e415382a601220aec0b5054205ba075c2df01d605720a9c1530a6a0cb429d827b06750176088840300ba0ab403d415382a60cb42c141538a2215cc05882f10bde0ccc22b8e27057e0b042f0809d0a0a0cb413d822102a60bfc54f881701fe044440e873e86670ccc2b985ed01610cce19684130b0614ec4f3432d875e012218ec0b100910bc62d484ac846b165c2d582350a4a113c50a42eb850a2692173c71107790aa62d480b0854b0cfc556833c84a71dac70d864082fb0b9c178817c82af15740ab423591de0baa0eeca3b04a60cb462441b3821622020bac147014e0aa40c08235054a0c7419980c105820b0c0ee815f018606cc0d584bd02ea175c2014137809204da184c457009108d615583210666051c160828f0302029a077c0ef0e4d043e2ca8235021d0c1645c88f70a462512176c519147e15c2091c2ed067d03ce09180f30fd90bb60208a8281d321d40748308847f34ac6d9811d18910716182823e820b1414285810481d703ac0e2420585da166c076820485ff11bc208841684c31f5c4988933122e022e1d9808a845f0bfc11785a304c10cb61ae8c5e84a70d8c129407980f2284218fcd831b160f9468d431b88063b1218cc381135d021e04388e2861f250c36383f2859f0b3c0f3430d86a61a1427583f2861321d40768810825b0ab40964303856617f217ec9e70e0507d60fa8d268333066445c42f58fca147440342ef82162222174c14705d20a7410942e985321b9c17b814703e10b9625d84c10b050b861428a9682e3171c2d1855d045e17dc15f851102e1004e009862a85bf004c35142db80260c62024c01300910b560098728859f004c28b42b98026217a14bc013119909b600989ea84a3004c500424d80262352125c013140d091600988a88477004c3e34239802622da109c013110d07c6009887283cf004c44c41e1802623720e2c01313a106ee00989c48323004c423417d8026257a0b7c0131219059600988f482bb004c3f8414f80260e8a09ec013118504de00988de826b004c47041218a72059208ac4550a550416304860b0041040617283dd0d9103d607a80f9864a075a07ac693196d03be2fd81cd03a231e2050c013014102d6009891c814f004c41740a18e462382049c5cb04d9021e31788e48103175c32740798696265a01dc1030042142c2be401b9e5e1c5a00cc2ad0209004e00d82e910ea004c00c801b028611a409e87c880670e4402d401b803600640098087130a0ba40c8801305d2006c04383ad007614441d886f30a6e0ad416a80350b023a4400c803303022522019c0130036021c4c28143075a00ec28883b10de614dc15a82e905aa00d42c084ed073e204c24885f70b2e148400c8469052e0efc334866f0d3e1cb4175894d13da27a401989de80970cdc7a485a1047500ee009801b010e261400c874480370064009804b0036024c17e82e913aa04040a1845f102a185c1df85970cd21a7c17589ef0fbe24e200dc0190026006c4c281008037006402582448033012c00981df11ae004c00c831f03be012c23b83ad01e208a40cb82d502ba20b200cc24b0027004c0f8801b0026012c66d801910ea01e400d8cdb0076004c040813f014211140f040a1802601e400d8219057e1ddc05387c88103021c00d403b8026020401d80f4810300ec00d80130096336c00c89c6807700ec00981f0807708e400d807908160fec23985cf04320afc3bb8087027e117c21b861b0c2e13b427584e10b2e00ec38387bb024604dc334869f05d621ea01dc45f014200ec1a881cf0a5a06c4411401b80f2004c025867f0036275400c8663029e05f417a88150a42288c07c89768037012c009867f00f202040778a2302de04fc4d889770622086c0e286bf0cce0efc00d88148103012c0098a0880f3004c08a4033873a0b3a009c079002600cc18d8100806701e40f3401380f2020404383ad002618c43198033137614ec3798904806701e40258019002618c443c812100260c44318804b0032020404382d5075a01e4019853b0de602d43ee8445089502d610d88f880670c4415c80b50375004e23b81490026012c00c8081010e0b541d680790066144415686f30b0200d42768742806711dc03c8081010e084c01940138102021c03c8135065a1d644c480130426085c113829d132a1d9c3f3413580960064434812100f20c4c02580190102021c16a83ad026a004c328853b042e0b7c3798597049a180c487870704a2048c09b86690d3e0baa128c2270e0e1fe43f080f3053a107a126c9d90fba281414e8968826b1b1415c81bb0d66089c0dc8129077e199435786030c02284a090c0790102021c10981e6816b11141e64081809602d41d68079010214ec37981210c6224f2090c04b123502d603c81008103189c2e1407987a601e402580190102012c00c80b5010e173c21383fb04320b54164830d0baa048417086330096006404382d5075a212c431888b11a2)))) (q (q (ReplayFast.packedGroup 6 0x2bc0ae82b702da03bc0b2409f875e029c1d6809f017a06a204fc28f013e0294090833e817b0ad41d683af021614440a18655026e033c11d80bd036a03c60ac8213079207c2050c0490142079a05bc3530d8e13941a440b59a3e0cac6934013802601641d680b7149901660098059016a02dc0b8857f0b06157c0a040b580260b6405b801300b205c40768255016903b628885270b020ec416e853c816b038c08880b5047a146c1d340b580b2038c16a80b503b6105468f40b783ba004e02c8137032e050c0be80e301e20c8c2e88c9d1d6a154c0f380b7002618042248191049a07c415c821b054203b40ff859b0372029c36c869b055a09ba078c0a7032e050c02c813701e20b3c0f882b90322084c0dc8233016d03c60ab80f113cd065e07180a7029203ac07f82b5032e0b5408882e919a1016602c828e857f12ac6cd421984320afa192c45506d10c4e2708d38803b137400e427589ba161c00e401b84ea006a186c51503ee13642ac430787e603e42e24305927a18bc49d4303853e244a17fcc190552304a00dc48b09ba006c38e42f985f2318217ecd2b1a5e0abc61142258be6089217dc47107e618a42f18a6a85f30abc6e542f19bd6372c10b8c6085cf22e4517852312e10b7e3ea829f0fa50a266228dbd055e36da0fec497066e0daa0fccc5306ee318202cc38300b1074e22781f909120a220abc5630c9501660e98059075a0b8c0ab81fc85b711bc2088a768307060c6f042cb82a6104c1a042bf921e0a7448442bd9d0e193214bc8350c5e20ca13cccc319820aa4663422f850a06d2113c211013a11bc09789e681a704fc069420b88de1c6a00ec01d04ea1be20c5c00d068105e662c8de5042e37120b0c18b141101ae0358356821702a432a814702161914053413b8bfe17f4105858082170be411482cb0d1e051c09b814305620b2409d810b0dfe029a09dc1470b6604ec053410b8a4202f40858415090e17dc2cb823b024f0bcc309872b0c8607a405b410b8bda179c28282630e620fc406d8578816f233c085889500aa234405b862f11a5042e0a38296816f0a5c0a28147112a20ac3e182970216210c40b88d108a20ebc0bc81270566220c43780e3016e232a093c29702f2220c14f881711a211442cc812710de089c3b482790a2205643824127852e058413c86f3045e0fc2085c2970b32216c10d8311028a1f0c26380e300aa220c465811111a2042c15e829f10de049c41542a59d423382144c08d0a460dd2047c08f0511082e2c5820a811f13a40474101806e0a92039c073020101c60388100855f0d7c08042a986ba040214ac363020104360868dc881030c84040413b855e04ea147c25b05f90a36071830c84cf2644189425d89460a3212cc4bb1cfd095e54f8048847b0c9414a423388920f1210cc2a1053e241a102c1450499062e32b8a32829b19644d940fb897605ea00bc01701f5038e0a684730822062c24285d519b6038c1c583ab0b8a0cea0c5c14d01c6104423985cf08460b9a0a6c13707f6084c0c5814d03e20a840a681f1044e1754102829683bf0e64080418b83be079a0a6c14d0316077615980a683b70b6c0b241a783b636e20c5c219057e0b24205814d0d5a173c0c585f703c2109c197418b89c2292c010855b03c1053623985cf098e10440a6818b078612120c5c5cf0822053412c837f01c6138410c82bf0592062c52585130bf209742d98cdb098e051406787130e9206661c281aa8317173c208814d04b2038c270837f19b60acc7a8414d882211cc08a85cf03be104466d837f04320b2415f82cb01c62a7c12b814d031617d42fe85b1046602546ff881c8317138428985b1031505362e7841119b60dfc10c82c9057e038c54f84c708e60acc18181dd04be05340d3814503ea328c200809d019a066464d841106fe08f445c419988220dfc54f819884af086416582bf059210441bf80e3153e095c133825f0b620acc04a8dff060a36a212bc219057e0b24208837f01c6173c11987090bfa138428981a70f3908ce15982570bea13843a3410d9a660f946f840d781ae04342eb8eaa84430fe41fe812e83eb08cc11081f484f70cac08d8c1c848b007c10a413f827e01241d5869900d108d6008801700f508ce17d81f483b71d3c629413f8612012418385510d32249409f8e2714de0e1c1a181db001e00344aa80d08443046c08e8c16842f0d8408041dd85ba02520d0c347020105be61e8d23023233b208bc11702de31ec0e68c9282df072c0e88d6082070eec081415383ba04020a8c2e50681049e1598d1c8203049c080888e827705845444127828e0912080c13b115e0914080841308a605bc6704101824e054c0a88245098e381c43e81450f7a0a7c08088a482f311c40d04127827622bc1108217048a05143de84c710fa20042388625024e10440bc4127848a131c43e84710c4a02740938179914a05e445341278b9e049c202422182a204ec1228055153e268c50d88750436131c4b68145027e21f449282350f79085e122816f875e22aa0a8c15102a704ec4574151848a1664455413b9156015431788ac821f0ebc23040b186760d041e0818e813b108c6fe40698676279c154405580d2183409b8a9f013a051c05882b7075e051422b82ff0222205c0a9857f0b02169c294850504f6015407f82bf0586) (q (ReplayFast.packedGroup 6 0x329c4c381a50b6608fc06e8328811302fc64880131b82054c290836f011222e404ac0a10c9202aa044cd9b0026148405f8c91004a12ec05880bd0156192472081751aba03f40f6810680fb004c6298c3918c2318c624851509ae0e340a786d50e160c342ac8c3103da1352035c0bd0142096a02bc05f0d55005644e87d503d22462009c013009202b47208015019a00fe0f280df1091005600a8163015a004c00a813f0982025200ac0ad1c82004c05480c7019e012402b803f010203340568015011207b40b8809900e201ac6638dc91bda32646b9839300fa072c05980e5043d01ae10b806b1ab902666028c2b0132317a044c013015a020401f80570092033c06380a9002a02d40b88089014a085c66381fb1bd9029660681fb18c502266e681fb198101ae04c8c90802b3b5c1a98357042a06bc00a800d067e0cf4597849703fa01ac04489031bf6031426d40578092004c0568057093a125401f8081019a038c76b84f1014a033c054812705e20cec19f8e4101e2003c00681e506d60024091816105ce068408b8848824718141e885dc81c71d2c0638215016b004c430409f937218bc4db403f802600fc2738049018e142410a8201120500fe01f80af07de049c2f485e701c604b40408013019e044446b823f05de068405a89fe807f004c04080ad013e033c2878187002602b402480a500b2031c0bd8123026a07d401f8ed71c8206aa01fc1311e3e1c3406d8749007e066209ac0ad19460cec0c483b50269048e00980ad0092031c0bd850f0bde048c730417b8a1e13940bd819f062a08046e689ab034226c20bdc17b067e100c0fa418f855a044a0c3c1870a1e02b402480cf018e08540cf8181031305ec19f8eb903e9061e0098081015a027e04f851309720c7426d417d8102226a035cda7187202f410b8b7116e60afc6cd80d907ee01aa0bac2e5067d05c66d38c39042e366a0b6cc651be2085c6e8416986521cf20b2cc91055232620aec39102b900c60188087095500c6730833b02ce0cf424a803102a505760d08dc082b3001467f82411b71055e06c809d0801052606c808701ce09f20a3cded1bba0aa46e64019864a00620a2c2fb0031045608a801882870c1c00c408f811e00620a0c2cb003104f611380188203040400c413b854a0062098c131003104de1058018826b0b6c00c410f821e006204ec09d003102c605880188247048c00c406980d20062099c30f003104b6146801881eb03d400c40f981f20062093c3f300310496670801882430f7c00c410983ae006203fc07f003103de263801881e307ac00c40ed87520062075c1330031039e0c7801881b311bc00c40d388260062060c411003102f62298018815f11c400c40ad87560062055c485003102a62408018814f11fc00c40a588fa0062050c4550031027e5ce805781a6015a049c47b0031021e10880188103051c00c407786e624a2037c2a9042e317202cc1450031014e65886708093120c00c4039810e226a00cc01903c1007e009803b00a6090c0494019814e006419380a1002614441d880d9003e0b94010401f802602bc00c8327014214441d8805901b2124c2e385f50ede0b04168801f05c607ca00fc327009229140a483d70391006605780130032007c15980390142016407685c714c500e600f82b3003204dc05785210a22004c0a180ad05ee02a4114823b05ba16041d882c90aa600e42fb82630a96038435a86670e6604d4109846d049900e609b84510b2e16cc093401f803204dc05785210a22079c15a814304760bcc228801f0bee165c309872b0c8602ac0f8401f803e050c11d80130a220ec42c082b5026e02bc29084e9007219c401084c3097e06d4052806f081e03ac35a86690cc204940f8829d04a609b201cc5c90b1e00e409b81430476114428882b5018203c434140398c12007c0578521000601245228475025d007e15a80af0026016447680ed0582171c3b740198032007c01c8149055a02bc288801302ea195401a85810762061c08485f70ba215c201cc01f00321444009849f04ba0c5c0cb8742803f007c00c82f70291007e42881e680330ab405785210006144400c822b0602007c190825d030217040b4812c803f012400c82ad00ee0b6418080af0a22004c2c0874305da061c0de81c90aaa06b200cc511055a050c05785210376012444e801f0496039c12882bb08ba0c5c00983b1007212540c3809f00321de41ec833080731d0c1f880bc803f012415680af0a22004c07185d7003e16042fb85fd081e252407b401f8bae0ab40408181007208c41ad801e82170aa46d340d98a0e0362077cc39055e366a01dc50b0a0a0e541f68345007502f60c08034816f03240df40af80261bca052c2b50749027e1d8813a80270ebc00980af0291004e1d780bd01de18bc09a80ef014a0c441d680bd075e012404f801301c6062405b813d032208e40f88205021606e410d8523089a068435f8b6703a9042e0c881c103e102961d7810b014a0ae2085c0bd01de18bc1d7813481df02bc1d781e6815f03bc05e83af075a0e5c09e823906ca074c05740ef875e027c0c840bd875e04da057c143047502961d7809f00920eb406381ef03860294260854e814b0ebc04f80c7019a07bc2b1821502ae0b0c2b180a50dce0e842f4857a814b158c0098149099a) (ReplayFast.packedGroup 6 0x324014801b005a072c030810b1b35006e25884b51bdd00660048013006e030c01080c9022a192449484c10856005c013800b005600946b5827900ba006403a810d063e134c15e83588033002401b8013019204543248929004a17d42d58ce3018600842158017015e35ac13c8059010205842c0853f0096154c00c891b11b618bc46c40198012008402e8299055a099c44b814d00321f140dc81d9004604a435e8d1f1b5a1a2c0278203003a006c2c48246802f00942fe8031022a10ac0578013001203243248017006e24a42608431085e016404080250bfe05542d585b30a66146c1858287006900c608a80af004a004c00480211ad6030c01881470b0200cc65885df042a0c52019c0250bf900c60108115015e00940194017801200dc49480590042009411a807b0636017c01880170067014c2fe4017802e0a4a018c009004235ac01280370026051c2c082450629005e28c84e9011e15c427a80168057017c0ce402982ca3252012c009004a13846a98029002602840928e3104b2387c05b40298142004c2b980ab01921922012c009004200dc02b8025005200ac10a89b1001200dc02b8021004a00a401582151ace004c0ae89aa8057030c00440298012030c0144025801200dc02b80c3040200240098d53021e15fc55180910192030c02a808101420494004803700ae08540108d67002600ac012815d12a500ae0098033043900a6004803700ae0802010c00901b200840098087001200dc02c802b0682026c24a802880570ed406d40299ea604c2010c11502010026009800901a200f4018802106823bc424a815306a6036408a402180760084009800901a2001c379859100d6049414b40218052010c27280130012034401e8031066e00ac0358125004213841898e1f0ada0a6c0af811105de0bf2010c02b00260024014804309ca0084068803d00620cdc051808102ba0d3410a84e70a26060408881b305f9010e01d801300120344003859100d6049401481531dae1b1c13b857d0402027a01dc013001203440358125005200f401880a3000e020401d80210d8e139413b8dab0afa01e2018c0311a1e054a01dc17d0026002406880070b22020444e802b00d6049401e808500b21bcc2c181750afe1f5409c86651246154c397846d0102004c40e803b10f500ae01480810056225a01dc317007500ae014801300120344003859100d6049404081610de60c12011c21b0031008600980ef1b41006632d8978801302fc02c80130012314c0118153189212ec00c802b1cc20d04010804118c6305c1c68149036d00ae00c80298026021a00cc0130046054c00c80fb09760cfc20181f5067602f404e85ef07c10066009802302a6002405f8081004231240098c5318c60e340a98019118a30e4602807f01da14fc01281cb1856010c2888ca6804b25744b9862f12e900661b68013003201f2010c013004215cc32480e68043138405084bb00260084092838906ce15a2011c06706aa002461c801302fe318c03380bf180a008c012836d005200646308e3b0176074462f81ed032a035410f402981b2004c05f80091872008c012806714c2297c09783b5050a24a471d80fd03da0262012ca6114be22e409e81f88047019c0bf8009017e004c01880d91872004c6318a6114be38ec2be8103025e13cc1da8c31050a07dc04c4009804601c40128295005212cc05f806702fe00240098ed7006238ec6d38ded1932361c5e98045044237aa014c025052a02fc011806702fe12cc01482851dae38ec6d38ded1932361c6b981cb1c1500a60658120804b01c405f802302fe004c6d08c951bba3b5c6c280450026376c5de80bf00ce002409e84b28047016400981530976008c157802b004a361403284e70a26067c6dc81a7023e02a467f4025817e004c01182af0112016c002815300563254012804d097601640bb84df04e237840148063012a33fc0ab84030222343c135836d0e2e025c33d4095813603c4755402985fa1cf40148ce3096a377a044c01302a6008c1578da1005602fc64a804d1c82188c0508d85012a376c1c48089008a0d9c05c8f031bb902560098023055e054c01586231b0a0a140218e4117762ef40268379026e0254097814b077205a204ac0131b4202bc3908ddd1c16291c0e3832b13a606946dc40898026188c6c28e41014232546d084bb1bb60e2400c804506ce02ec6ee80f504fd00ae0098023055e02fc0a9804d005614440098089012a3902044c013055e368464a8ddb03a2079440d402b802632540128da1029215cc6ee802b00b6382c6c28089033e0a042048de1024e060c30f893c8113004c0028da11b720cac11186911c7e337c0ad8ddf19c60562015c0130ae637746d08e41008614fc4e9819b034a36140158db88047004c0a980bf1b82366c648808905f202942b98dcd0046071c0e582491ab900ae1958a468047382c6c18065174a008c6ae85111c5207b4015821f1b9e1a4467185ef1c7e33e41518db2814b004c6e0808905f202fc6488d9b02a612ec02c80a51aba072c0108dcd1c16360c03284e70a26067c6d9823f023e33e4054c09b1d56035c07840218026138428c8721004202bc0758115050502960098dc101120be40a98e41050a188c6c18ba5174e0de409b80431b36004c0a984bb02761c846e68e0b038e))) (q (q (ReplayFast.packedGroup 6 0x17cc06080d3000200cc00c4001800a012400185f30b060124069892900260034000817314b5003652e8119161d000606989290026003402480030bd617cc060801100b213dc1aa80008027012400185f30182063c00340018002003c08c80248023034c494800d0022279c72284c100420a1402480030be217ac2f980c1056600b40038093025e16d418c849f0002003c0c98119185e316c623804304e9001602480030be217cc06980050c0a0c240e78257063a005c10382c500d203a4494800d0022130473f80210032024c18c812e800b03040028081026600e2005c049000617cc0608d65000d0016002800b01a624a40208e4500420e1c06080930026012400185f30082006406982850be217ac0608403001e005415882ab05de13da00ac0e900722734084400f801e0052009c011038a093c71b400b800a034c2964005800617ac069802b0036001406982850092000c2f585f3010201641708013007a008a002c0d30092000c2f98285000a096c02c828f10920bd400588b8803704b40408038802f034c12b820701fd000e06980350092000c0b38e611cd2007a00ac03f183d003e01d8d2d052a34a2001c003001e012401a80d30182054401b8041080600c2001c03501a60a1404080031cfe130402c8a970192004e06080d31092235c00d81168007003c0018015006a0124069801300610056024800f01a608bc0034003806a012400780d3050a030400182650062100c702400380b2095c00a8035001e029c049800301a60a140208ce31d26036c1a089290bee08b41758545058e0dec21e806d028a007200ac0350092003c01480d3050a0204060804500b2011c1a08e0512520994070822f002a03dc00b401585be005414f830301162442023c0410062001c0c68112808b034c00980350092003c00fc0470061003e0698ef1001a00440078f37050a089412c85e70bda012401a8081008e013c02c80bb01f2011418e80390de6007c02840458bce034c778800f001a013c05d80f9010200d40248f3700b209640238503050a0894029804b008a0134157811f023a334a026c04d181e0cac44d404d84f603ca022c503008a05bc144804d1821012e06980211de2003c006804f0176020401a80491e6e016412c8047050a08942f380a70126000c08285110a0a0e5421e859300960a4c028c21900a20114608405389c23bf2027c0d304b20124775404b83260824148400381a60a1416982c5030a097c0c282d7058a04ac06982850092000c29081e30096160c074884915ae073456e404b887610a47788a551cc1011e060840301a63bc402340159232002402c80c104ae227400a891b089219a41d98082806300c400c404781a60a1402480070362100c088828b1c0a17da014c029008e36c414a8db4808f085c1578dba808b140c157816e806300c42818119023e0abc691404387ca00fe61282a9184100c600c80290a06046c61282a9183d00be62584fb0dfa38fc739802f005217c462740198062006467d82af1a0100b61538264803300c400c829519ed009e0138de718da0abc6ea402186f2279a003c0d30c7600fc016803d0682044400383f5004100b675c811107ea00b201fc0d31c2e030407b863b080605440a08929002d00ee15782171a6100a661f8c3d0552310a012c3e5188d004e02c80fe800b00fc01d8025050a3984778836d007a010400282af1ac2324c67e8d9f022e00a2002c013007e009477880411a0600f464b8285000a39841b6803b1b4a05ac014c02901a1009601f80d3004900ee01d801318ae0be40498013008e00ec01f8a69189a315c17c804300b203446048c3b1e6e306c02282851de230b407e81cb03da012c1068c6f0afe01361c681b6809730cc7a18236808b004c01d8c5701a60be2021c03d1a1e3bc41e7837a807f004c01d803f189a315c1548c66807f00fc14a82af1ba500fe6f182171b8500ee00480358182034c019c35506a612540c5403185fe3052016c02b009203441a08929092a09a4010402b809200dc12c8e7f125212547a98020805303f41078f3e80030024000803701a624a473f804900410006000816d0092009e0378c51052a371a000cdf11baa000463682af0092379a000c00117da2fac6f880370e02024c03b400180023752011c3410043160c0a18016800337c40108de71da237dc00080a7018617742c18ccb0c1e0e3c5174021809237c200cc2170552305200bc0090102029c00c84c9002d00660d18038802f006405f80c91c3a131418e802100460abc1548c6918ce31ac1c680168047004c002817909ae008c62a8c57186e302c1ac8e4304e5008e0098073042e33146d180231bc500860098021188e00140bc8d991b8632fc039802383f6041a010c00901a6096c051884900420a546e98d9d039a357a010cc35189a0734613401980320cdc26284c905c20c7400ec059010200240608849022e058400dc1a1101628ac04589fe8033016472080190a1e079400480c101a601640408013117221240b581df04c100660f2800901a6004c45c884902d6002c0ef880a802f183c517400b8026045c0b5808d05520abc0b38c068013004c00480250016390438080c90b0600fa005c0190012004c01b80c9022a192449484c10856005c013836d0bca002400980c30042002c0128d6b04f2) (ReplayFast.packedGroup 2 0x440038043127624dc02c8611059a1f6a008c0490006034c2f9800d02a2000c15980490bd617cc01380c101a6010400980190086016427b400b8092000c06985f3001a002c007c0110031002e02480030be60464005800e8003034c00185f3009200140068001002301040a8400d8a5a160a000c0490006)) (q (ReplayFast.packedGroup 1 0x3401a802700020a142f8800b000e0aa42678c4f184e12bc017800e800f001401a80490006002c2f980d3001a17ac01380550be20a640608c6b1896) (ReplayFast.packedGroup 0 0x48049000617ac06985f3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24684 : (runProg 6 (evenMask 217) (s24684,get4 s24684 0) p24684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h44 h56 h64 h72 h79 h80 h88 h98 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5155 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,Z5733,Z1167,Z1167⟩,⟨Z2236,Z6694,Z2236,Z2236⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z6040,Z1395,Z1395⟩,⟨(R u80 Z2476 80),Z6953,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3505⟩,⟨⟨(R Z509 u76 76),(R Z5335 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1532 93),(R Z6248 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7266,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3799⟩,⟨⟨Z967,Z5508,Z967,Z967⟩,⟨(R u98 Z1963 98),(R Z6484 u88 88),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7576 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z4402⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z5196 u15 15) u20 20) u79 79),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5801,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2313 109),Z6771,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨(R u72 Z288 72),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u12 Z1425 12),Z6088,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2514 113),Z7054,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5371 u20 20),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1590 93),Z6284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,(R Z7341 u88 88),Z2734,Z2734⟩,Z3866⟩,⟨⟨Z1025,(R Z5546 u100 100),Z1025,Z1025⟩,⟨(R (R Z2053 u8 8) u56 56),Z6570,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z2975 124),(R (R Z7660 u44 44) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4606 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1321,Z5958,Z1321,Z1321⟩,⟨(R u45 Z2331 45),(R Z6832 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩,⟨⟨(R u72 Z383 72),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1485 93),Z6138,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7138 u44 44),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3618⟩,⟨⟨Z722,(R Z5410 u20 20),Z722,Z722⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6404 u88 88),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2777,Z7499,Z2777,Z2777⟩,(R Z4174 u56 56)⟩,⟨⟨(R u93 Z1082 93),Z5601,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2133 u97 97),Z6608,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3022 u60 60),(R Z7769 u44 44),(R Z3022 u60 60),(R Z3022 u60 60)⟩,(R (R (R Z5065 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5231 u15 15) u56 56) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R Z6004 u44 44),Z1355,Z1355⟩,⟨(R u109 Z2364 109),(R Z6864 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3434⟩,⟨⟨Z459,(R (R Z5306 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 Z1501 29),Z6198,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2602 113),Z7207,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨Z920,(R Z5460 u56 56),Z920,Z920⟩,⟨Z1828,Z6444,Z1828,Z1828⟩,⟨Z2820,Z7534,Z2820,Z2820⟩,(R Z4294 u20 20)⟩,⟨⟨(R Z1142 u88 88),(R Z5671 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2185,Z6654,Z2185,Z2185⟩,⟨(R u124 Z3080 124),(R Z7801 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5163,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1191,(R Z5739 u56 56),Z1191,Z1191⟩,⟨Z2240,Z6726,Z2240,Z2240⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z256,(R (R (R Z5254 u15 15) u56 56) u79 79),Z256,Z256⟩,⟨Z1404,(R Z6054 u88 88),Z1404,Z1404⟩,⟨(R u49 Z2491 49),(R Z6974 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3531⟩,⟨⟨(R u12 Z516 12),(R Z5341 u20 20),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1536 93),Z6261,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u124 Z2663 124),Z7285,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3813⟩,⟨⟨Z972,Z5521,Z972,Z972⟩,⟨Z1974,Z6500,Z1974,Z1974⟩,⟨(R u49 Z2908 49),(R Z7614 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5200 u15 15) u20 20) u79 79) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1278,Z5816,Z1278,Z1278⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z293,(R (R (R Z5272 u15 15) u79 79) u100 100),Z293,Z293⟩,⟨Z1444,Z6096,Z1444,Z1444⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7086,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3579⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5377 u20 20) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u64 Z1621 64),Z6358,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2762,Z7362,Z2762,Z2762⟩,Z3876⟩,⟨⟨Z1035,(R Z5560 u103 103),Z1035,Z1035⟩,⟨Z2070,Z6578,Z2070,Z2070⟩,⟨(R u124 Z2983 124),(R (R Z7668 u44 44) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4706⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5218 u15 15) u56 56) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,Z5968,Z1327,Z1327⟩,⟨(R u45 Z2335 45),(R Z6849 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),Z6148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7154 u44 44),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3645⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5417 u20 20),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1786,Z6418,Z1786,Z1786⟩,⟨Z2782,(R (R Z7505 u44 44) u88 88),Z2782,Z2782⟩,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z1096,(R (R Z5609 u100 100) u103 103),Z1096,Z1096⟩,⟨(R Z2159 u44 44),Z6618,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),(R Z7776 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R (R Z5069 u15 15) u56 56) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5236 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,Z6012,Z1359,Z1359⟩,⟨(R u45 Z2384 45),Z6870,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3454⟩,⟨⟨(R u12 Z471 12),(R Z5313 u20 20),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1505 29),Z6210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2612 113),(R (R Z7231 u44 44) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩,⟨⟨Z924,(R (R Z5465 u100 100) u103 103),Z924,Z924⟩,⟨(R u109 Z1906 109),(R Z6458 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2834 u103 103),Z7540,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4314⟩,⟨⟨Z1146,(R Z5685 u103 103),Z1146,Z1146⟩,⟨(R Z2212 u44 44),Z6664,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3087 124),Z7810,(R u124 Z3087 124),(R u124 Z3087 124)⟩,(R Z5105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5174 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1195 u88 88),(R Z5749 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 Z2274 124),Z6753,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z269 u8 8),(R (R Z5259 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1409,Z6066,Z1409,Z1409⟩,⟨(R u49 Z2499 49),(R Z7002 u44 44),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3546⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5356 u20 20),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z6266 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2672 124),Z7311,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3842⟩,⟨⟨Z985,Z5531,Z985,Z985⟩,⟨Z1987,(R Z6508 u44 44),Z1987,Z1987⟩,⟨(R u113 Z2934 113),(R (R Z7636 u44 44) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5204 u15 15) u20 20) u56 56) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R Z5839 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),(R Z6811 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R (R Z5277 u15 15) u79 79) u103 103),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u124 Z1452 124),Z6114,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2526 49),Z7090,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨Z671,(R (R Z5390 u20 20) u103 103),Z671,Z671⟩,⟨(R u80 Z1644 80),Z6371,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2769,Z7371,Z2769,Z2769⟩,Z3881⟩,⟨⟨Z1039,(R Z5573 u56 56),Z1039,Z1039⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u124 Z2987 124),Z7697,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R (R Z5057 u15 15) u20 20) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5223 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1335,(R Z5982 u88 88),Z1335,Z1335⟩,⟨(R u45 Z2339 45),Z6854,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5296 u15 15) u79 79),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1493 93),Z6162,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2578 49),Z7177,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,Z6426,Z1791,Z1791⟩,⟨Z2786,Z7513,Z2786,Z2786⟩,(R (R (R Z4213 u15 15) u79 79) u100 100)⟩,⟨⟨Z1111,Z5633,Z1111,Z1111⟩,⟨(R u98 Z2170 98),(R Z6630 u44 44),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z3032 124),(R Z7780 u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z5075 u20 20)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5241 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1370,Z6020,Z1370,Z1370⟩,⟨(R u109 Z2411 109),Z6876,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨Z491,(R (R Z5319 u20 20) u103 103),Z491,Z491⟩,⟨(R u29 Z1509 29),Z6220,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2616 113),(R Z7241 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩,⟨⟨Z932,(R (R Z5484 u56 56) u103 103),Z932,Z932⟩,⟨(R Z1945 u34 34),(R (R Z6466 u44 44) u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2839 u103 103),Z7544,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4322⟩,⟨⟨Z1151,Z5696,Z1151,Z1151⟩,⟨Z2223,Z6678,Z2223,Z2223⟩,⟨(R u124 Z3094 124),(R Z7821 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1199 u88 88),(R (R Z5766 u100 100) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2299 45),Z6758,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u72 Z277 72),(R (R Z5263 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,Z6078,Z1413,Z1413⟩,⟨(R u113 Z2508 113),(R Z7016 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩,⟨⟨(R u12 Z567 12),(R Z5366 u20 20),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),Z6274,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),(R Z7320 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩,⟨⟨Z1018,Z5540,Z1018,Z1018⟩,⟨Z2031,Z6518,Z2031,Z2031⟩,⟨Z2953,(R Z7652 u88 88),Z2953,Z2953⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5209 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R Z5871 u56 56),Z1307,Z1307⟩,⟨(R u109 Z2325 109),(R (R Z6822 u44 44) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5281 u15 15) u56 56) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1473 29),(R Z6124 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2550 113),(R Z7100 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3601⟩,⟨⟨(R Z695 u16 16),(R (R Z5404 u20 20) u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1756 98),Z6386,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2773,Z7492,Z2773,Z2773⟩,(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z5583 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),Z6596,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R Z7705 u44 44),Z2991,Z2991⟩,(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z5996,Z1349,Z1349⟩,⟨(R u109 Z2360 109),Z6859,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3385⟩,⟨⟨(R u65 Z440 65),(R (R Z5301 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z6182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),Z7202,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩,⟨⟨Z883,Z5441,Z883,Z883⟩,⟨(R (R Z1815 u97 97) u100 100),Z6434,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2810 u56 56),Z7517,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R (R Z4238 u15 15) u56 56) u79 79)⟩,⟨⟨Z1120,Z5662,Z1120,Z1120⟩,⟨Z2178,(R Z6638 u44 44),Z2178,Z2178⟩,⟨Z3038,(R Z7797 u44 44),Z3038,Z3038⟩,(R Z5081 u20 20)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5246 u15 15) u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1383,Z6032,Z1383,Z1383⟩,⟨(R (R Z2457 u16 16) u44 44),Z6948,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3498⟩,⟨⟨Z504,(R Z5326 u20 20),Z504,Z504⟩,⟨(R u93 Z1528 93),Z6238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7258 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3767⟩,⟨⟨(R Z957 u20 20),Z5497,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1956 98),(R Z6474 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2878,Z7554,Z2878,Z2878⟩,Z4346⟩,⟨⟨Z1156,Z5719,Z1156,Z1156⟩,⟨Z2230,Z6683,Z2230,Z2230⟩,⟨(R (R u124 Z3101 124) u128 128),Z7844,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5158,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1170,Z5736,Z1170,Z1170⟩,⟨Z2237,Z6696,Z2237,Z2237⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z244,(R (R Z5251 u15 15) u79 79),Z244,Z244⟩,⟨Z1396,Z6046,Z1396,Z1396⟩,⟨(R u80 Z2479 80),Z6956,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3506⟩,⟨⟨(R Z511 u76 76),(R (R Z5336 u20 20) u56 56),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1533 93),Z6252,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7267,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3800⟩,⟨⟨Z969,Z5510,Z969,Z969⟩,⟨(R u98 Z1967 98),(R Z6486 u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7598 u44 44),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,(R Z4406 u56 56)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5197 u15 15) u20 20) u79 79),Z35,Z35⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5803 u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2314 109),(R Z6772 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z289 72),(R (R (R (R Z5269 u15 15) u79 79) u100 100) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6090,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u113 Z2515 113),Z7082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3570⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5372 u20 20),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1592 93),Z6288,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2754,Z7344,Z2754,Z2754⟩,Z3868⟩,⟨⟨Z1029,(R (R Z5547 u56 56) u100 100),Z1029,Z1029⟩,⟨(R (R Z2054 u8 8) u56 56),Z6572,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u124 Z2976 124),(R Z7661 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4674⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5215 u15 15) u79 79),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1322,Z5960,Z1322,Z1322⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1486 93),Z6140,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),(R Z7145 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5411 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6408,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2778,(R Z7501 u88 88),Z2778,Z2778⟩,Z4182⟩,⟨⟨(R u93 Z1083 93),Z5602,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z7771,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z5066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5233 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,Z6006,Z1356,Z1356⟩,⟨(R u109 Z2365 109),(R Z6865 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3437⟩,⟨⟨(R u12 Z460 12),(R (R (R Z5308 u15 15) u56 56) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1502 29),Z6200,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2603 113),Z7209,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨Z921,Z5462,Z921,Z921⟩,⟨Z1837,(R Z6450 u88 88),Z1837,Z1837⟩,⟨Z2822,Z7536,Z2822,Z2822⟩,(R Z4306 u20 20)⟩,⟨⟨(R Z1143 u88 88),Z5675,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u124 Z3081 124),Z7803,(R u124 Z3081 124),(R u124 Z3081 124)⟩,(R Z5092 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5168 u56 56) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1192,Z5741,Z1192,Z1192⟩,⟨Z2241,Z6740,Z2241,Z2241⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z266,(R (R Z5256 u15 15) u79 79),Z266,Z266⟩,⟨Z1406,(R Z6056 u88 88),Z1406,Z1406⟩,⟨(R u49 Z2496 49),(R (R Z6975 u44 44) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3536⟩,⟨⟨(R u12 Z522 12),(R Z5345 u20 20),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1552,Z6262,Z1552,Z1552⟩,⟨(R u124 Z2665 124),Z7307,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3818⟩,⟨⟨Z979,(R Z5522 u100 100),Z979,Z979⟩,⟨Z1978,Z6502,Z1978,Z1978⟩,⟨(R u113 Z2921 113),(R Z7616 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5201 u15 15) u20 20) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R (R Z5819 u56 56) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z6799 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3263⟩,⟨⟨Z298,(R (R (R (R Z5273 u15 15) u56 56) u79 79) u100 100),Z298,Z298⟩,⟨(R u124 Z1446 124),Z6102,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2522,Z7087,Z2522,Z2522⟩,Z3581⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5378 u20 20) u56 56) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u64 Z1624 64),Z6366,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2763,(R Z7363 u44 44),Z2763,Z2763⟩,Z3878⟩,⟨⟨(R Z1036 u88 88),(R (R Z5562 u56 56) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2071 72),Z6580,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2984 124),(R (R Z7669 u44 44) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5220 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1328,Z5974,Z1328,Z1328⟩,⟨(R u45 Z2336 45),Z6850,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3353⟩,⟨⟨(R u72 Z392 72),(R (R Z5292 u15 15) u79 79),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1490 93),Z6150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2575,Z7161,Z2575,Z2575⟩,Z3649⟩,⟨⟨Z830,Z5418,Z830,Z830⟩,⟨Z1787,Z6420,Z1787,Z1787⟩,⟨Z2783,(R Z7506 u88 88),Z2783,Z2783⟩,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z1107,(R (R Z5613 u56 56) u100 100),Z1107,Z1107⟩,⟨(R (R Z2160 u34 34) u44 44),Z6620,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u124 Z3029 124),(R Z7777 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R (R Z5071 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5238 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,Z6014,Z1360,Z1360⟩,⟨(R u45 Z2385 45),Z6871,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3455⟩,⟨⟨(R u12 Z472 12),(R Z5314 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2613 113),(R Z7235 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩,⟨⟨Z927,(R Z5466 u100 100),Z927,Z927⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6460 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2836 u103 103),Z7541,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4315⟩,⟨⟨(R Z1147 u88 88),Z5688,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2214 u44 44),Z6666,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3088 124),(R Z7818 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩,(R Z5107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5176,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1196 u88 88),Z5752,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u124 Z2280 124),Z6755,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3183⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5260 u15 15) u79 79) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1410,Z6068,Z1410,Z1410⟩,⟨(R u49 Z2505 49),Z7004,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3547⟩,⟨⟨(R Z562 u76 76),(R Z5357 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),(R Z6268 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2677 u100 100),Z7312,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3843⟩,⟨⟨Z986,(R Z5534 u103 103),Z986,Z986⟩,⟨Z1996,Z6512,Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R Z7638 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4498 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5206 u15 15) u20 20) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R Z5858 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),Z6813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z323 u8 8),(R (R Z5278 u15 15) u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u124 Z1454 124),Z6118,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2529 49),Z7091,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3594⟩,⟨⟨Z688,(R (R Z5391 u20 20) u103 103),Z688,Z688⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6374 u44 44),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2770,(R Z7377 u44 44),Z2770,Z2770⟩,Z3882⟩,⟨⟨(R Z1040 u88 88),Z5575,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z2084 45),Z6590,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R Z7698 u44 44),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5224 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,(R Z5984 u88 88),Z1344,Z1344⟩,⟨(R u109 Z2356 109),(R Z6856 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨Z406,(R (R Z5297 u15 15) u79 79),Z406,Z406⟩,⟨(R u93 Z1494 93),Z6164,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2579 49),Z7179,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5425,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6428,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2787,Z7514,Z2787,Z2787⟩,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R u98 Z2171 98),(R Z6632 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z3033 124),Z7782,(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z5076 u20 20)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5242 u15 15) u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1374,Z6022,Z1374,Z1374⟩,⟨(R u109 Z2420 109),Z6887,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3489⟩,⟨⟨Z492,(R Z5321 u20 20),Z492,Z492⟩,⟨(R u29 Z1510 29),Z6222,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2617 113),Z7243,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z933,(R Z5486 u103 103),Z933,Z933⟩,⟨(R Z1946 u34 34),(R (R Z6468 u44 44) u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2867,(R Z7546 u44 44),Z2867,Z2867⟩,Z4326⟩,⟨⟨Z1153,(R Z5708 u100 100),Z1153,Z1153⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨(R u124 Z3098 124),(R Z7825 u44 44),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5193 u15 15) u20 20) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,(R (R Z5785 u56 56) u100 100),Z1203,Z1203⟩,⟨(R u45 Z2306 45),Z6759,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5264 u15 15) u56 56) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1414,Z6080,Z1414,Z1414⟩,⟨(R u113 Z2510 113),(R Z7017 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩,⟨⟨(R u12 Z568 12),(R Z5367 u20 20),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1580 93),Z6276,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2714 113),(R Z7325 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3855⟩,⟨⟨Z1019,Z5541,Z1019,Z1019⟩,⟨Z2032,Z6520,Z2032,Z2032⟩,⟨Z2965,(R (R Z7653 u44 44) u88 88),Z2965,Z2965⟩,(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5210 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1311,Z5875,Z1311,Z1311⟩,⟨(R u109 Z2326 109),(R Z6824 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5283 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1477 29),Z6128,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7107 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3613⟩,⟨⟨Z696,(R Z5406 u20 20),Z696,Z696⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z6390,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨Z2774,Z7493,Z2774,Z2774⟩,Z4138⟩,⟨⟨(R u93 Z1070 93),Z5586,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),(R Z6602 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7706,Z2997,Z2997⟩,(R (R Z5062 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5228 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,Z5998,Z1350,Z1350⟩,⟨(R u109 Z2361 109),Z6860,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3388⟩,⟨⟨(R u65 Z441 65),(R (R Z5302 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z6184,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2589 49),(R Z7203 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩,⟨⟨(R Z904 u20 20),Z5442,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6436,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2815,Z7531,Z2815,Z2815⟩,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1127,(R (R Z5664 u100 100) u103 103),Z1127,Z1127⟩,⟨(R u98 Z2179 98),(R Z6640 u44 44),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3043,(R Z7798 u44 44),Z3043,Z3043⟩,(R Z5082 u20 20)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5247 u15 15) u79 79),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1388,Z6034,Z1388,Z1388⟩,⟨(R u80 Z2468 80),Z6950,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3500⟩,⟨⟨(R Z506 u76 76),(R Z5328 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1529 93),Z6242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7259,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3793⟩,⟨⟨(R Z958 u20 20),Z5498,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 Z1957 98),(R Z6478 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7559,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4350⟩,⟨⟨Z1158,Z5723,Z1158,Z1158⟩,⟨Z2232,Z6684,Z2232,Z2232⟩,⟨(R u124 Z3102 124),Z7846,(R u124 Z3102 124),(R u124 Z3102 124)⟩,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5160,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,Z5737,Z1172,Z1172⟩,⟨Z2238,(R Z6724 u44 44),Z2238,Z2238⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z247,(R (R Z5252 u15 15) u79 79),Z247,Z247⟩,⟨Z1400,Z6050,Z1400,Z1400⟩,⟨(R Z2482 u128 128),(R Z6971 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3527⟩,⟨⟨Z512,(R Z5339 u20 20),Z512,Z512⟩,⟨(R u93 Z1534 93),Z6258,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2659 124),(R Z7275 u44 44),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3809⟩,⟨⟨Z970,(R Z5511 u100 100),Z970,Z970⟩,⟨(R u98 Z1968 98),(R Z6488 u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2893,(R Z7605 u44 44),Z2893,Z2893⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5805,Z1254,Z1254⟩,⟨(R u109 Z2315 109),Z6773,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z290,(R (R (R Z5270 u15 15) u79 79) u100 100),Z290,Z290⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R u113 Z2517 113),(R Z7083 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z5374 u20 20) u100 100) u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1594 93),Z6350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2757 u56 56),Z7345,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3874⟩,⟨⟨Z1030,(R Z5551 u103 103),Z1030,Z1030⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6574 u44 44),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2978,(R Z7662 u88 88),Z2978,Z2978⟩,(R Z4694 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z5216 u15 15) u79 79),Z88,Z88⟩,⟨Z1323,Z5962,Z1323,Z1323⟩,⟨(R u45 Z2333 45),Z6835,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩,⟨⟨(R u72 Z386 72),(R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1487 93),(R Z6142 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7146,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3620⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5413 u20 20) u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,⟨Z2780,(R Z7503 u88 88),Z2780,Z2780⟩,Z4186⟩,⟨⟨Z1091,Z5603,Z1091,Z1091⟩,⟨(R (R Z2157 u34 34) u44 44),Z6614,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z3024 u60 60),Z7772,(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R (R Z5067 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5234 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,Z6008,Z1357,Z1357⟩,⟨Z2382,(R Z6867 u44 44),Z2382,Z2382⟩,Z3451⟩,⟨⟨(R u12 Z462 12),(R (R (R Z5309 u15 15) u56 56) u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1503 29),Z6202,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2604 113),Z7210,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩,⟨⟨Z922,Z5463,Z922,Z922⟩,⟨(R u45 Z1873 45),(R Z6452 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,Z7537,Z2828,Z2828⟩,(R Z4310 u20 20)⟩,⟨⟨(R Z1144 u88 88),(R Z5682 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z6660,Z2209,Z2209⟩,⟨(R u124 Z3082 124),Z7804,(R u124 Z3082 124),(R u124 Z3082 124)⟩,(R Z5098 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5172,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,Z5742,Z1193,Z1193⟩,⟨Z2269,(R Z6741 u44 44),Z2269,Z2269⟩,Z3158⟩,⟨⟨Z267,(R (R Z5257 u15 15) u79 79),Z267,Z267⟩,⟨Z1407,Z6058,Z1407,Z1407⟩,⟨(R u49 Z2497 49),(R Z6979 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3540⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5347 u20 20),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1553,Z6263,Z1553,Z1553⟩,⟨Z2667,(R Z7308 u88 88),Z2667,Z2667⟩,Z3823⟩,⟨⟨Z980,(R Z5524 u103 103),Z980,Z980⟩,⟨Z1983,Z6504,Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z7625,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5202 u15 15) u20 20) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R (R Z5824 u56 56) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z300,(R (R (R Z5275 u15 15) u79 79) u100 100),Z300,Z300⟩,⟨(R u124 Z1448 124),Z6106,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2523 49),(R Z7088 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5380 u20 20) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),Z6368,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2764,Z7364,Z2764,Z2764⟩,Z3879⟩,⟨⟨(R Z1037 u88 88),(R Z5564 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u72 Z2072 72),Z6582,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u124 Z2985 124),(R (R Z7671 u44 44) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4718 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5221 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,Z5978,Z1329,Z1329⟩,⟨(R u45 Z2337 45),Z6851,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5293 u15 15) u79 79),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1491 93),Z6154,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2576 49),Z7165,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5419,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1788,(R Z6422 u44 44),Z1788,Z1788⟩,⟨Z2784,(R Z7507 u88 88),Z2784,Z2784⟩,(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z1108,(R (R Z5628 u56 56) u103 103),Z1108,Z1108⟩,⟨(R (R Z2162 u34 34) u44 44),Z6622,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u124 Z3030 124),(R Z7778 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R (R Z5072 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,Z6016,Z1368,Z1368⟩,⟨(R u45 Z2394 45),Z6872,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3456⟩,⟨⟨(R u12 Z475 12),(R (R Z5317 u20 20) u100 100),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1507 29),Z6214,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2614 113),Z7239,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨Z930,(R (R Z5469 u56 56) u100 100),Z930,Z930⟩,⟨Z1924,(R Z6462 u88 88),Z1924,Z1924⟩,⟨(R Z2837 u103 103),Z7542,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4318⟩,⟨⟨Z1148,Z5691,Z1148,Z1148⟩,⟨Z2217,Z6668,Z2217,Z2217⟩,⟨(R u124 Z3092 124),(R Z7819 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5179 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1197 u88 88),(R Z5754 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6756,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z271 u8 8),(R (R Z5261 u15 15) u79 79),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1411,Z6070,Z1411,Z1411⟩,⟨(R u113 Z2506 113),(R Z7009 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3550⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5363 u20 20) u100 100),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z6270,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2682 49),(R Z7313 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3849⟩,⟨⟨Z988,Z5535,Z988,Z988⟩,⟨Z1998,Z6514,Z1998,Z1998⟩,⟨Z2942,(R Z7639 u88 88),Z2942,Z2942⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5207 u15 15) u20 20) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R Z5859 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2323 109),(R Z6820 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R Z5279 u15 15) u79 79),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u124 Z1457 124),Z6120,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2531 49),Z7092,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩,⟨⟨(R Z693 u16 16),(R (R Z5395 u20 20) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6378,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2771,Z7390,Z2771,Z2771⟩,Z3892⟩,⟨⟨(R Z1041 u88 88),Z5576,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2110 109),Z6592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7699,Z2989,Z2989⟩,(R (R Z5059 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,Z5986,Z1347,Z1347⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3382⟩,⟨⟨(R u1 Z408 1),(R (R Z5298 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z6172,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2586 49),Z7180,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5427 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6430,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2805,(R Z7515 u44 44),Z2805,Z2805⟩,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1117,(R Z5639 u56 56),Z1117,Z1117⟩,⟨(R u98 Z2176 98),(R Z6634 u44 44),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u124 Z3034 124),Z7785,(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z5077 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5243 u15 15) u56 56) u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1380,Z6024,Z1380,Z1380⟩,⟨(R (R Z2433 u79 79) u103 103),Z6918,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3491⟩,⟨⟨Z495,(R Z5322 u20 20),Z495,Z495⟩,⟨Z1526,Z6224,Z1526,Z1526⟩,⟨Z2626,Z7245,Z2626,Z2626⟩,Z3764⟩,⟨⟨Z934,(R Z5487 u103 103),Z934,Z934⟩,⟨Z1948,(R Z6470 u88 88),Z1948,Z1948⟩,⟨Z2869,(R Z7547 u44 44),Z2869,Z2869⟩,(R Z4330 u100 100)⟩,⟨⟨Z1154,(R (R Z5709 u100 100) u103 103),Z1154,Z1154⟩,⟨Z2225,Z6681,Z2225,Z2225⟩,⟨(R (R u124 Z3099 124) u128 128),Z7835,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5194 u15 15) u20 20) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5792 u56 56) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2308 45),(R Z6767 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3209⟩,⟨⟨(R u72 Z286 72),(R (R Z5266 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u12 Z1416 12),Z6082,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨(R u12 Z573 12),(R Z5368 u20 20),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1581 93),Z6278,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2720 113),(R Z7332 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3857⟩,⟨⟨Z1023,(R Z5542 u100 100),Z1023,Z1023⟩,⟨Z2035,Z6522,Z2035,Z2035⟩,⟨(R Z2970 u60 60),(R Z7654 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5211 u15 15) u79 79),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1315,Z5935,Z1315,Z1315⟩,⟨(R u109 Z2328 109),Z6830,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3320⟩,⟨⟨(R u72 Z380 72),(R (R Z5284 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),Z6134,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2552 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R u80 Z708 80),(R Z5407 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z6394,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨Z2775,(R Z7494 u44 44),Z2775,Z2775⟩,Z4146⟩,⟨⟨(R u93 Z1076 93),Z5592,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),(R Z6604 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z7708,Z2999,Z2999⟩,(R (R (R Z5063 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5229 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,Z6000,Z1353,Z1353⟩,⟨(R u109 Z2362 109),Z6861,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3432⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5303 u15 15) u56 56) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R Z6186 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2590 49),Z7204,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩,⟨⟨(R Z906 u20 20),(R Z5456 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1824,Z6440,Z1824,Z1824⟩,⟨Z2817,(R Z7532 u44 44),Z2817,Z2817⟩,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨Z1138,(R Z5667 u100 100),Z1138,Z1138⟩,⟨(R u98 Z2180 98),(R Z6642 u44 44),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3044,(R Z7799 u44 44),Z3044,Z3044⟩,(R Z5087 u20 20)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z6036,Z1391,Z1391⟩,⟨(R u80 Z2470 80),Z6951,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3501⟩,⟨⟨(R Z507 u76 76),(R (R Z5330 u20 20) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1530 93),Z6244,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7260,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3794⟩,⟨⟨(R Z959 u20 20),(R Z5504 u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1961 98),(R Z6480 u88 88),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R Z2889 u88 88),(R Z7567 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4354 u56 56)⟩,⟨⟨Z1160,Z5724,Z1160,Z1160⟩,⟨Z2233,Z6690,Z2233,Z2233⟩,(R (R u124 Z3103 124) u128 128),Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5161 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1187,Z5738,Z1187,Z1187⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z255,(R (R Z5253 u15 15) u79 79),Z255,Z255⟩,⟨Z1401,Z6052,Z1401,Z1401⟩,⟨(R u49 Z2490 49),(R Z6973 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩,⟨⟨(R u12 Z515 12),(R Z5340 u20 20),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1535 93),Z6260,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2661,Z7284,Z2661,Z2661⟩,Z3811⟩,⟨⟨Z971,Z5512,Z971,Z971⟩,⟨(R u98 Z1969 98),Z6498,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2895 49),(R Z7612 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5199 u15 15) u20 20) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z5806,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z291,(R (R (R Z5271 u15 15) u79 79) u100 100),Z291,Z291⟩,⟨(R u124 Z1443 124),Z6094,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2519 113),Z7084,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩,⟨⟨Z618,(R (R Z5376 u20 20) u100 100),Z618,Z618⟩,⟨Z1606,(R Z6354 u88 88),Z1606,Z1606⟩,⟨(R Z2760 u56 56),(R Z7346 u44 44),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3875⟩,⟨⟨Z1031,Z5552,Z1031,Z1031⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6576 u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2979,(R (R Z7667 u44 44) u88 88),Z2979,Z2979⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5217 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1326,Z5966,Z1326,Z1326⟩,⟨(R u45 Z2334 45),Z6848,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1488 93),Z6146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2557 113),(R Z7152 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5414 u20 20) u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1770,Z6416,Z1770,Z1770⟩,⟨Z2781,(R Z7504 u88 88),Z2781,Z2781⟩,(R (R (R Z4190 u15 15) u20 20) u79 79)⟩,⟨⟨Z1095,(R Z5604 u56 56),Z1095,Z1095⟩,⟨(R (R Z2158 u34 34) u44 44),Z6616,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u124 Z3026 124),Z7774,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z5068 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5235 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,Z6010,Z1358,Z1358⟩,⟨(R u45 Z2383 45),Z6869,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨Z465,(R (R Z5312 u15 15) u79 79),Z465,Z465⟩,⟨(R u29 Z1504 29),Z6204,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2605 113),(R Z7227 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3733⟩,⟨⟨Z923,(R Z5464 u100 100),Z923,Z923⟩,⟨(R u109 Z1905 109),(R Z6457 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R Z7539 u44 44),Z2831,Z2831⟩,Z4313⟩,⟨⟨(R Z1145 u88 88),(R (R Z5683 u56 56) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2211 u44 44),Z6662,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3086 124),Z7806,(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5173,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1194,(R Z5748 u56 56),Z1194,Z1194⟩,⟨(R u124 Z2271 124),(R Z6752 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z268 u8 8),(R (R (R Z5258 u15 15) u79 79) u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1408,Z6060,Z1408,Z1408⟩,⟨(R u49 Z2498 49),Z6987,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3545⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5352 u20 20),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),Z6264,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2669 124),Z7309,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3830⟩,⟨⟨Z984,Z5526,Z984,Z984⟩,⟨Z1984,(R Z6506 u44 44),Z1984,Z1984⟩,⟨(R u113 Z2933 113),(R Z7635 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5203 u15 15) u20 20) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R (R Z5833 u56 56) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z6810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R (R Z5276 u15 15) u79 79) u100 100),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1450,Z6108,Z1450,Z1450⟩,⟨(R u49 Z2524 49),Z7089,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5381 u20 20) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),Z6369,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2768,(R Z7370 u44 44),Z2768,Z2768⟩,Z3880⟩,⟨⟨(R Z1038 u88 88),(R Z5565 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2076 72),Z6586,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u124 Z2986 124),(R Z7680 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4730⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5222 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1330,Z5980,Z1330,Z1330⟩,⟨(R u45 Z2338 45),Z6853,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5294 u15 15) u56 56) u79 79),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1492 93),Z6156,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2577 49),(R Z7176 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5421 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z6424 u44 44),Z1789,Z1789⟩,⟨Z2785,(R Z7509 u88 88),Z2785,Z2785⟩,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z1109,Z5632,Z1109,Z1109⟩,⟨(R u98 Z2164 98),Z6624,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u124 Z3031 124),(R Z7779 u44 44),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z5074 u20 20)⟩⟩,⟨⟨⟨Z141,(R (R Z5240 u15 15) u79 79),Z141,Z141⟩,⟨Z1369,Z6018,Z1369,Z1369⟩,⟨(R u109 Z2409 109),Z6874,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨Z478,(R Z5318 u20 20),Z478,Z478⟩,⟨(R u29 Z1508 29),Z6218,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2615 113),Z7240,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩,⟨⟨Z931,(R Z5477 u56 56),Z931,Z931⟩,⟨Z1940,(R Z6464 u88 88),Z1940,Z1940⟩,⟨(R Z2838 u103 103),Z7543,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4319⟩,⟨⟨Z1149,(R Z5694 u56 56),Z1149,Z1149⟩,⟨Z2220,Z6676,Z2220,Z2220⟩,⟨(R u124 Z3093 124),(R Z7820 u44 44),(R u124 Z3093 124),(R u124 Z3093 124)⟩,Z5121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5188 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5764 u56 56) u100 100) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2298 45),(R Z6757 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z273 u8 8),(R (R Z5262 u15 15) u79 79),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1412,(R Z6074 u44 44),Z1412,Z1412⟩,⟨(R u113 Z2507 113),Z7011,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3551⟩,⟨⟨(R Z564 u79 79),(R (R Z5365 u20 20) u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1566 29),Z6272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2705,Z7314,Z2705,Z2705⟩,Z3850⟩,⟨⟨Z1017,(R Z5538 u56 56),Z1017,Z1017⟩,⟨Z2030,Z6516,Z2030,Z2030⟩,⟨Z2946,(R Z7641 u88 88),Z2946,Z2946⟩,Z4530⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5208 u15 15) u79 79),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1304,Z5862,Z1304,Z1304⟩,⟨(R u109 Z2324 109),(R Z6821 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u72 Z329 72),(R (R Z5280 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1460 u76 76),(R Z6122 u88 88),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2549 113),Z7093,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R Z694 u16 16),(R Z5397 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u98 Z1755 98),Z6382,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2772,Z7490,Z2772,Z2772⟩,Z3923⟩,⟨⟨Z1042,(R Z5582 u56 56),Z1042,Z1042⟩,⟨(R u109 Z2115 109),Z6594,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7701,Z2990,Z2990⟩,(R (R Z5060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5226 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z5994,Z1348,Z1348⟩,⟨(R u109 Z2358 109),Z6858,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3384⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5299 u15 15) u56 56) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z6178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2587 49),(R Z7181 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6432,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2807,Z7516,Z2807,Z2807⟩,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1119,Z5661,Z1119,Z1119⟩,⟨(R u98 Z2177 98),(R Z6636 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u124 Z3035 124),Z7789,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R (R Z5080 u20 20) u103 103)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5245 u15 15) u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨Z2435,(R Z6947 u88 88),Z2435,Z2435⟩,Z3495⟩,⟨⟨Z503,(R (R Z5323 u20 20) u56 56),Z503,Z503⟩,⟨(R u93 Z1527 93),Z6228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2628,Z7257,Z2628,Z2628⟩,Z3765⟩,⟨⟨Z936,(R Z5495 u56 56),Z936,Z936⟩,⟨(R u98 Z1951 98),(R Z6472 u88 88),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2872,(R Z7550 u44 44),Z2872,Z2872⟩,(R Z4338 u103 103)⟩,⟨⟨Z1155,(R Z5717 u103 103),Z1155,Z1155⟩,⟨Z2229,Z6682,Z2229,Z2229⟩,⟨(R (R u124 Z3100 124) u128 128),Z7840,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5195 u15 15) u20 20) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5797,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2312 45),Z6770,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u72 Z287 72),(R (R Z5267 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u12 Z1419 12),Z6086,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2512 113),Z7039,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨(R u12 Z579 12),(R (R Z5369 u20 20) u56 56),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1583 93),Z6280,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2731,(R (R Z7336 u44 44) u88 88),Z2731,Z2731⟩,Z3861⟩,⟨⟨Z1024,(R (R Z5543 u100 100) u103 103),Z1024,Z1024⟩,⟨Z2041,Z6528,Z2041,Z2041⟩,⟨(R u124 Z2973 124),(R Z7655 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4574 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5213 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,Z5954,Z1316,Z1316⟩,⟨(R u45 Z2330 45),Z6831,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),Z6136,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),Z7137,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨(R u80 Z709 80),(R (R Z5408 u20 20) u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6402 u88 88),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨Z2776,Z7495,Z2776,Z2776⟩,Z4162⟩,⟨⟨(R u93 Z1077 93),(R Z5594 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2128 109),Z6606,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,Z7725,Z3018,Z3018⟩,(R (R Z5064 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5230 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,(R Z6002 u44 44),Z1354,Z1354⟩,⟨(R u109 Z2363 109),(R Z6863 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3433⟩,⟨⟨Z455,(R (R Z5305 u15 15) u79 79),Z455,Z455⟩,⟨Z1500,Z6192,Z1500,Z1500⟩,⟨(R u49 Z2591 49),Z7206,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3713⟩,⟨⟨(R Z907 u20 20),Z5459,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1825,Z6442,Z1825,Z1825⟩,⟨Z2818,Z7533,Z2818,Z2818⟩,(R Z4254 u20 20)⟩,⟨⟨Z1140,(R Z5670 u100 100),Z1140,Z1140⟩,⟨(R u98 Z2182 98),(R Z6648 u44 44),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3051,(R Z7800 u44 44),Z3051,Z3051⟩,Z5089⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5249 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u80 Z2474 80),(R Z6952 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3503⟩,⟨⟨(R Z508 u76 76),(R (R Z5332 u20 20) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1531 93),(R Z6246 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7265 u44 44),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3795⟩,⟨⟨(R Z960 u20 20),(R Z5505 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1962 98),(R Z6482 u88 88),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7571 u44 44) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,(R Z4390 u103 103)⟩,⟨⟨Z1165,(R (R Z5728 u56 56) u103 103),Z1165,Z1165⟩,⟨Z2235,Z6692,Z2235,Z2235⟩,(R (R u124 Z3104 124) u128 128),(R (R Z5149 u100 100) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24684 ok24684)
