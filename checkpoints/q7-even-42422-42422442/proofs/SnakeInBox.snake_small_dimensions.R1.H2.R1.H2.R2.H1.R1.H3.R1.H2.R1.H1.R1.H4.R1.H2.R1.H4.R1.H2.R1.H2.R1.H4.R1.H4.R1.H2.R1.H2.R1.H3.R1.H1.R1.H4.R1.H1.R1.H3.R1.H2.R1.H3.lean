import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 140749837549582) (lf 57349)) (node (lf 1044936279962452104) (lf 1144052852273938499) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 1144009971320078382) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 137998641790996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 3506559) (lf 101166075920420) (lf 1006739467)) (node (lf 1369129474381414440) (lf 123155772080156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990867) (lf 1008906378532208694) (lf 1990867) (lf 1990867)) (node (lf 69826975260759) (lf 127553751547942) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1946329107) (lf 819749701120606252) (lf 1044943972181000240) (lf 1946329107)) (node (lf 136901614297269) (lf 136350046027806) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843421) (lf 1117004865827618892) (lf 1843421) (lf 1843421)) (node (lf 114852565098911132447113276) (lf 1130534362313244752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901)) (node (lf 3424531) (lf 891813890416492552) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1335435) (lf 3318163) (lf 828752501322055700) (lf 1335435)) (node (lf 26941055131661) (lf 94568469331996) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 100067638165556) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538450182190) (lf 137998775926806) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9887797112474035109892) (lf 900805692213452828) (lf 140748494602276) (lf 9887797112474035109892)) (node (lf 11363464594523139899412) (lf 94568603549726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 138001997414448) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 1107994372333289542) (lf 5838921751)) (node (lf 1007679) (lf 98967321215016) (lf 1007679) (lf 1007679)) (node (lf 8523604047) (lf 1117010363385823310) (lf 8523604047) (lf 8523604047)) (node (lf 141304358887647) (lf 1130538762238869612) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351843) (lf 1144024267454660680) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 1144008871808450604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3244397) (lf 738672804811276310) (lf 1155205)) (node (lf 846771849111306380) (lf 98966515908636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 140747555692566) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 810737553727979550) (lf 8781587017975575740452) (lf 1171471)) (node (lf 6936804533563976614036) (lf 819741998834958366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967241) (lf 123158187999296) (lf 8120967241) (lf 8120967241)) (node (lf 66528440393833) (lf 108864000450630) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026205551422750854) (lf 918833285130903604) (lf 1153051260267364422) (lf 7896026205551422750854)) (node (lf 2056363) (lf 11274928168) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 138553498501216) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 5534689829625983565832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113757855906) (lf 117653516173379) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 1130534357749841932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506479) (lf 140746883989516) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3342711) (lf 1044917583901753366) (lf 10134560903)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 136351522422836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980582645) (lf 1071946881670430756) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026924173) (lf 774711505823563816) (lf 1044943972181000230) (lf 14026924173)) (node (lf 11437512780695877238806) (lf 9150503881753393463326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827019) (lf 117661166649416) (lf 1827019) (lf 1827019)) (node (lf 9445854497302812360888) (lf 1130517868967493702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164998020038606860) (lf 12215148598) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 783720898397323308) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1130481580922486792) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 7305649318299359805448) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 9371810776238875213870) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1130512367651176462) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 738668407435853838) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3408207) (lf 8781587005880947834894) (lf 90119)) (node (lf 3154485291) (lf 8264852999531353325596) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 9298122879135705120814) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598572) (lf 1130512368053829652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 136350381572163) (lf 1062939679260983332) (lf 9597722763)) (node (lf 3691405331) (lf 136349911810076) (lf 3691405331) (lf 3691405331)) (node (lf 2007251) (lf 117659958689846) (lf 2007251) (lf 2007251)) (node (lf 69826975031351) (lf 130852286480422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312403) (lf 94568939372588) (lf 1071971067906097200) (lf 10537312403)) (node (lf 106115288703145) (lf 6420241649148895789096) (lf 106115288703145) (lf 106115288703145)) (node (lf 2072797) (lf 123158993305676) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 1062977065811017832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581215) (lf 1135012667535679552) (lf 1581215) (lf 1581215)) (node (lf 12953575607) (lf 900814488709169196) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 1071941932593037320) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1071957875511640072) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490145) (lf 101165002178580) (lf 872488965)) (node (lf 26941055082509) (lf 6641611578635998052380) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 7896071253637961613364) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 138001058545686) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13758472331) (lf 963856087936163868) (lf 1062950678135930916) (lf 13758472331)) (node (lf 101716973740197) (lf 783713201815928862) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 7896125303430559924288) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 138004279394352) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 963865983540813870) (lf 1108013064030961768) (lf 100615985488019)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 16912449614) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 1130538762373087342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028272) (lf 9371909854331165917228) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 85221546786828) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 738667307253137420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3342703) (lf 7674584207470803320854) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8264961085922410414108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1008905279020580916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 90170355744804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593097067773902854) (lf 900806791725080606) (lf 1153049058962374692) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 9150404802561591132190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 138551351017536) (lf 778333) (lf 778333)) (node (lf 1693419988264583272) (lf 138004280049768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 172041) (lf 12080930868) (lf 9076861048134287851600) (lf 172041)) (node (lf 4362575925) (lf 9150548923247225389096) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 138555109113976) (lf 827427) (lf 827427)) (node (lf 9482770506747171569856) (lf 7305577260705321746440) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 30239724216359) (lf 138549404860494) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646725) (lf 7379517380278345973806) (lf 1646725) (lf 1646725)) (node (lf 1117020816129425608) (lf 140754333827084) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309873) (lf 8707754992490189996044) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 891813891356016662) (lf 13355901063)) (node (lf 104465350082702) (lf 9150503880653881835548) (lf 104465350082702) (lf 104465350082702)) (node (lf 53331750412361) (lf 9372080995515052818484) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114357) (lf 1130538757407031332) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155209) (lf 900812295390167080) (lf 1108015258624950310) (lf 1155209)) (node (lf 105015777091735) (lf 1116979577060179998) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 123158724870216) (lf 2056403) (lf 2056403)) (node (lf 1153058410180968632) (lf 1130533262130511942) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9297942734051098345516) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 738675560167014408) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 74770012225544) (lf 3211529) (lf 3211529))) (node (node (lf 26940786647049) (lf 1144037461594194016) (lf 26940786647049) (lf 26940786647049)) (node (lf 126457260597382) (lf 9150485876150976970798) (lf 126457260597382) (lf 126457260597382)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 8560027918612425900046) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1153052356020912142) (lf 1106053)) (node (lf 11611234443) (lf 7895963154052764991516) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 9371954891426951331886) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413527748780) (lf 1062934734143586324) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624500363) (lf 783715955829489692) (lf 140748494520356) (lf 13624500363)) (node (lf 12148170899) (lf 9372080982320913285148) (lf 12148170899) (lf 12148170899)) (node (lf 2007189) (lf 9150593966940080570422) (lf 2007189) (lf 2007189)) (node (lf 113038991888536552793096246) (lf 135250333057062) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147990677) (lf 11543085091) (lf 1108015258624950320) (lf 12147990677)) (node (lf 864792845495992488) (lf 8264916056523206393896) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353181) (lf 136353133035596) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 1108013062084804712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075613) (lf 963880277192015907) (lf 15101075613) (lf 15101075613)) (node (lf 12819292335) (lf 9371846803936382615596) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 1107970729612066824) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1153030365385375752) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 140747420860436) (lf 2483134469)) (node (lf 59926403915789) (lf 783712102304301084) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017630382) (lf 1044920335768289302) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13758472325) (lf 1116982328255512604) (lf 8560181053094384680996) (lf 13758472325)) (node (lf 103916265447573) (lf 9150368773764572102686) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 9298077853035035983936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 138004682096688) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 1116988376039227438) (lf 1108019661100728436) (lf 118208171532423)) (node (lf 1564851) (lf 109962437656616) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 9371954913417183887446) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 140754334695542) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413531813) (lf 13690830915) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 138550008840236) (lf 17248559295) (lf 17248559295)) (node (lf 13282196222757368004680) (lf 891797947766325260) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326247) (lf 7674584201973245181964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 82466593619990) (lf 4764803079)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 8265105214304626065460) (lf 52232238784527) (lf 52232238784527)) (node (lf 13724936101522781798452) (lf 891802896575283236) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222795) (lf 1008895937332641822) (lf 114354578391078) (lf 11745222795)) (node (lf 65424633258023) (lf 105563719991326) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 9372081002112122585152) (lf 778267) (lf 778267)) (node (lf 141303956300009) (lf 134152767889524) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 253979) (lf 1135006070465912884) (lf 9076897092324469669996) (lf 253979)) (node (lf 4094074925) (lf 9298167911833444024360) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 16844718107) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 675614714117668872) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125358017413252) (lf 8264961095818015064110) (lf 125358017413252) (lf 125358017413252)) (node (lf 1117020816129196200) (lf 1130493675953225742) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424565) (lf 6051198666989325418510) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152082650513412) (lf 3441021) (lf 140749837615126) (lf 9740205152082650513412)) (node (lf 130854635823246) (lf 10469621788) (lf 130854635823246) (lf 130854635823246)) (node (lf 1513262256791060552) (lf 105565330604086) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 10402267174) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358739894408) (lf 1008898686447255592) (lf 108863999754288) (lf 114358739894408)) (node (lf 855785096552530070) (lf 117658348077086) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224371956932425629850) (lf 136352864600136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 1107994370387132486) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9298023808193998979228) (lf 7527082324569524437036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693605) (lf 85221278351368) (lf 7315693605) (lf 7315693605)) (node (lf 3457291) (lf 1098953083654029320) (lf 3457291) (lf 3457291))) (node (node (lf 10920940892388331913224) (lf 16912449603) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436416071) (lf 112161863598126) (lf 5436416071) (lf 5436416071)) (node (lf 68726792429613) (lf 1130534357884059662) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522881) (lf 9076536752677232869390) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 7674521155976508391444) (lf 1138823)) (node (lf 15771984011) (lf 7379472334386467536924) (lf 15771984011) (lf 15771984011)) (node (lf 5302214667) (lf 9298276001523035996206) (lf 5302214667) (lf 5302214667)) (node (lf 61030076637231) (lf 140754333892628) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 42333143932939) (lf 819740898585133084) (lf 1044925280483147812) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 92369580261406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 138550679928886) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672231) (lf 17181925414) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2080563219) (lf 1144008874291871788) (lf 140753863868464) (lf 2080563219)) (node (lf 1116998273120764072) (lf 783718699374067752) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510338079) (lf 9372062994310682837068) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1130537662727225452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 9371864818334892130348) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 698136016963354636) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 1153049057083326472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 1071957876316946452) (lf 11074084997)) (node (lf 130303739125925) (lf 9297942725255005323292) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 109963242962996) (lf 13758980237) (lf 13758980237)) (node (lf 7852679251) (lf 1130534358420930582) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049477) (lf 1144000075715338268) (lf 9076689887159191650340) (lf 95118293049477)) (node (lf 134702591025301) (lf 810734799580200990) (lf 134702591025301) (lf 134702591025301)) (node (lf 794711) (lf 117660629778496) (lf 794711) (lf 794711)) (node (lf 9150697582724241866934) (lf 138005219033136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963857191810515078) (lf 819754099167117364) (lf 1153035867104346182) (lf 963857191810515078)) (node (lf 1466539) (lf 918826688195428392) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 9298276023513268551766) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 7305541231908302716936) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413499013) (lf 1135019264605519939) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 6715425586424339398702) (lf 17248559289) (lf 17248559289)) (node (lf 13282196222757367775272) (lf 1130531059214909452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391789) (lf 101164465389580) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3211639) (lf 1107967979624382486) (lf 2617434119)) (node (lf 25841409253391) (lf 900805692616146972) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 9371909858729212428340) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 1044925283906158628) (lf 16980549875) (lf 16980549875))) (node (node (lf 96217938911367) (lf 1116979577060089886) (lf 17180262438) (lf 96217938911367)) (node (lf 65424633159703) (lf 9298059819944828796958) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 13422411848) (lf 1810635) (lf 1810635)) (node (lf 141303956283577) (lf 138005219573878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269899) (lf 918834384642531382) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 139649252048936) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 138005219033115) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8781325793804024987656) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 137998239137806) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 675618012652552206) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 9076861016248450646038) (lf 13490004101)) (node (lf 35737416622121) (lf 8265105201110486532124) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206729) (lf 8265060179407863906358) (lf 15101206729) (lf 15101206729)) (node (lf 69827109511271) (lf 108862053597222) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12013707411) (lf 1144006675268616232) (lf 134152767569968) (lf 12013707411)) (node (lf 1107989974287310998) (lf 123155906297886) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510321693) (lf 9372062992111659581512) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 1130531063778312272) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 963875884313002048) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 9150404810258172526636) (lf 4362592287) (lf 4362592287)) (node (lf 1908965) (lf 891797947497889800) (lf 1908965) (lf 1908965)) (node (lf 3293453) (lf 1044909887320358920) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160329) (lf 1135043453861691459) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528713) (lf 963865983540903982) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639757) (lf 1130493676355878932) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227975) (lf 101164599607310) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 7674737325460087685134) (lf 90117)) (node (lf 127555698237576) (lf 6198817663272125448220) (lf 127555698237576) (lf 127555698237576)) (node (lf 7047028745) (lf 8265105211006091182126) (lf 7047028745) (lf 7047028745)) (node (lf 130307497500845) (lf 101165472841748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 3539327) (lf 891802890870767652) (lf 2885787659)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 12214452278) (lf 1728659) (lf 1728659)) (node (lf 69826975260727) (lf 138004279394342) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1946329093) (lf 864785697394393132) (lf 1062958370958917680) (lf 1946329093)) (node (lf 106115288719529) (lf 138549069316126) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305037) (lf 1135019264605536332) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719085) (lf 1130537660848177232) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302685) (lf 1116998271643877440) (lf 1302685) (lf 1302685)) (node (lf 4228243487) (lf 9298023798844391161900) (lf 4228243487) (lf 4228243487)) (node (lf 2007269) (lf 1130531058946473992) (lf 2007269) (lf 2007269)) (node (lf 3408153) (lf 936849886690279432) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3375457) (lf 7305649324896429572116) (lf 1335443)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656552321162) (lf 9150404814656219037748) (lf 128656552321162) (lf 128656552321162)) (node (lf 13503516619794991923246) (lf 85222217875478) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121270128132100) (lf 918823944650850332) (lf 891813892295540772) (lf 9887797121270128132100)) (node (lf 11363716799950764785700) (lf 6641611579735509680158) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038389123694614) (lf 109964048269376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 114359611818032) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327059) (lf 864786796906020910) (lf 140750777417798) (lf 30238650327059)) (node (lf 417835) (lf 7896026211044618059816) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 1144031961552699470) (lf 6375989279) (lf 6375989279)) (node (lf 141304358887615) (lf 140754334613612) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 1144024264971190339) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 117659287601196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 1130493675819008012) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 6051207673089068548108) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 738672805482364950) (lf 11074183301)) (node (lf 1062952877763674276) (lf 9150395794262824747036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611405) (lf 112162266251316) (lf 15906611405) (lf 15906611405)) (node (lf 9224480056519836713138) (lf 140754333909014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 819744752982736926) (lf 9002947946860493013028) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 7896026205547059920926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794697) (lf 9150593972437638709312) (lf 794697) (lf 794697)) (node (lf 8121147509) (lf 138001998348358) (lf 8121147509) (lf 8121147509))) (node (node (lf 1543675913) (lf 963869287243235380) (lf 1153052359779008582) (lf 1543675913)) (node (lf 2056347) (lf 1134999473396236328) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 139653010145376) (lf 876645) (lf 876645)) (node (lf 141303956119745) (lf 666607514191822856) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8412490009117514285188) (lf 123156241842254) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679561) (lf 9150395804158429397038) (lf 1679561) (lf 1679561)) (node (lf 136904835899561) (lf 1098963530625744908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 1062950676525318156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 1071939182068629526) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 9371846795140289593372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 138550545711156) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 1130534359360454692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171593) (lf 783718705078321192) (lf 1044949469739221030) (lf 1171593)) (node (lf 11437512784544503480342) (lf 9371864810638310735902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 9150548940839411433544) (lf 2056415) (lf 2056415)) (node (lf 1153058410315284664) (lf 1044943975603830854) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312397) (lf 12214362166) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 7895990184446622285868) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 698139315229851656) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 7674584199774221926408) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 15033172035) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007083520135) (lf 900815588220796974) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 936833944174329870) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 828752500919402510) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 9076734911060837531662) (lf 548871)) (node (lf 7181033515) (lf 86871887822876) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 9371909855430677545006) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 936833944576983060) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 734173611149213724) (lf 1071946878649942052) (lf 13624254603)) (node (lf 7717969971) (lf 138548935098396) (lf 7717969971) (lf 7717969971)) (node (lf 1728661) (lf 9150548930943806783542) (lf 1728661) (lf 1728661)) (node (lf 65427854778423) (lf 138004682096678) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12147925139) (lf 963864889196724268) (lf 1098992666072973360) (lf 12147925139)) (node (lf 136902151184565) (lf 7379472340983537303592) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810589) (lf 9150593979034708475980) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 1130533264412213352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843359) (lf 1144019869408149568) (lf 1843359) (lf 1843359)) (node (lf 12953575599) (lf 7896107278036934131756) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1130534357481406472) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 140749837500424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 101165002260500) (lf 1409359877)) (node (lf 59926672416805) (lf 6715398554930970476572) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802504266) (lf 105565196386356) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1144045712696983726) (lf 891797948437413910) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835723) (lf 1008895937198424092) (lf 1107986674409717796) (lf 112711552835723)) (node (lf 101716973740181) (lf 7895990176750040891422) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 8265060184905422045248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 129752774836272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 140753059119208) (lf 118208171532435)) (node (lf 1548459) (lf 900812289685913640) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 17046683726) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 140754334629998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078338053) (lf 1008918477656555596) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011888) (lf 123156845821996) (lf 175926223011888) (lf 175926223011888)) (node (lf 1108016365787996358) (lf 137998104920076) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3227943) (lf 738667307924226060) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 8560027923010472411158) (lf 1006706695)) (node (lf 1062952877763625100) (lf 100066027552796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806795) (lf 12080234548) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329300533) (lf 137999715532836) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9961593105863866925062) (lf 89620801503262) (lf 9076861023945032040484) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 9371765731446508404766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 139650862661696) (lf 761931) (lf 761931)) (node (lf 141303956300021) (lf 129754721378412) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 153933104447496) (lf 12080144436) (lf 1153052360450097232) (lf 153933104447496)) (node (lf 4362575917) (lf 9298122875837170237480) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 139654620758136) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 7674512142180183867400) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 30239321546759) (lf 138546787237955) (lf 30239321546759) (lf 30239321546759)) (node (lf 1876173) (lf 7527091332868290822190) (lf 1876173) (lf 1876173)) (node (lf 1117020816129425576) (lf 698140415144149006) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 8560226075896518934540) (lf 3309875) (lf 3309875)))) (node (node (node (lf 891795199122014343) (lf 3375485) (lf 936849887629803542) (lf 891795199122014343)) (node (lf 130854635823274) (lf 9298077833243826683932) (lf 130854635823274) (lf 130854635823274)) (node (lf 53331750395977) (lf 7527136373262611120182) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 140748494503963) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026907785) (lf 900812289283219496) (lf 140753326932006) (lf 14026907785)) (node (lf 135802505339063) (lf 1134993975838097438) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 9150593976835685220424) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 1071965573368102982) (lf 2056315) (lf 2056315))) (node (node (lf 10551816850382935736334) (lf 1144014371850010678) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 9371729710346070769708) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 1130493675550572552) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 101164196872200) (lf 3227913) (lf 3227913))) (node (node (lf 57727649128485) (lf 16644333688) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575462789254) (lf 9371846805035894243374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68726792478797) (lf 1062934733740933134) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 8707601871202370748430) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 675621310516346900) (lf 1138821)) (node (lf 15772000427) (lf 8264898035527627112476) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 136351119769646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1130533258775068692) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 101166076002340) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 134155184259220) (lf 9298167919530025418806) (lf 134155184259220) (lf 134155184259220)) (node (lf 140204444672243) (lf 138005219033126) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147925125) (lf 11544059948) (lf 140753326932016) (lf 12147925125)) (node (lf 1116998273120780468) (lf 94569274638376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 138552156323916) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1130538761970434152) (lf 2089087) (lf 2089087))) (node (node (lf 1843393) (lf 963880282359513160) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 918828887218683948) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 1130538755527983112) (lf 7986864231) (lf 7986864231)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 891813891221798932) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 7895990175650529263644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153036) (lf 900818886755680308) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1144045712696983726) (lf 1130531059885998102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11611119757) (lf 1116978477548462108) (lf 8707755005684329529380) (lf 11611119757)) (node (lf 134702859493557) (lf 9297942726354516951070) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 963875879145553984) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363734) (lf 134150821412912) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782210711) (lf 1135002774548742190) (lf 140753864425588) (lf 118209782210711)) (node (lf 1564843) (lf 9150485872852442087464) (lf 1564843) (lf 1564843)) (node (lf 6510338129) (lf 136353804124246) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002337) (lf 5460866824533992112136) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 95119098552453) (lf 1117004868713644108) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559225) (lf 139649520484396) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757368004648) (lf 936833944040112140) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457321) (lf 9002749775282748817420) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 101165136396310) (lf 1543626759)) (node (lf 26941189316623) (lf 105563585773596) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 117659824472116) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028083) (lf 1130512369127571492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671480967) (lf 10940039198) (lf 127550328537126) (lf 10671480967)) (node (lf 65424633258007) (lf 9150449838557864919070) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 8265060189303468556360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956299961) (lf 138005085356148) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 1153056760375722092) (lf 1286299)) (node (lf 4094074909) (lf 9371954888128416448552) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 129752774959212) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 828744803935240200) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952419553314) (lf 1117010366271782998) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 100067235512366) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 85221680922638) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359031) (lf 828743704826249230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520455) (lf 3473789) (lf 8560181045397803286550) (lf 11342520455)) (node (lf 1071961176664260750) (lf 1116978477548552220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085556937) (lf 900819986267308086) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618513076) (lf 16844718118) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 11275624488) (lf 127555697705008) (lf 1204243)) (node (lf 1107989974287311026) (lf 9150548917749667250206) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810525) (lf 138551887888456) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 140750777180230) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 918839882200670272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 137997836484616) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 101164196954120) (lf 3178765) (lf 3178765))) (node (node (lf 101716168319113) (lf 17046986878) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 9150503890549486485550) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 140754333843470) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1153011674090078222) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8781325800401094754324) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 9372062977818008420398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 738675561106538518) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217674757) (lf 864780749122306076) (lf 1071946878650023972) (lf 42334217674757)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 139650191573046) (lf 5839052823) (lf 5839052823)) (node (lf 140204444672215) (lf 12349300784) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 2080563207) (lf 1144008871808360492) (lf 140753998102576) (lf 2080563207)) (node (lf 516157) (lf 7895990182247599030312) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 9372081008709192351820) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544365527102) (lf 1108015258624950299) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 1117002669690388552) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 963864884029276204) (lf 17114325151) (lf 17114325151)) (node (lf 7986798631) (lf 698139315498287116) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 9076861008551869251592) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122437) (lf 3228009) (lf 140749837598740) (lf 1122437)) (node (lf 130303739125901) (lf 9371729701549977747484) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 9150485879449511854132) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 1107970730551590934) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552835717) (lf 756694358199435294) (lf 1153030367264423972) (lf 112711552835717)) (node (lf 103915996881045) (lf 8264952079822667284510) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120885321) (lf 9150548936441364922432) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957162926262) (lf 17180262427) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 963870386419851410) (lf 864790095440904244) (lf 8781695123058330501190) (lf 963870386419851410)) (node (lf 1466523) (lf 8265060171711282511912) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 9372062999808240975958) (lf 15101305041) (lf 15101305041)) (node (lf 141304358772929) (lf 639585916427550728) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229502117) (lf 1144026466477916236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7527082325669036064814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196222757233557544) (lf 1062934733606715404) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3457325) (lf 891789696731316236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 140747554996246) (lf 4764917767)) (node (lf 61026049810471) (lf 7896107269240841109532) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 123157382692916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576181) (lf 1130531060825522212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206178758790) (lf 1134996726899245086) (lf 127555697704998) (lf 783713206178758790)) (node (lf 11437260579116744491030) (lf 9371846796239801221150) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056413) (lf 1117002666804363336) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 17181376667) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 963870386754863158) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9372080988917983051816) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 17181925403) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1153003977105915912) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 101165472792590) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 828744804337893390) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490266249) (lf 3383707) (lf 1153051257046138902) (lf 13490266249)) (node (lf 35737416605737) (lf 117658213859356) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 138001997414438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12013723795) (lf 783720896249823267) (lf 135252279214128) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9150593953745941037086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347516) (lf 1062963871671484496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 963875879145463872) (lf 12819095695) (lf 12819095695)) (node (lf 8523358271) (lf 9371765739143089799212) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 1071931485487235080) (lf 3162383) (lf 3162383))) (node (node (lf 101166412497032) (lf 1144050655733727352) (lf 101166412497032) (lf 101166412497032)) (node (lf 57729259986953) (lf 1008901980485697582) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 137998641709076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260743) (lf 936826793187737614) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 8560181040999756775438) (lf 286725)) (node (lf 1044936279962452104) (lf 6420178592157042720796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027399367) (lf 117659421818926) (lf 14027399367) (lf 14027399367)) (node (lf 139104127393965) (lf 101165002874900) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5033271307) (lf 100066497421366) (lf 936838887815561252) (lf 5033271307)) (node (lf 3691421747) (lf 9298167905236374257692) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1135007169977630774) (lf 16309215443) (lf 16309215443)) (node (lf 65428660084791) (lf 129752774836262) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3557007381) (lf 900814494413422636) (lf 1044949469739221040) (lf 3557007381)) (node (lf 136902151184567) (lf 139648580960286) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 1144026463994495052) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 1130538760359821392) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12953313437) (lf 1116998268757762112) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 1062934733338279944) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 1044936277747367944) (lf 3424537) (lf 3424537)))) (node (node (node (lf 729663413244969092) (lf 3408225) (lf 7674584206371291693076) (lf 729663413244969092)) (node (lf 59926403964941) (lf 9297933718055750565916) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 9371765743541136310324) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 137998776008726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537246859) (lf 85767142006812) (lf 936849888569327652) (lf 10537246859)) (node (lf 11363716799950764785684) (lf 7379481342685233922078) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118211661586583) (lf 9371846814931498893376) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 138002668585008) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984211) (lf 95668451000366) (lf 140751448506448) (lf 47832446984211)) (node (lf 94905178124558540946620442) (lf 100066832859176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 15033172046) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388959) (lf 1130537662861443182) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1466531) (lf 112155421147171) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 9150548925446248644652) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 85221546704908) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 828744804203675660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3285391) (lf 828752501456273430) (lf 1220741)) (node (lf 1062944631225090188) (lf 9371756723147742019612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738445) (lf 9298077846437966217268) (lf 14832738445) (lf 14832738445)) (node (lf 2007157) (lf 90170355662884) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 864780749256523806) (lf 9076734923155465437220) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 8264961087021922041886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 991329) (lf 9298167925027583557696) (lf 991329) (lf 991329)) (node (lf 8121147497) (lf 114361558589520) (lf 8121147497) (lf 8121147497))) (node (node (lf 188437) (lf 963869282075697204) (lf 8781695128555888640080) (lf 188437)) (node (lf 9224227824150015983770) (lf 8265105207707556298792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 9372063005305799114848) (lf 942181) (lf 942181)) (node (lf 1157564759124410592) (lf 666607514862911496) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526037914533249156) (lf 1335374) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963845) (lf 9297969756748374245422) (lf 13758963845) (lf 13758963845)) (node (lf 128108474212521) (lf 1130537656284774412) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211569) (lf 140749837533196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1107967979624464406) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 918820091125661724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 139650057355316) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114405) (lf 1098968479434702884) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026924169) (lf 810740302842593320) (lf 1071971067906097190) (lf 14026924169)) (node (lf 101717107957911) (lf 963857187447881758) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826971) (lf 9298122893429356281928) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 1130531063107223622) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861589) (lf 1116992774085738550) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 1089999768121016482) (lf 698140414741495816) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3547567) (lf 9002749773083725561864) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 1117015863829921888) (lf 57727649128487) (lf 57727649128487)) (node (lf 126458200129735) (lf 7896107279136445759534) (lf 126458200129735) (lf 126458200129735)) (node (lf 15772246187) (lf 1130517865209397262) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 9076861011850404134926) (lf 548875)) (node (lf 90068884478223274941366282) (lf 6420223628153316507676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077641) (lf 123156980039726) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930401964) (lf 1044920335634071572) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11476787339) (lf 756694358065217564) (lf 1098968476816818212) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 139648446742556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007261) (lf 9298122883533751631926) (lf 2007261) (lf 2007261)) (node (lf 113039213253971786519593046) (lf 134150821412902) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 99516339626117) (lf 963864884029186092) (lf 1099005860212703280) (lf 99516339626117)) (node (lf 136901614280873) (lf 774711500119310376) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980353229) (lf 9298167931624653324364) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 1071984265065775208) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581213) (lf 1144019866924638272) (lf 1581213) (lf 1581213)) (node (lf 12953575583) (lf 109962706092076) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1098963530357309448) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 7674737322161552801800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 1044916484390125588) (lf 2483101701)) (node (lf 33538393350157) (lf 7379481341585722294300) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052440094493458444) (lf 9298023803242437673012) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407344877742) (lf 936833944711200790) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537246853) (lf 10940022812) (lf 140749837729828) (lf 10537246853)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 112163071557696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 138004547862576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145171) (lf 11678277678) (lf 1108015263054217324) (lf 118209782145171)) (node (lf 1548443) (lf 7896107275837910876200) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 123159664394326) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 1130538762775740532) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 13690830883) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 9150593961442522431532) (lf 12953575609) (lf 12953575609)) (node (lf 1908841) (lf 101165472776204) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 828752500785184780) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3178869) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 1116991671688085556) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250681444) (lf 101166076878884) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9961593105864873598982) (lf 86866653634590) (lf 1153051257985663012) (lf 9961593105864873598982)) (node (lf 1499191) (lf 864777995108745246) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 9298276011418640646208) (lf 1007709) (lf 1007709)) (node (lf 136905775554793) (lf 138004548485228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 1116991674574110772) (lf 9076861061328427384936) (lf 1269787)) (node (lf 4362575901) (lf 9371909852132142661672) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 139654889193596) (lf 942147) (lf 942147)) (node (lf 1157564758855778496) (lf 8781316786604770230280) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 30239724199943) (lf 139646433083459) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679493) (lf 819750794927980590) (lf 1679493) (lf 1679493)) (node (lf 1049465172316979368) (lf 1130485979371716622) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375413) (lf 8707800028486463782924) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1044936278686892054) (lf 1122313)) (node (lf 130853629149326) (lf 9371864809538799108124) (lf 130853629149326) (lf 130853629149326)) (node (lf 1513254010252525640) (lf 7896071254737473241142) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104664461493) (lf 140748495478820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712269) (lf 918826693899681832) (lf 140753461166118) (lf 1712269)) (node (lf 135802102669463) (lf 1144001175227056158) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 9298167929425630068808) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1130534361642156102) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 1144014369366499382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 7084360466799689891884) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 85221278269448) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 891787497707978760) (lf 3293449) (lf 3293449))) (node (node (lf 57727112224777) (lf 16643981379) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200121478) (lf 918829986730311726) (lf 126458200121478) (lf 126458200121478)) (node (lf 68726792478765) (lf 1130533258372415502) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473729) (lf 8781388847497343172622) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 675621311187435540) (lf 1204357)) (node (lf 11745452171) (lf 9371702679952213475356) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1071941933398343700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 810733699330375708) (lf 891802890870849572) (lf 1155085)) (node (lf 12282388627) (lf 7379454321087469649950) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 17180180507) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 810733704834072708) (lf 1116987276527599660) (lf 140753461166128) (lf 810733704834072708)) (node (lf 1116994424628740264) (lf 7379481348182792060968) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510338127) (lf 139651667968076) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902529118) (lf 140754334580840) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123158188507292) (lf 963880277192015939) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325175) (lf 112161729380396) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 140747891343368) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 8781587002582412951560) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 936849887495585812) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 8264925057125391384604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285802504204) (lf 7896107282434980642868) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1990771) (lf 1062934734277804054) (lf 1990771) (lf 1990771))) (node (node (lf 13758603405) (lf 1134996726765027356) (lf 8781541981979301953572) (lf 13758603405)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 12885540928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363702) (lf 138005084799024) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 8560226107782356140102) (lf 118209782145159)) (node (lf 1564827) (lf 9298059825442386935848) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 138552827412566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 5534653800828964536328) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125905692598437) (lf 1117004865827602499) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 9372062976718496792620) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282128667113555558440) (lf 1130517865075179532) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260715) (lf 1153011673955860492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 891795194289373206) (lf 2617368583)) (node (lf 61026184060967) (lf 9298023790048298139676) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 9150548929844295155764) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 936838892849070116) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 10603749406) (lf 134148203610150) (lf 11745222791)) (node (lf 34638307581975) (lf 7896107270340352737310) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 112163608428616) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 135252279214107) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302683) (lf 1144013269854871604) (lf 9076897093423981297774) (lf 1302683)) (node (lf 8389107765) (lf 136350717116456) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 138004682096667) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 7305586267904576503816) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 1117010363385823299) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 9297978763947629002798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 137998239055886) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 6051207674188580175886) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490004103) (lf 3506557) (lf 1153030366324899862) (lf 13490004103)) (node (lf 26941189365801) (lf 1134992876326469660) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432137) (lf 109963377180726) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 12349300774) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 1116985077504344104) (lf 129754720993328) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 9298122870339612098590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 139651399532616) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 140754334302278) (lf 2056435) (lf 2056435))) (node (node (lf 10671546511) (lf 105558351282211) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 101165472743432) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 891787497708060680) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160357) (lf 17046683715) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 9298077843139431333934) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590604) (lf 698140415546802196) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 936826793187655694) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 738671705299648532) (lf 1335431)) (node (lf 1417261) (lf 774704903049543708) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9372080992216517935150) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 1130493676490096662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 864776894858919964) (lf 1098968476816900132) (lf 42334217805837)) (node (lf 64324987412517) (lf 774706002561171486) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667543) (lf 9298276005921082507318) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672183) (lf 16845832240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3691241495) (lf 810743593928343587) (lf 936857586492899398) (lf 3691241495)) (node (lf 516147) (lf 8264925063722461151272) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1008923970718318670) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1108015261108060268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 352291) (lf 1135017068199903304) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 11543363628) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6912794663) (lf 1130484879725854732) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1153051256106614792) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 130304812884133) (lf 7527082315773431414812) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513101) (lf 9298059832039456702516) (lf 15906513101) (lf 15906513101)) (node (lf 7986896979) (lf 140747554906134) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552966797) (lf 774708756708950046) (lf 8560226089090658467876) (lf 112711552966797)) (node (lf 134702859460773) (lf 98966650126366) (lf 134702859460773) (lf 134702859460773)) (node (lf 712777) (lf 9298122889031309770816) (lf 712777) (lf 712777)) (node (lf 9372058511608756486326) (lf 17181138992) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 900818892459933748) (lf 1153049061244076102) (lf 963870385950048390)) (node (lf 2056371) (lf 112161460944936) (lf 2056371) (lf 2056371)) (node (lf 17248821457) (lf 9372081014206750490710) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751841) (lf 8781289765007005958152) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229436549) (lf 1144026463994478659) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 7896017207143898185774) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 1130533258238197772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359023) (lf 936825693676109836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 101165136478230) (lf 4765048839)) (node (lf 61026049810447) (lf 8265042150715703230492) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 9150593965840568942644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 1062939682415673380) (lf 16443662517) (lf 16443662517))) (node (node (lf 9597722761) (lf 1144003926154002462) (lf 135252279214118) (lf 9597722761)) (node (lf 11437512784544503578662) (lf 8265060166213724373022) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810587) (lf 1135017065582280776) (lf 1810587) (lf 1810587)) (node (lf 141303956185273) (lf 17181925560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478020865789331144716) (lf 963870381587324982) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 6715398563727063498796) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 698134917183275016) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 738665108900970504) (lf 3326211) (lf 3326211))) (node (node (lf 26940786663461) (lf 1144031961552699459) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 8265006131814288850990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 138001058480142) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 8781325797102559870990) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 1153055655092715542) (lf 900812293645844612)) (node (lf 1369121227842879528) (lf 9150548916650155622428) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12470512451469747699730) (lf 9298077847537477845046) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69827109511223) (lf 114359611818022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 17181376560) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 9298167906335885885470) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 1008918473160114252) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 1130533262801600592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122606218043535) (lf 1008911880586788928) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 864785691690139692) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 936833943771676680) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 1098953083654111240) (lf 3211535) (lf 3211535))) (node (node (lf 127555698237604) (lf 1144050653250650179) (lf 127555698237604) (lf 127555698237604)) (node (lf 7047094345) (lf 11677581358) (lf 7047094345) (lf 7047094345)) (node (lf 130307900154029) (lf 85222083657748) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293511) (lf 1062927584633159694) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 8560226076996030562318) (lf 548869)) (node (lf 1400875) (lf 711654508266242076) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9150548926545760272430) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413930598604) (lf 138001058529300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 80396297311661228071944203) (lf 109962102112323) (lf 1044925280483065892) (lf 80396297311661228071944203)) (node (lf 7717953587) (lf 9371954881531346681884) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 8265105215404137693238) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 138004547862566) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99516339626131) (lf 918828892922937388) (lf 1062963868517138480) (lf 99516339626131)) (node (lf 136901614297257) (lf 9298275992726942973982) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810637) (lf 117661435084876) (lf 1810637) (lf 1810637)) (node (lf 141304224653533) (lf 140754334384208) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100797085) (lf 1135012670153392192) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 7527172396562072010796) (lf 8523341855) (lf 8523341855)) (node (lf 1876133) (lf 1130533257969762312) (lf 1876133) (lf 1876133)) (node (lf 3375389) (lf 1062950676256882696) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3473761) (lf 81367081992212) (lf 1089541)) (node (lf 33538393350181) (lf 9371720694350722990108) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710733) (lf 7527136372163099492404) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 101165472858134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 963859940924637212) (lf 1044936279626416164) (lf 11610988683)) (node (lf 11363716799950764670996) (lf 7527055295275178770462) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 122609976533143) (lf 918839882334961728) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 127553751547952) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 963865988708352046) (lf 1099005864776204392) (lf 47832447049751)) (node (lf 1564861) (lf 7896071247040891846696) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 16643981390) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 1108016360619688046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 963882481382768716) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 9298122878036193493036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 137998104838156) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 8707538819708075819020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3309935) (lf 7305649325995941199894) (lf 1351813)) (node (lf 1062952877763674252) (lf 819740899323330588) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480269) (lf 9371864822732938641460) (lf 15906480269) (lf 15906480269)) (node (lf 68727597867123) (lf 137999715450916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9961448981879698046982) (lf 900809546275553310) (lf 1153035864822644772) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991305) (lf 136352327729216) (lf 991305) (lf 991305)) (node (lf 8121131113) (lf 138002669437008) (lf 8121131113) (lf 8121131113))) (node (node (lf 188425) (lf 1008905283517022260) (lf 9003056057440805912656) (lf 188425)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 9372081019704308629600) (lf 827459) (lf 827459)) (node (lf 1157564759124410560) (lf 828743704423596040) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8412526040113556504708) (lf 639043) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1876169) (lf 9371756733043346669614) (lf 1876169) (lf 1876169)) (node (lf 136904835670185) (lf 1107970729880502284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244337) (lf 8560181039900245147660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 140747555078166) (lf 13355835527)) (node (lf 131403384971407) (lf 112160655638556) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 9372062981116543303732) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205941) (lf 1107975678689460260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1712271) (lf 819747502097350696) (lf 140753058463782) (lf 1712271)) (node (lf 135802102669491) (lf 10603839518) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728715) (lf 9371909869724328706120) (lf 1728715) (lf 1728715)) (node (lf 1153058410315186360) (lf 1062958374113345606) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414155484147122316) (lf 1135007172595253302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 95669054717996) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1153011673687425032) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661167575174) (lf 109962840309806) (lf 117661167575174) (lf 117661167575174)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 7674584203072756809742) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1153051256509267982) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 756690504540028956) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 9150593962542034059310) (lf 14027399305) (lf 14027399305)) (node (lf 9298226494919463764140) (lf 1130531059751780372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 1107975676205776932) (lf 13624270987)) (node (lf 12282405043) (lf 9372062967922403770396) (lf 12282405043) (lf 12282405043)) (node (lf 1810581) (lf 123157516910646) (lf 1810581) (lf 1810581)) (node (lf 113039213253971786519593014) (lf 138005084799014) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10537312389) (lf 1008900885470511148) (lf 140753058463792) (lf 10537312389)) (node (lf 136902151184553) (lf 7895981175048344272936) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832738461) (lf 9371954907919625748556) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 1130534363923857512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843357) (lf 918844280247222339) (lf 1843357) (lf 1843357)) (node (lf 17114341567) (lf 9298059827641410191404) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8560181037701221892104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1098959680723877908) (lf 1409392645)) (node (lf 59926672416781) (lf 7527055294175667142684) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386380) (lf 9371810779537410097204) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139654017663150) (lf 1130517865746268182) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11610988677) (lf 10469531676) (lf 7674737337554715590692) (lf 11610988677)) (node (lf 103916265447589) (lf 95668115193886) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 9150503900445091135552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 130852286480432) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 11677491246) (lf 140753327554668) (lf 100615985488007)) (node (lf 2056381) (lf 8265042157312772997160) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 9150593984532266614870) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 140753864188020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 13691543628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 136350985551916) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500509225) (lf 138001058463756) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 7305649320498383061004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 1153011674626949142) (lf 2617319431)) (node (lf 26941189349415) (lf 7896071240443822080028) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 1135006070466002996) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724918087124272316468) (lf 138001058660388) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10671480971) (lf 963857187447791646) (lf 12348424230) (lf 10671480971)) (node (lf 30239992635415) (lf 7896071241543333707806) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 9372062987713613070400) (lf 1007711) (lf 1007711)) (node (lf 136905775554745) (lf 138004682702958) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 237595) (lf 1135006073083625524) (lf 9076870070726705397868) (lf 237595)) (node (lf 8389140541) (lf 123156577386536) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 9372081032898448162936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 675614713446580232) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 56628540203047) (lf 14362632278) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609349) (lf 7896026214343152943150) (lf 15369609349) (lf 15369609349)) (node (lf 9150634525732254580904) (lf 738675560569667598) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391797) (lf 9076861010750892507148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899282953) (lf 3416479) (lf 1107986673470193686) (lf 4899282953)) (node (lf 1071961176664260750) (lf 1008892084881047580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076936) (lf 8265006136212335362102) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 140754334023716) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712265) (lf 963862690173468712) (lf 1108019656671526950) (lf 1712265)) (node (lf 135802505322647) (lf 8265105202209998159902) (lf 135802505322647) (lf 135802505322647)) (node (lf 1663131) (lf 9371954905720602493000) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1130537660177088582) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 7379508371979579588652) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 137997836402696) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1071931485487153160) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128457) (lf 16912769148) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 1071941932995690510) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506497) (lf 9002749776382260445198) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 828744804740546580) (lf 1335429)) (node (lf 15772016811) (lf 6420241642551826022428) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 139649654702126) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324271) (lf 1130534358286712852) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957888523) (lf 819744752848519196) (lf 936838887815643172) (lf 24740957888523)) (node (lf 16308953267) (lf 7527028273677414498334) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 136351656640566) (lf 5839151175) (lf 5839151175)) (node (lf 136905775538359) (lf 17181138982) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1108019656671526960) (lf 1237015)) (node (lf 1116998273120780456) (lf 7527055300772736909352) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8523620447) (lf 9298276018015710412876) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 1130534364192292972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 13423108168) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9298077842039919706156) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 140754333794312) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 1153035862943596552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 1044936278552674324) (lf 10000343173)) (node (lf 95119232770189) (lf 95667980976156) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 8265042163909842763828) (lf 15906480331) (lf 15906480331)) (node (lf 7986913395) (lf 1071941933532561430) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758734477) (lf 1144003926019784732) (lf 9002902910864219226148) (lf 13758734477)) (node (lf 134702591025317) (lf 7527082316872943042590) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 1144019866924728384) (lf 6510272585) (lf 6510272585)) (node (lf 9372063017957968232630) (lf 135250333057072) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 819742003734659206) (lf 1144009971319988270) (lf 8781587036667273412678) (lf 819742003734659206)) (node (lf 2056383) (lf 9371846801737359360040) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 139652339056726) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969569) (lf 630578717843881992) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229469349) (lf 1135019267223158860) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 9372080991117006307372) (lf 17248559293) (lf 17248559293)) (node (lf 108807751456828358694338600) (lf 1044920335097200652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 76969035481100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3162487) (lf 1071939182068547606) (lf 4764852231)) (node (lf 61026184060943) (lf 9371810766343270563868) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 9298122882434240004148) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641320629) (lf 1130517866685792292) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745353871) (lf 1116982328389730334) (lf 135247849455654) (lf 11745353871)) (node (lf 65425170161703) (lf 109961766567966) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810643) (lf 963880277192065096) (lf 1810643) (lf 1810643)) (node (lf 141303956283625) (lf 135252279517302) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269907) (lf 864791194952532022) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 138549740404776) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 138005084799003) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7674521149379438624776) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 1135024764781297750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 9371765740242601426990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 85221681004558) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 675618011981463566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3539325) (lf 8781587010278994346006) (lf 11342520453)) (node (lf 35737416622125) (lf 1144000075715428380) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206733) (lf 918834384776822838) (lf 15101206733) (lf 15101206733)) (node (lf 66528440377399) (lf 16845832230) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 130854232637488) (lf 10134659219)) (node (lf 1107986675685277846) (lf 9371909846634584522782) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389402717) (lf 9298276015816687157320) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 1044949473161969744) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 105564055650368) (lf 12819095703) (lf 12819095703)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 138001058430984) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 936823494652854280) (lf 3244301) (lf 3244301))) (node (node (lf 128104447385737) (lf 1135043456478969976) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028807) (lf 9371864819434403758126) (lf 7047028807) (lf 7047028807)) (node (lf 13429720636300764741676) (lf 738675560972320788) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3211591) (lf 140747018125326) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 738671705970737172) (lf 1204363)) (node (lf 26941055131685) (lf 8264916049926136627228) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 69826438094895) (lf 85222217793558) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887652997285959254020) (lf 900809546141335580) (lf 1107975676205858852) (lf 9887652997285959254020)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 9372062982216054931510) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440087) (lf 108862053597232) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5838725143) (lf 810743601377476654) (lf 1071965575314260038) (lf 5838725143)) (node (lf 516123) (lf 95668786282536) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 14362001486) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 1108015258960576620) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 417827) (lf 1135017065582231619) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1116987273641574444) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 698140415009931276) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 6051171644292049518604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 1153051256911921172) (lf 11074117765)) (node (lf 130303739076749) (lf 810733700068573212) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432077) (lf 918833285265195060) (lf 14027432077) (lf 14027432077)) (node (lf 16577896691) (lf 140747891458070) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980775231620) (lf 783715955963707422) (lf 8707800041680603316260) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 991319) (lf 9371909865326282195008) (lf 991319) (lf 991319)) (node (lf 2039929) (lf 17181925424) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 918833290969448500) (lf 9076861042636729712710) (lf 963870386419851398)) (node (lf 1400987) (lf 9371864816135868874792) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 136354475212896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751809) (lf 9076437670186895654920) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6641602578041397330052) (lf 117658683621454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 1071941932861472780) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 1098955282677366796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 936831191234248726) (lf 9597689991)) (node (lf 34637770711055) (lf 109961632350236) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 9371954894725486215220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 1130533259848810532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171597) (lf 1144001175226966046) (lf 17181376550) (lf 1171597)) (node (lf 11437512784544503578646) (lf 112160789856286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827027) (lf 8265105225299742343240) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284712) (lf 936857584546742342) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164998020038606868) (lf 1008906383028650038) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 698136016694919176) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 828752500516749320) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 15033172003) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 105564793733166) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 891797947900542990) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 738668406764765198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3441023) (lf 90163175014436) (lf 1138699)) (node (lf 1369129474381430824) (lf 9298122869240100470812) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761491) (lf 9371864823832450269238) (lf 1761491) (lf 1761491)) (node (lf 66528440148023) (lf 138002668584998) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 810742501865848876) (lf 936857579513495600) (lf 1220629)) (node (lf 101717107974313) (lf 9371954882630858309662) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369885) (lf 13690847308) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 1071971070926241872) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122608365592727) (lf 12886237248) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 1941733) (lf 1130517864806744072) (lf 1941733) (lf 1941733)) (node (lf 3244303) (lf 140746615554056) (lf 3244303) (lf 3244303))) (node (node (lf 127554691563656) (lf 1144052854756982908) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436416009) (lf 1135002771931119662) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590605) (lf 81372115238932) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342663) (lf 140747018207246) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ab40ea824d0c6a4314342854f0baa186495546358b3a066c0ea824d077a168435c855f0c6a153c30c862d21814ade2d18e571caa01c40a38149004e49fc8249025080e15e41e883eb08fe123c21c84a709e14ad636e90c6a5671e243ca52b1842e0d12957c19b0b360b640eb52ad833616740eb52aba1824aa62cf862ca54f094c0ea46b9877a066c2ce81d707b60b3424a86b8a54b42bc2ce819b00a2431494d87fd10421ebc0eb82cd05b20524824902501ee46e409e8179091612aa951c2ed25394a863fe929303a94a7e079813ca53b051c824529b877a166424c83daa5331b4486352978c6e1a4294ac12107b54a4e41087aea523066c0eb927503aa0b34862824d251f169438f800724994a362b485b6a517169435e80078abe18ca002d217106d00068428069215e16740328fe700060004002800704a649c40ea81690f621f943ff83db092a126409d82ed21894a26015902501ee000c0ed90a505da425c842813702d205d49388fe6a50f09540ea52859fce12ce0ba813a896312c426f84b2a50711fc25752818c7e160c2b2527585b249d293fc02d00523ec293ec59909420f6a93dc8210ed949e6030807c85f316a403183ea85ef0bdc19882f8a4ef15dc36d85cea4eb066c9345273849a18ba938c19b04a60754063926f8f561dfe42d877ea4db00540088136a4d7004409c52698b2201640eb4c2d8c7e1b3c35c42cb80ce0fa2163c2cb06520b1a5bac40d16db15e42e4413f827e30b41ac8b6c827f0d3c1a4834b16e904ee09f801b0275184607b81148c1b18442a9860c8f77212c3dd52678b1e16da932c587038d498e17681fca4c3122c27842eb8c7e160c33942e785d60b9c1a2525f87220bc292ec0f70271496e3f2883ea34b15fc8d241ad833200c411881aca4b30444162474981ee022401246bb8de61bc43a446b78d6e156c35d5257871646ca885d10b24ab1b1c882525391061f8e19287f30fc5494616f924f90fe1f5e43287d6a49b169438f86b4a49712043215249822a124a427c84f0fed491e41c884f90d2213a922c1a304220092915c0512455490e00e8564a48316741ecc3bd07b144c63639130a47f0ef402e83da90a72114429523d851e0d1291dc32d067e090291cc6310ecd48861fa9220a46f01c43d0c7a110d21da291ac83b0f8f216c3e352338b6a48c60ea922f8c6220da913c8670f854886910922700e148b690b880ca4570ef41ec922980e21fd4913c8670ecd489620083f31af5488e10782688c83159437a864109e148861de819b0f4e1fd40eb867f07b5487e2cf85caa43b0c943f3887b0fb1486e1bb83a2a4330ddc1d24863869a0e923afc75f10c5485e43387f4a42b06640d646fb8dda1bea909c2690c59484637683550df5483e2cf85c8a41b1ddc3d147218e421224278520b8cde1c32216c41709ea10b2904c52f07361cb2903c6f30a561abc395520582a20dfc08e816ea40705441c180c502e1475e1bb91d6a40319ac32c8564a3ff0d642f986fea3fb14d41d391fb905220ac3f7470f8de60e3c294873b0e5616941b185050e1e47de2ee91f0886b14a48fb442f885e132c21a51f98de214243308710a3ef1bcc39d91f5871e1cb28f9c50d0e1d47c6378870d0e1e18fc2be85648eaf068401c8585056e07cc0e24755801e1d5c3aa51ef8bc2108a8f4c06923d147b637986930e56137c32151eb8a6a1c6c43c88228f0b21943c251e9895216a41f651e787321cba8f2c58b0b71478e2b681ac891b122424684f0a3c31a442a285b6a3bf0a5c1a251dd8a0e11228edc6690dc9476614782f2a3af0d3c1d351d5803e04e28e9c0f702791cbe379872ea3a306840238024a39f11fc27851cd880e47028e5c20f0481210e43388429bdf37c46f784f0a393471441c51c78b0e011c1e851c590d21e828e1c29b062547062d183e8a36f03e41a2409382b2024a3c9d1b70f2546fe309826e88bb11748dec7610f3146ee2ee862881f703ec09b51b981ee04da8dbc87b104546d60878109004946ce107826e8eef216c3bb51b19a121ccc689480790f6201a420c85b108146be378870e90171e2441247618ec2202a3dcc86f0f7146b64368824902f1d7c40b51ab86be46428d4c7d110ca1e2a394c6f30e51469e32483550df946962ee8608a347169431451a1841e09aa2e9c5a10b9117462e885510ba5467e2ad855f0c5146762a885530c51466e1d48874a33302542f49190a32f169435a518b86a6462a8cac2fb067209ca8c9c1a3034a0d128c8c20f048d463e20f84f0a31b1bc41b686050e211fc637687f0a3171bb427f86490df946261ba882ea30f45c41d251858fd21e264378788a30745c41d15181836245fe1b28240a2fb1fa43e7c86f0f9d45ee07f8645092545e603483e8a2ef0a3c8ba4a61869e0d345305175841e0d941a25173829e13fc0af517190da1fa2417c28505bd1fc627f86fc8c63219c3d3462f8c5e156431847658eca1fc23a9c753105e153a3dfc84b0f7d1ef643d87bca2df03dc012516d88fe124a436c86f10d945ae3f3916990f61e4a8b3c8810f3720ac3cd487990f621e28b2c095048d458e19482f2a2c30d94121515f874e1d8e43c887b0fcd0eae28a851915d10ea63b1878e86370eac18d83a8a2bb053c27c834d02bd456e0a8851906f205ba8accd1108ce349a8abc3750751) (ReplayFast.packedGroup 6 0x75e2c8819b25fa075a122c2450656092a2a2c40907d10be68248003000242140cd859100b205e4031909703ca431493487b10fca20fc43090c705f21512863d0c702f14316001805902f2018c16c90c50b520fa4863c409000515161f480010b52431436286910a8a16ca17cc003092a127417c90c4a187102403e50a583ca48ca812c0630e43169c1f44179800242bc1fb90250e421afc8578001214a1b1436390c52186431c176863f02f24212933c5dd0c0d40968249267028a4092933d097215e00041fb90490002421497c90af0e421afc94890c6a17f0bbc0bb81368e43000485783f7210a163c72b8e55212e079491890c1214a499c43388370b6e4a3459790c70ace42fc86187030772177436c86070e8e110c21b8720a4cf4214000909703ca499c82490af07ee066c2c783bd2509499e00090af07ee42140a287f525f2409231ac57f0c691fd60cd858f077a499c41b88670f4e1fd494a81d6a2ef0e448bb478f8f1e0c9441587e0a52300042c781e5246643049489307261b1f943d8530b8e3e1ada424c1e5212d188620f844882f3000492690c1212e066c2c783bd03ca095491981d50a861ec43f287ff10920f6c0bc8620a46307940cd91e504aa48c20bcc49502f14c2607180029ec716947b153078002163c41f85b4a467066c12a9232a60b48bc2da52858f4e1fd40eb81d507b60b34129849525094c0e1dc8316a60314ac8f352fda45e16da97bd185074149861de92fc891f123c93040038006425a950c19b03ad49fe0cd92dd04c24a827b1c71f0d6505e638986b680073d8c00081ef080605e424a927f215e4bdc8428591028e412403484a9218a1b149808149204a478416691b902d205d47f39271000601c28f0c5910336075c3d887e5107e21848f05301800216440f7876f0fca20fc2dc527f8002100c0f783bd0b1e01441ed87fd0fea2084433883d0ece2cbc93f90c2a5f7058c08a4b2f8ad61b1c933417980023d8c20181ef02f2429497b8147209201a48428591165e1ec43f2883f029240948e982ed218a1b142db92f98ad612448614b2f800216440f792f925f60fb20bcc0011ec616b48578413214a07fc00081ef08062cb424c90c509364124176813b097e12e45998b2f02f21b4c97fc5010a7d4bf624d83daa5f7169c84290c1250f066c94352f98002019c84292f51fcd4bde0279084a5eb164495352f38bba1c7c31452cf805601c23b6c8210eda01c292dc7030c0d45e63b7925b0b6942f692d876e80034b3c00083ef217a168c8bc90a5217a4bcc36d90c30daa431431b90850b361afc0cd92cf00020fbc02c849d05b21a4442e88450f5a075c0ed8145204a051c7b1806325391f263b6827d10421f22979d0bd0af24bca8bcd17920914bce00083ef217a4b3c2d185c8a5e301a425483eaa5df141c24952eb80c60fa2969c3ef07d147ae28b91eaa59f42f485792d300924bac35f92cf1ec6018402f9049210a3f9c0cd859d214a1b5436d90c52186126c16c86370d22217442287ad03b2094c84b52eba59e3d8c85292eb21794b3e85783f900013ec69678fb0a5db060c30852d3a15e00041f790bd214a0fe49698f628ef7219c3bd52eb83f200041f785d121794ba6913827ca5cf036c126827ca5cb007c06d52c383364b0a94ec03700f91f660ba81388a9321ec3ec83248003152400080631ec601a494e485f8b8615922eac5a30ba900062a48049217a42bc852800100c2412484292e50b3a1afc36a86db218a430c24d929b0c6e0b6442f52e5a10a017c7f3909704a6012403090490b3a066c0fc83bd09360f6c3fe88210f5e076416c90c50b424ae2000c549215e42142ce8f63214a4b9484b80651fce01240f192a70f4e219c3b3800100e14a9e0cd81e3254d4b9694e8f62a5c718fc35952e188b24b2c96e52df8aea4a6296ec59508b20f6296dc5a308160fa296cc6a305ed4b5e1af8240a5ab1a8c25845498a923d8c85e90a508224b4e0fc92d1807601f2967c22f217d4b361ec92cb81961dfc3fc52c98aa618b2963c4e709c212aa962c33904d14b0e0ea827f244f489c3d352c1865609a295cc411257118d6020863490bf1ff442f8690a57f0bb418b52b785620aac1a252b5892a1ada955c55d00494a961de82d924fa4ab4949d2930ff94a8e2ba8041080e18d622383d0888b111421c84f08bab15e431a4549a17a175495b92b50a914a2634985648d73014494d45498a92150435c9289210a013c9555289a57e4a9485786b90ace42142e580510a82425c9518071028e4a2482452a38a9215043b688210f5e075412692a28d73473485786b9257f1684952d2a521091ae602890bf0ade430c93f876f0fca1ffc94d90c50c7e1ae293fc071028e0524013927f214a412481281630572184235cc76f0eda1f9441087ff0f5e1ae484245d5a56e175295ec4070b9920c643488310a9d217e410885ea577213442bc86710ad4ae62bc85ce908f1ff43118821108d4ade84281e3212d175685e91cd0ba94ad695a90a4a5574adc3b688210f5e075412685a3212e4a8e12a861921814a662ee860a8c6b101c2e445d5a17a42142ea9299254918662ee862c8bab42bc2ce8051214a17540159025254a4a8c0a39049251246e40c483168bab16740cd8051077a01c491587690ede1db443487e5104220c43ff87af07b6)) (q (ReplayFast.packedGroup 6 0x3ebc2c891f30f5618c43f088370b7200ec85284c508e1412e823805303b601dc074904b09360f5c3fc92170fc220dc92590870b1e49a623685b5084a49c2925d0c7023a1d72825d0b1210642547d785910102173a823d047089e412a916c145203d482e596811f1529482612981d4a2c707e47f1400f801e032a85ac03b108b15e41e847ad8b22167485845cf84a621721f5c00107d6458c91883f11fc90fae000822d07d648cc422920903f203a4934922d01020fc42bc927d00a6420c129920b2172492c16c81d90f561eb43bf88010196051485a90230b3e12442e790b70d7e4a5a93ec5a10daa173a905c5890b36173c36a90b887d70004905803b00c60fac0fe807ca4e3159c1e8526f800a16ea825d04b20814636228918ca0970154823904b208607947f5526987e242525e6cbf9024e2f32932c29501f9498e853908103ca424a007c77f001d492e24d849d2171491e1e885830925490641b85bb8b7615042dc50b588a6113c85a523380c60f9a918c06307d548b61f88faea44314bc0c0520b87e2428a904c3f1208d481e20f8092a3c3394472984f0a32b0e448ca4f9f86720bea61bd2a10eb61eba116c03b04592cbe7ef8e550efa1fe252ec5750b991df63f0846c8ebb015c84287f90efe0324066808104a63eaa228d0b12106079484a422d80c200041f3822d00fa076c0fc909321023f8c851859d00aa094c227877c845b018403e806107ce00047cf80e903b6045c3ae822d089e3f7c7f484a703fa076c2288a5d031604ec16682ed1fe21b1424c91e094bb07f40ed8cdf093212fc7f88ceb24c60c348e9813b186e2cbc0c1810514b911462c784c50b7220dc90b84b907b508b68588fe5210642547d7859108a2015412991f301024b0c3d5883306f21f1c0b7827d22d208b4901c7e7074910e6045843923dd46368588fe5210642542c891f30c6220dc2da85690c6a42ca7cfc06107ce2114000477d83aa1eac3bf80cb010203a47d6475d83b61df47cf907f0eba431c59782cd23a53e7e8c684c524063e7c7f45203894e3fac7cf90868ebb129c1de8fe120fe3eac0cd8e55218e020401787ff059a4a7c3ae51ff884a11b28c6d1ff1fca3f7c8c68e54a3ff11bc4068631242e47fc8588e55210d47fe8f99083094e47d62c783d8a3e70154129859103a9478e36085b2a34f163c1ec918da45a11ba8b1c3fd1fd1431e72a90c5a5263f9a860d16307751df67f28faf0102420c84a825300aa1df406580f70efe04f43d582cd03a142be374863f0dcd3fae2ce825310b7216c72a4f9f8b1e16e441b883b242e1f841ec846d00ae10947cf8429212e3faa852c425085242cc84bc57f07a1407601787548efb42547f2908320463ebc0cd825300aa00bc04080cb0efa1dfc3d581d103aa0b342a5813d01e61d527f6d2470c9d02960528024965f129c80f8fd1203a21ee842859d04a6216a437d19f0d6521a68cf8f6290cf167c8dd4865889e11347f6485d819649bc0ea485b8ffe4c340ea484b859a04ea422c3fd07e242c21f5c5a307d520d62cd922090670154938482b8b224292414c591246120862ca927e903f0fdc597481d80964bd240dc04f254d206602e92a4902b0ef493e48138332478a408c6ed23fd1c3e378920a886b1c3c21a442d88ce10b20afc14f02bd05ae0a8816a82e305440b847018dda1c020d7c199035d05860a7816082bb053c0ae417382a205ca0b7c15102dd05b60a8816c83b3066c0ec41d1833607421edc3bd07b507560cd81d483a7066c0e947178dde1c5a38ec6ef0e391c6637787188e2b1bbc38a47f38dda469a37ec6ed0df90f5e1de83d687bb0ef41ee46ff8dda1bfa38dc6ef0e351e763f9879c8f231fcc3c847db90561f6a3f2c82b10511d763f2875c8edf1f943b747b790421eda20dc82108351d6e410875a8ffb20843fe477990421de2043c84b010d201642588048f67212c3d940f590ca03d23e8c8650fa11f2e43787ca8ee321bc3b8480390de200a3eec87b0fb91f4e43d87d29003211442e47e190b620423bac8690ee911f6433847c8ea3219c3a8454f906a153a3efc8330a9d134e40f84d28fbb206426947db903a134a3e5c81b09a511f6409847c8f6f205423e441b9002106a192c7e106491ed63ee83248f031f7c19247718fb60c92146c7cb051908363db820c8eb31ed410640f58f0203d2043c771010d003e3ac800e8ea31d44007475b8eb6003a3aec75d001d42162ce805d089e0f62824c05725b93f9e02e92ac8d730fe435c4fb18342499272bc6f5249506b62b881ac9cab01749204c2d8de247ca430c5232405212637991f481fb055c07e46438dea190a10dc1a304351c9e37987268e571bcc395472d8de61cb20b3c15302cd071e0d081c6838b06840e241c1834207020e1c1a10385179e37b85e68e1b1bc4386470b8de21c2a384c6f10e110a660d28298837f06840df418182aa0602388c6f10e211fc61ad87f0907f16a497847c3872a481a3d8c6f324111e9e286918c894f015c02e8fde85f310fc1e8417986720ccc1794001800242bc0bc80570f61000e23f84aa8003000c204908500060be4030800107ce0fa425284a70aa2169c86088490f4e1ec69848fe68f4f000c00085910336395472b805504c207543d388670f8600ec1e8850709e2425c21c84371f6209f2125c2ed1859) (ReplayFast.packedGroup 6 0xad40e252358b2e206a916c5770dae17228ffc0692381469e36d9150a113165484450c7881a1732844c0292111179e20e85e6a1730a3c17a50b781960ffc7cd50a382ea41e2847c071211748e40ea5089889a48aa843c0cb02923e6a820c40707a140760658f9b21d2078c8884fa987e616d25fdc03104524852587c585038911be147839105e90f7613e92350b75032e06584090196018c1ee846f21961fe601c807c8eff0d948c843dd88de432c0f9912c819744fc065914d07ee03a41ee81db21d23ea4888887b20810f7680e846f219600e43bf81c506ca0f723bfc46f0b0e432a1eed01d232244fc065914d07ee2c3c88890e91f5207941298b1481974074587913f08de432c01c911103ee15ec0e2836521d2167402e908707e245248e380e501d611dc8068fcf2322173412980810b3e453c22c80cb17f61dfc25b87f907b9421e7d4904108de432c0fb857b161e44fc074844f22223f3c04084a7229e411e2cf85cca03b2c3c89f846f219600e407180ef201a452402b83f1089e40748a681f7204715ec0e1501d8b1e0f643fc87e123fe471a587cb0f227d3ea6071900c961f0fbc8888411081e45348a4858f01c6403402b844f07b21ff441e8b0f03ca43a2587c46f2196207c8a88757225920368e288390b6911be071904122222c3c83c9023201a11bc40680612222102426184c521d22cbc80e446f88de0154874446f80c2411c237844f08a63ea489f446fa08e0184888846f229a4704406d13f07e221ec874446fa2220ff4237880d0c6247cc874508381d21122587c0e9161d411e1f78409082244fc8a68fe5889e469a587c0ef201a069c8888fcf048a08a45878fe52292411c031803b222244b4248915100fa07e48a690e907fa1b1c5975047822e44fc258849b07e22e2a587d1111f9e08a40d38245022e1024208807b227e12c48a6849b03d62c3a820c0ef2291408e0ee90e8a03b47048a64ff3a29215e417c4ff189360fc41ed4fe98b0e07127f2c14520793f8e19982469fbf161c0e14fd180c64b6a0dfc039037d3ea6390914e99af16440f381d490df08241be87710faa0b7a434c71f10d1216e2ce805d04aa113442d47ad8b1e0fcc1ec87f9242e1f8441b92688ebb016c93046238ca615922dcc169032916c61c483ba894f015c82482572595114614782c087d7085c2b2422d84ae188a0ecc2b3076a0c62066c0cd1fbe00041168fd108123f942538fe103b210447f443d7898a1eb20ecc3ef03ca0f5c43281d903ca16742dc88371fe6167431892172542075494d82cd049a3fc438f928a87af39548639217059a20dc7f985bb1fc61afc98141d98d7e1b1436383eb1fe103ce2d2886e819b08b4208822d07de1144000844f00ae03347e8907f03b2410424d83d70ff21f8423784c520fe421c079808101d23ea20ecc3ef01d23ea40408411210e03cc35f90810d8a423c84883b9257d03ce02b844f0b1e0f643fc92170efe1f8441b80cb08da42e42d88257084a42242b3856b211642442ee925b211903361168411045a0fbc2288001210a1ffc98687f90efe167402b844f07a603cc12980cd03b2335c08e904681e708b41f78451000242641e980f3208e1d74363909d092248b23aec49b07de42142ce909321420fbc90b88371a6616c436c856b213903ce84287f70336015c22783bd00c203a43ae8fab02d2020492e8139203e03cc80e4cd7a4e20332228c22d08a2102484144519fa208b40008409082211423d6c4b91a65114684a825300aa0fbc85884510f5a49048f992c30d7e18c41cf88370b6a15ac85b90a30d8a0c6418b8cd705720bb48118145208d49fe2988194a4e305a442581d8a497167c2ba85caa48311449204b2f83ca2cba920d095165e42c28c6c3950689458e8cf86bca177141438450b98ad216c2852c06124b93fbe2d383ec9fab1f743c34fd180f608b243dc05510f53e8e369930a99af015485c887b213d2cbe8f98631248120ce31f86cb1ec50fae7f783eb1fe51fee08580fc87d718fc7b1422d87d608b400088332462335c7ea8fdf1fca2cbc432859f22c63f8c93b8fef0b3a016424d83db0ff620042e886bf0daa3fc416c9296965f335c41992311fca0fac0008b2f084a42d266bc83307d608b400090a5089e015c66b904101d23ea40408fa301921dfc3fc849b07ad3e8e02b844f023e0f5c3fc87e123fe42d266bd0a50002113c11683eb10663f4484287ff261a3e8c074875d2176335c2ce80570942049c0ec8253213e15e493e50bb800208b41f590a5089e3e8c074875d210a1ffc986859d00ae04740ec825321253e8e84287f90efe015c227904304a6032c04080e91f454296419923100020fac7e890a321761b742e84fd183b607e47e8844f2102015c7f590929fa307e491890a2906720cc7ef822d1faa0fac7f48fe103ca48cc7f2859100b2126c0a283db1fa2485c2488837103e3fba825c12107b520ce1f5822d000248cc825904701d2429422790b1210642547d784510b220204596811f1065429682380531656114493190a5210e3ea42c7808107b21fe43bf80c9023e3382852c3bd00a6066c3d690850eba1fdc3fd87ff023a046408f8801261a076412980c321323eac3aa802f203e124484e86c719c642843699297213d412e91983eb045a00040ed904b089e42c4841918d212a))) (q (q (ReplayFast.packedGroup 6 0x108c27844978be6204404e8873100a10c221cc7890f05106612082130c0d0f6624983b5808a425a16ac55f0c0d0a6608b867505e9089e2bd81c082fb2e7467f809d14e1016e0628b1e809b01340be805d00b63d3a0bec04d1eda01647aa404d809a013c0289054819715ec01c81c28143102c91840878af24af201ec03d0142432c3da913f010e1674874408785321efc24b9149007a028486587b5227e0ed480e80c101963e6c78d8f1f02fa41e4888915121d201c40cc83bd0ed21d9c8e28631242e48547f383d907b6089c10f82d5059e04943c087550832021a0bed111007a028486587b5227e150c3b3863124d2421c81e806505321efc24b9149076a40740658f9b1e423c748a88fcf0112036c0be8439091d150e3df91490a850a668968497219600f414c859f0ace15cc8d385c88f7f00f405090cb0f6a44fc065928b1f35125e14c87bf092d45be032916ea1970fbc1da901d01963e6c865807122930a64930912ca1970a64203913f0ece18c49349217081a45241f783b5203a0284874859d1fce3fc48655269876a407412690e922a716740ea50cb87b6432c83c4543876a150a8a8d23717f5453612690cb859a428e24a92e48f7f432c0fa912c876b032c9438f9a8533032c7cd928724d2032c7cd90a3227e0a641da8fcf0052453401e85a70142019c969901d00e21c8e93d883d0b750ed63df90cb0086028403381a101963e6c044802501ee4b6a14cc6bf225a1efc865914d214644fc80e80cb1f360ad48748591076a20dc3188298876b45348748591214644fc8a6803d0b4e028403392d3203a16d42b5849122a10a6666b92a1049a0b34189803d0b4e3c8478e862f0c5a454c391855f0bc60ed41a280f90531428e0658f9b25ea00ac81e928d229a163c0658f9b07f64bd4015903d25f20f6c41b863121454a36946914ca5f345343fe883d251b407494652f581963e6c8a683fb0b1e150c3b38631242e428c1ed52f1859a0934972c17525bb019497281408fb301943ec50a3892a4b749789079203a02848748fe7059a04ec8e990a2a5e340740908fe721d14b7680e80a100ca43a483c929582423f9a92dc56d005a1da43b391c50c62204c0d78cd706a208243b650a3a14640f285bc02d246e4afa3dfc0cb034e07fc24b476d8b22013c66b876d2541125e24b91108edb0a141be82650f7e1e0224bc76d01963e6c01e80a121d2013c80e8497219600b40388769238a496c3da90b71f9e4afc203914ca52715b42da525ba27e496c874859d0eda032c7cd8497219600b4027901d1e363c7c03887690ece47143189217242a06bc7f381d50eba21be1a8828510dd496e24b90cb0ada453401e85670ae645448a9859f0dae172a85bc0df01414036294872a8edb028401e80cb1f360fbc3da913f07f61db48a647b580ce1c823b6c03d0b3e4a5224bd087207a010c2c381c5056a44b2144c76d0f5d03d62c38047038902869348045014249a487480cb1f36077c0f390cb225a496c8a640a181423f3c144914d24e2452485b80f48513032c7cd840301eb03d40508fcf24d201140658f9b201a012c0388147005a41e48969293219503d687480cb1f3640343b3863101ea453440e911081eb1d9c90b80a11f9e43a480680cb1f3649c48a490b7210a44fc20392dc814349a4874900d01963e6c050914d03ce164424891510ad6100c363822d217a16da050d00d01963e6c01490e925e244fc2ce83f9014210348a4844f203a48aa050d26901963e6c978913f07f243a42ce83bd0af200f42cf900d010200a402280ff0336012c78d8f1f07a210942e681db045a1da43b387750eaa18c490b80a3014207547f3875d07b60d5c12c825f0512125c07a87b4a5e3101c0658f9b25bb470403492db828e41e28e1d1c3035d4b2e021925a857f010c2c282bf03894afe2b68bfaa55b1fa41d252a78b1e0fec016856d10854a962f1821aa52b0fbc8a7c5790b9920362b6858b101a2fea116c029009601c201ec03d0ece18c48a7901d01963e6c874804f1fe6444201ec0cb1f364a1c01e80cb1f3608b47e78029203a01c2948c0290b16210e8bc8070807b00f48a680cb08063e6a116c03d229a032c7cd84030459150e80e80cb00e23e6a116d295203a032c7cd80df201a012c03880df201a4a4489f914f007a45342c5901d0ece49ec421883d222216d42a18567045a4a5c2299148a147032c7cd814321454a7e1308cd6a52f101417c5295804e032c7cd802d219600ac81e814720f244b4949c16301ee0ad408a5291a29e00f48a6858b203a032c7cd805125260f6491587fd107a4a42949c459089a40340709148a52300f48a6901d01963e6c015903d251b124440f9150a4e315e420682f8807b00f40658f9b24e244fc946928b87ea4a2a946d14f24e244fc2ca80cb1f360144888901d0af243a412a885b03aa45243d7840d24f60be403880291f9d0be602082f8a517039c8a45287809e43a2942c57317f549c601e8067239948d62bc90409fe7165c943403da222453c0658f9b201a00f4318923521d100f6896926101963e6c888804b203a1d9c3b98071007a3f3c0408ff324d3421c81e4ff3807a3f3c1f792610af2011492d83d12196109411480a2807b0fbc0658f9b210e40f401e83ff1fe549860658f9b004e00b401590cb207a496e0fa857b2483) (ReplayFast.packedGroup 6 0x489c0cc815300da077c02788e1111a297404e83ef11da11d407884070f523a7a913c15702b24aaa70ac26b01b538462ac860e921319842494199921206642fbc03b1ae201140a48dfc833324240cc85f69c1703bc77d45f7807601146c281491c210666484803b121217dc0cc922727164e343908d791c2a15c40228e0b238a20e49c08d8103d6163c1fb85b4a7031374275938109254e4604080a2a71b0f24484538b845e0cb419f824726bf13bc26e84491afa45e62148b949c17069c9b581ac833317dc0cc91791b62169c9b79391033201b4484802726be36842b881e9271a382a8bcc199121245e41fc802700a201c43b491c526de36842b88e0aa2f3078c6d24e0ba6be48546d047c580a236940f187a98b3a423a0ccc5f71212009c705938b0f8a01440cc88431bce431c1268e8103c616740ea87a9238a06b40238e58908701442b481ef07f6163c421419980a20ef41178027010245e402380451cb238340cc81e9035a1e7c3d187510eee040404f51798ad207bc1fd858f22f208b23e2d393045e3b8c0f793950f521f1413e824d218e377c9cbd1f31cf14e56277815709ca13742758159238a06b48e891e0a727169c9c8c40507d14e3e91c822ca717382c117806d12124e2c2148ef7008e07bc00092bf271b1e8c3e3827d049a431c078538b89de1374224832d067e091c1178b94a70b0fbc20087b51dc54df61e48b869c174df42fb89091c16137427593849c1707a42b88bfb0f461ddc2cf822f004e15dc70580a3001202048a883ef0b921b6c1fc8ec10f6a376a9c4c3f907fe3b7a705c1e90ae2009c21480451c160fbc206840722a2014476f4e0b88524e040a48e0aa703167c5ba922d0db63b6a9bec5f71212055c0ac937d23a24e029c3c1051c054e0603684dd09d607ec9c09385808a124a9c0c22f065a0cfc12384ef09ba1b6c9c0938308922e529c1c59f16e94e062cf842916ea00029bec22f00da0cb419f824726de4dac58952278076357270ac047007635a22fbc90926de4d7c70a937d0bee35a49b592271c8917de9be936f26d617da9bfc0e71abd17de9bf890926de38542eb935f0ae206b43d188410bee10a43e3937b04fa09546e980e71cf94dfe9be890926de38549af80271b4235742b881e9242a1e7c3188da5009e3fca9bec03b12114dee12b827c9c2b00ec0228d8902923852913c2550b2e013c13e922703a94de6073826ea6ef039c6f5535fa6ee4d7c6dd5377845208bc72e5375a6ea095c1298e88a6eb13bc27284dd09d6374c9b3c2551bdd431e0ac815501b52426196833f048e13bc0ab84dd02b205549b38eab1b524dbc724823126ea1124012855d117a39c486381db26ca06b474f879f0b3a017431881d5049a036c48480c51bad431e738855d0aae23840f090c71d4d4dd6724823102ae056448384291d4600942ab8e7107a2103c2068d7103fe077c470536f82ae05648e85367a6ce055c0ac936f045608bc9b9d1d11b41484e19f83352425423e0ac815501b60934847537186f20e92483c15702b2241c012536f865a0cfc123815702b2244c012536da6d210449b5d36b03ba07a46b6536b9c8a078c6b45369a6d207ac0f28e44a6d339640ee8e80a6cf055c0ac8dbb004a068472e8229065a0cfc1238912a6cb0fa49b1c409080e07fa9b0c15702b223f4012535f84563682387c50906d21c3a98bc09d02c1157e23384f5013a05842af9316a6bb13dc8c386fea6b714b43518133095d4d663eb87eaa6af1bdc9aac5e109e14d4e0d18268a6a313e47cd534f825604c4012534d8a2e1bbc0a784f90f954d2e10a826ea62f13d498b53498cb619b42b247bf87021efa405c80b0a694d1e2488166a68b139c27084aea6870e341cd874ca683142c39e8661267f0dbc386531b8a224c6a99ec32b064e498299dc585038d4ce61cc82718d3614ac395426d84e20ccc1364567882e159a99bc17904d54cd63b284d2a66714a439b933187321cb2997c7630e314c862829320a65b13dc3f9532b890e03f2994c363235d4c9e1c385250e354c961a881a9054d4c8e2c081c2a22303fc88853218e8246ba929c6ef0cfa0a149298718a37f087c150471d8e3a459c0b947c1818246fa132c7c104c94c7e34e872aa63b1dc43ea82da8f831e6c3e042a3850a0a8a0e0c1c10b0a160438847bf8a2e1efa380c5f309f61c0298dc36f235d204627d8810a6330c8c10f82a2a62f105c21853158e7a4c4e331870ca62314a4397530f8eb6153a8dec51d23794c2e1bd8718a61314141b685290e660e548d7872b0e5a17ec9345307815e029c0125303836207ea97ec66125194be62708448a307460c37e52f58a4a3c6a972c3a322e21bfa96dc493257b139c224528d86da1cf4282870ca49f0b7c9278718a517105c21552878fae1e5a934c5a523e1434e0ef90d2a4c30354134523190da1bf28dec67b0e31469e29180c502e5458e1ad84ff0bd21bfa8a4c703048544fe0d882c2a25b11fc25651118c8a0b1222fc41708bd43a607f82c685ab155416a50cb83e61fe2843c0b7048d41e68de845ea0ab16948b1503d870e1c6480ed16702e13f3e30f871a9f3704140af45e5848e02442f284229e9f0ce41214f218a423c6a78fc5f315153c7634487189e370e043dfc67d0e311e0606b826e887310e40a545678862157e402878c8a87)) (q (ReplayFast.packedGroup 6 0x1f146d28d991b42077422782531632249403b80248f8b0cfc3d4832d26de0904253800900b20cd419f826902ae056401d9227004a1584316937511fa249411488648f53038c00444a78012055c0ac84a7034200e401244a79cfa36cc0048059067e0cb419a8241000208a40ee80e304d2378c1298b0900ee4d821e2c15702b22384012417d81c609a2004c33f066a05640aa84a72472129c0be8d7d00b2055c0ac800903d247440004009878a06642ee80590012129c48491510b3e18b40be8d7d1dbe01443e2833f066a09a43d48e7c878b129c484817d271235f20bec3c5120e1f140be846500b2129c2128009121245440cc833f02ae0cb419a815902aa474412092df211e1f2477584531c2a377a3e4c4ef09ca1374275815902aa0144226844f1cc237bc0f4822901b601c412687c8a11f423c6d847c582ae05648e892be82fb241c484817d1b620fd402c84a70f8a03c20bec3c5084a0cfc0ab832d02a605648e8824102f9241e1e2842500b20024253890922a2066419f8157065a05646ae8d7923a209046b492df045236242268b9c878b055c0ac83c5120e47446b44907867e129c19a815902aa241c91cce1501e1241e196833f034e090402c81990012129c48491510aea17742cf92df0c120f0c19684dd0b92173496681fa878b129c484938900b224240ab8159078a36c448381e926e5423e2268dbe920f055c0ac937300a200b40388767242e3694842859d211e36621e2d23924960cb419f81a704820f149be8906878b0cb419f81a70482055c0ac83c4a497016448484ef09ca1374275936f23c24dac028802900e21d9c90b924aa53307d4760523980520164484815702b208a491c8767242e474427784e509ba13ac8f0924b80a24dac72290850b3a423c6e75239921248e4028804f1cf148e6014807100b2078c114815702b2474472251519b6e360477b8ee300a20fd4014815702b205548e88e5903d208a403891510ed615043e3922b089e4b9c6f351cd8ca6190a746c575067613ac2ee924b0aca1b6c36a86429c1b01c491c8ff2921347341e984a7001201640ab81591b6e360477b8e810052078c02789091e1a474472c80f1270a45442a0908e9213013c0f1815702b209547f987ab0f8e09f411491d11cb1129e0048059253224246db8f0d1b02129c7068e8103c6013c7f987af24f63a346f392a7008a489a953d2d30459383600489091b02052470644a78012242494c833f066a3b8c9bc80091212360494c8f0d00b236dc0ac815507f2129c06d8de692130cfc0ab832d02b24a9c48453939b4a3a2473c84a71ba54e2e7308e510b2a48aa484c1990aea1374275843d081a0ed4305860d0ab224245ba5381a41a028a9bdc30105894b3636e86db0e194afe01680291b414a660cc92991bf948a602892290d714aae2cf8628a54f47441205299865a0cfc9b78240a39307d46ba400983320cfc0ab832d02b2472400491d1048237f2004c00908060ff46be51c98012100c9b780591aba36246b4822903d64afc3d187c726f63a346af4f2787ee35e2746c33f066a05640aa8e149bfb15fc6fe4e679b4236c471fc051254d37d60738d7c9057017441544a7810211642534c378b4a4bca406c05725991fd60f592be878b2e3448983c50049002602c8199067e055c1968159001235742bf91d1048235a40f592bf101a47146c488390bba1fd43638d8d1b2a1c0c30447f582b2055c8e88d6903d616ea004cc3700b207bc0cc833f02ae0cb40a9815923a209040048da10ada00b42dd8839238a06bc14d81470292367c6cd8723808a1842004c57f03de1c8c3fa80088e4705640ab91d103de1c8c6fa4dfd887a4a626fac02900e2013c72247f58ada4afc8e4938c801300a40f78229257e42dc40687a30012014402787770146109430587f50bba3baa61bc05903de06640ab81590d7e1b1c36291d11bea30dc6e18e65216e013c7464df583de371c73390b7009e3a4261bc4911bea30dc76d4df5892218fc0ac815723a215fc196833b0e0619cc1608c3782ae05540a381491bea0bb409b49059d12169474847f58fea169c2d48f26918f01441ed47f59d2247a43fa92f3110f051c71b47f5828e38fa02cc0591d3517de0f08e4880b317dc753819902ae055402c8137059a0bb47388eb70fea4e549c992ab0d8a075c02793808feb3adc362815702b24e7401281a11c9215b40f081d7009e01546b880e31bad01667388e2300b217dc753859103324e2c9ce8da9067e055c196815923a200941208e49006215b40f08887028e05146b88dfd0812124474f8eb30d8e1fd2443c0590336054c0aa8887113e241446380970232047461b539d87de0ff49cdcea3273315fc476539588064e029c9c1e103ce392401c8d70a717388c9c58037028a37f29c5d38b1c454e362c686c50b6d4e2e0a38d70a70300ec6b852b98ab2182a955c56d008e392252ec1b9048123b621e83d08bef055c0ac85f7004a36a40d08e49006217dc913819911da076c95583ef26c6104474f8d7100a229743b38070a5570684196833f048215842ba84dd0c121724330870d0dba3a6a476c8ed1ae217dc74d922709ba13ac95c84110db64a742494a5d9ce201742ce815702aa485c3ae929b07b6388c75b849502820bb474d48ed9b52068472480311ce20cb419f82410bee) (q (ReplayFast.packedGroup 6 0x3aac6dd938f10351dae74284711b0a09fc0cc8049024a3bec0768eab1b76094c014822d0102031c3b3427f824a3bec13f87e10ed63c223f0c1ef1d551dae0cc8011024a3bec93881db067e0cb4755824703d2408c72e4471824a382a13fc0ef1b0906660928efb01da0022092c199024a03a46dd41999b0a0ffc0ac81251b7601040a9833f10ba0cb412180bf084a397475581e9033237ac025802d1aa6053419a80710ed21d9c3b591c50c621f1c3f08ecb1dce11c4742826923e648241298f090a82074413f827d080e06bc142834b06ea087c516854909f21e1c0b04ecb90ba397475581e9033237ac025844f1fd63a1254bd237242921760ab815923a2217471a8ecb1d55217654b8ee710ba3a1408b81991bd62f8c7554ecb952e3b9c42e8e8500ca01846f58d8503c621ea5f1c33f066a0304227825300d609a403a8be2952f01a471a80631407051c6c2485d90ba0ffc6c2485da6de0fbc0928dbb007e018c77383f31e1207dc81180b72169066609280df1b7504967f28e851dfe361409281e31d55049642e8eff1b0a41046f58463012a431c78481990052013c0388767242e18c43b4819b09de137404a844902a6055403380651dce38d476583bd0b3a3f9c1ed81f5024e049454b8a0301321d52863ceff1b0a00a402780710ece485c318885d208237ac0ab81590b224a848e8806700ca3b9c8258e3490bb3bfc6c280292082354c0a68e5d10ba3c2420081ed0ada3a14027929100e242dc92d485d9d0a39747f28eff1b0a077c42e4fe59dfe361404a8fe490bb3bfc6c2804f0af200a48208deb08c613bc26e8095089201c43b38631242e431c42e83d0a18f05542038ee70b3a3f9c7f883db03aa0b3471a8495049a4b72847c1df00e13bfe8208deb012a3bfa820c09520823614847844f1dce018c0cc508f9d0a030423184ef09ba0254224833f065a054c19a82471d5609a41298a3117da02745b050418182118c04a806d01e13f9623184ef09ba11241fa84011dce3c242bc904110bb00440cc412384c2165c229885c818f066c3bd863103aa0744063854b02461d427d1c0d500113c9e29281709dff017c0cc4e8d80ce431a733c3f5270938562b481e70b6937d67518eff1fe639f26f7c4ff06b61bfa6d9c8611b4345ac1d24d959d4e0fec74f4d919aca3636229844f1dd5362627f86fe9aeb1eec3f64d6589de139426e84eb1bc637bc2268dde9abb0fcc7f24b6396c639c40f78e8096c7078c0f38ea69633149497a9167240923b67338db68f530fd484445cf9ae2173c6af832d067e1ea412380e71aba3614117935e8f532c6400485cf1abe019c0328d5d1ae200444768b6304521ea48e48d6891db15d46b68d71067e0cd40ed8d751ac63624135825511da168436a85ca9ac700742cf8e8c96c72c6400485cf1abe35b46b8804916ea36242cf8b6296eb09549748ff296c7177406a862c963300242e78d5f00ce35e46b6859d00ca35946ae8d71009200746c081e5163209546c48b631afa0fcc40c8d910b4a2dd42ee92811b1a15ac7d488370c62485c7f383db1aea0b3424a8fa31b292dd65b18d7d1ae23574277833f065a13741238d85089208bc8bc4b638b9e4dfa58ccd5f1ada35c46c081e500ce35e42ce8065009200740ea87ab0c621f1c41b8b191b0a03544768f271bea07942ce8fa910b615ac6c48d8d0bba169494048ed9aca35b46bc84e5066a0cec2758d9105f612d425087c585b22f3a2e7cd5d1ae200240088d6d04a61f142e78d8103ca47cc3d587c7163236143d4827c8b9f35c400485cf1af201a419a80c1067e09a46b682530f8a35d46b28d5d00220cb45b187a911da090496581451ac523b681188ec96c71f146b880091ada094c19a80c1067e09a46ae8011065a091c6c29023045e23b69b58b088f8b35c46b68253066a030419f82691aba0cb43e285cf1af223b420388ed0aea173c6bc85a3001201a42e485a309ca13ac1f28d950da212ba476c1db001235c46b682531aba0124008832d02a613740aa8d8103fe080c2c891f30f561f1c4768b191b0a1604961827d073e08740ca81c708ee14f415b870d0c192c66117827c9527471c21e8246920f2a4c0628b0c8f5308743d448ed818203c23e2c2471b0a08bc5b345cf8b9e35b23d4c229264635a22e7cd710012004426e84eb0b9e076c9b581e51b0235d42bd92cb038a0adc24945cf8182002419a833f04d235c4129859d1aba020402492090b9e1ebc22784590ffa35f46c487a925363644317871f1b291ea61e98d5d1ae20cfc19684e509d60fdc1ea8d810b3e18bc5ba8619048e36141178b630d3612aa3d1c53d0e19129e2bf803b081e23b2004c05901de002202cc7a900b10f1627784e509ba13ac6d8822923c10166253832d067e4dbc120800900b2066419a82690f8a241c9ba892526d22c6401882291b421fd43d187770afe00ec1e2807b07a210949c88ddf0076489c2a24da19bce094c7404b199c8a094c6e749258bba4aa2483c0590f8a0cd419f8269094e0cb49b782410012241c2ae88fd0452151472849099c8a4da48f98e58920f00240ab815910cb00ec01247c5866a0cfc13484a726de002402c8db11b4a36646d081dd04a61f123e4c7310e191f160ab81590076489c01283e900f6238a253d36f094e002402c833f02ae0cd40ac87a904d2) (ReplayFast.packedGroup 6 0x167c2b285c90c52139419a833b09d61a4c395922d0c85092e4828ea3024a1e8440e8e9f110e009c0cc824b1b5200a484492291d5e3adc2cf92f31d79092e4828ea3024a1e8440e8e9f110e0144013857500da06640a981591042111c05f821d047e392403892290ed21d9c75b91c5242e168490a85410ae63fc41ed8eb31c461254366824b03f6172a482c1250f42009c476c40d2731221e1f783f52735207640e8069120920760138125254600223d0c01100820022116c0df0011038602780710ece18c490b8ff31bea42147754027824a08b401383ef0c69009e11680271d4e0664092815302b201042238635017e087411f8e591d0200b4036804f00e21da43b391c50c6248542a0881b03aa379c12680e11d1a104a013c22d0082009a220c5910b69009e1168125088e1104013822d0332054c0ac80bf043a1e8440987a524f601c4027804b01be374a3d0c12502b2054c05f823f03323924722804f00e21d9c318881d0f42335a013c441045a0664092815302b2009c016802b1042111c05f821d047e37dc72284911cca1b1c59783dd0f43212c1268e8c888308b40368125120e1104013802d0056221c3d0846314191e860cc812502a6056422388ed017e08fc6fb84911cca2424917881e88832c240208199024a054c0ac844100a201c43b491c5088e02fc3d0821d102623b23d0c19900a201c43b386310ed24714092815302b202fc10e823f10262422220c199024a054c0ac8edf0882038405f8ddf043a08fc0258e5100e21e844094b0988c601b40928a0d882618d2483c199024a054c0ac8e9f00a220840388769238a241c2238041017d241e0cc8125043a08fc4098e489043054c0ac882091db111c0a98159109602fc070823f0001221e277815309ca137427581590abe4782425c15302b2157c6e74821804e00b4724855f888e08fc05f422d833200240248deb045a0194410855f11da221c6d28e791c3e00a42c7884b00e1221e0cc822d104237ac2af88ed110e00a40158da91b6236fc6cd882b0ad612446e1488780120194024819900e21d9c3188cd7110e0954482c1471c45221e0048065110d23b600480491d4e36dc7408f0d00523832410c22d01ce04942ee8009045a01946f5819911da3e8c4108ee31d0238c440c827f1e2120866f5822d11da00240328049033220843d7927b0ffa01c40148db1120a367a410c1991bd608b47d181250bba0024032861904fe208473c8e2b24ea3bc2410c009045a0194024882091db399c77b83fb1dbd20860cc8821005223b41fc8e811c62206478848ed87f601c43b3927b242e20f42dd88ed1c3e38b441a8e3a91db16243ae48219b6e367c6d28dc707f620621e2c631242e412c7f3422d9bd6066409283c510423b8c74f8ddf1b6223b411687670c624e5a476c4011b1a3b7a410cdeb104223b2482c58f0eb9212e3b392170eb920862c783fb001201240cc8125067e0cd4134884b005236a46cc8da5103a20843d78dbf0ffa17741ed827f0932371a425c06d001201ac2c783fb009206640aa80710ece18c490b83db092a24144258dd2920b0fec2c78009009206640388767242e0f6c24a8631066a0cfc134806d00d6055482489051ce2212e4258fe6920b06641fd812523e64e4c2ee862d24522412476c009009206647538db71bce00a41fc80710ece18c4740859d10350f1619f833504d20f1403681fe8abf0fe42018ee2878b4afc91d8deb033205547058d950abe0fe41e28ddf120e2c222afc1991bd64afc7058d9509de139403680f124760024024815309ba13ac0388767242e2c342af88ed1bae47822afca0d16122c5423c847506ae2c742af8b1691db4afc6ca923b001201240aa88ed216e08a44838de69baf373c8248e60961b4afc586938b045223b26cacd951d3e375c7538eaf0b1611649154e0b80da03c491d8dfd024937ae004806d00ce03c40048011024a378e20293989bb710146b44dbb80ce03c26c6c3ef1ad310f48e34b638b4e18b2238ce7d04a6378a0ccc12503322d8c0cc847103b6173c6b88d810fc207ac6b44d85a72639c26b1c301027506666b181db0aea1f840048011038a11c42e78d85056e4b2c0cc4d859cea078c74d47e1807e1f826b1c47117c5354e2ba8bf98dba172a5f1d36b1ce239240ef8d70979b111c05f485d940621746c04aa98d5e0bea501ca031d02077c72c4a0383ce07b4722485d9ada07846b447e18b0208fc0e1447188e2018402c44718fc200dc23881db10ba01f402f806301de3b1474d8ddb1cea3b041f88be290bb01d402c47e188e2389c0a28e028ed7037400445f784c21164250cbcd155111c6238805900c2387c71181e503ba38c470d92cb0eae0662238c471002200d4004405981de03a402c447188e203bc0ed84a10ed601f2250c57f022e076c19f84e5066a13ac02f806304d21dac2fb8d6324fa12d406687e103ba4dd473e8dd31cf23a446c684a08fc3139408b84eb096a0cd419f82691d46375c74f8e711d5e3adc6c68261094312845fc45f7a6d217da3b5c41126da17de75385f71ce111c60ed85810eae071415a819884ff1694316419989ba13ac249412584fe06640928e3500c201a42384125824a3bec0778a0288e33b9c1fc8d8484ff049477d93771d0a11c46c2827f03321dac71a80691dce16740928efb01da))))) (q (q (q (ReplayFast.packedGroup 6 0x902904c20f04d2468406086131e4e47ce8b393269d4f0e6475351eb8d3a24128e4c39722e9454e351813305e9454608e82de9ca3142c728513f8a4a4812898c4fb08521bfa825c28f1f36412a888c37507493a7e07f8e9ea18f141c96d426384c60c8c16d50b78426090a85ac29101ee0b02844c339059141e61a786fc8e2f1abc39742dd85ba1c5a825c28f22ee0e4437b8e1ea083169435e503d83620912811c62723cd3a9e31386251d4d3fc633381b7058d3f3e2908fce9fd738d44414fe59ada3f7e8b3816e853335b414c816e9f63069475547c1a64e1f047934fa989aa4be27d1c6f704260d127cdc3650376199c1614f4f8b5a080a78ec5e90c8a221a16ec32304b60b72788c157052245d2786c4ff06b6057c8cd87f09e1328d40e48a12820f041c08680249dff148c9024efba2d605aa779c3791b422832778c36724b13bae1b28339055a0902773c7e71dc745a44308d249dbf15449644ecb86720cac19f83ea9d8b0ce419582c28c870a4c3214ec185860b1402181c29d6f27842b24eb38526195c8f64eaf8d364c02755c29100491b8633386e09d4f0d948ba919305261592132c86107060992751c7e105913a7e32282c89c7f1ab471f40d981b209b210dc41d083e086a1f5d19307d60d1274dc37906ea2b12746c3771d193a5e8c2831a9d2306c40ff4e8d86ea2f42744c2930689399e1b28e669d0b36849024e81a2d60e8273ec01f027939e602f876a9ce306e41224e678486399615483449cc321343274e5d8c263966297839b0e5d394608881669c93189c2b24e458552092271fc6a70ac938ee10985e69c6f0dd48c34e358eca0e92718c37902e138b631285e69c570e4c1a24e23824e147c0b74e1f8d420bca70dc28f1b8d1a8634b86a10ac9385610782429c17143c9a34df78dde47aa6fac5911c2937ae1a7935c9bcf0fe49144ddf86a24c626ebc05725c1374e2c78fa89af319a46bc44718ad611c219dc5730675373e292903c9b970d4c7cd4dc786ca44fa6e1c1ed1c7d1ede027929e83b31b640ec447d80aa4822146c3c10f6d08361e0847c833f067c146419d833a083220dc3bf08351d660ce87589b330d5c6cc4d6d8a4a35b26afc3811abd20861ad88209b7f01748a940878b46021a380c3590e0136ee0f291f29b6f1b1489845cf8b02173a6d8c0471fbd36b61b193209b53144499f40cb83ee032a6d2c4112169367e0238fb09b370e1c8b488790a4a35b40b78675022e12ba6ccc4fd262d365627e92f7262d364627e83a5230a4c5a6c6d1c70c6a09026c2c10f02cd35e6147811126f535c6292886b10ee45a443c876502e24c9c12b91d69adb0e1c38c4d6586b613fc3c4886d02be44443f84d5f8a3a3c7266bc51d06f619ec997831a965f14a41ca872a963719a42494b1786ca054c059917709b6059a586c11d22b52c2643c871b0e2e13441688548941b147c08f816e921303040b84907872209a2482c52f07361caa443c3651e9e0b0a425c365061a06c47a7913e904313fc0b0481d8c0a30b23d5c5230e561c9c1b9861320f205c23d0c69925111dae1cd92208b9f00fc11f81c685c710dc22184f085c30b8c18e82e082db148c22e816c8abf013c66b4541898e131425f8cde89d7169c31444718b1a1b042db433b853e06ba0ccd30503a9049636385b682471984386404980ca036a013c125004e01242e7847102464a8c6bc41238092009c19d8d7d0246357c6b8819907e221ec6b64471804e01246c08d710246357c2e78199024a054c0ac84711ada094c8f987ab088e1f1c13e80be88e301042e7433b8092157a091c0270a820126024805f0ed501263d0805900e6018403180ef09ca13ac2568335067e09a41f78199024a18d40248edf08e238b424d8b1a809301241f78199024a0fc41fe8ddf1b6239e477180810676048c77547a18332016419f84e5066a13ac0aa806300ea01840398269095a2c549058e231c3e094c6e54595816e181a2afc02701da173a238c4711d45150606f85ce849703a40fd40e182ae05644718024804f04943d080e10496009c4769388849701b4125800900ce2414078424b81c20fbc31a812481c3049401387a111da03842af8541024a009c12592990fc1092e2af80e11cf2013c1258541024a009c0cc8e51005a01c43b386311fe63bac2ee859f1041157e2a08027254604922a0c00900da157c6dd8009009203841258027033204946d8833b005201c43b386310a81157e004804901c2092c0138199024a101c6d8802900e21d9c31885410b3e20740328e791c563bcc97992af1de115060248eeb1fe639e2070c02701c200a40158541257e366c9658dac8a83049401387a101c223b4016824b0332150400080df109621ec7224541824a1e840a981590abd03863d08027024a23b444385410496066406f859507a648ac6b28d9101c239f2443c0270b3e04942ee854110430cfc19a862d102b037c134427d843a09f22a0c009024a009c2a0881d00ca167c2ee8051033201c43b392170c6218b4314824d22a6387c40a8e910e3e3a5a40ec59f0bba484a2a0c051033201c43b386310496150402880710ece485c318800900ca16541ed881d1fe6126c70f481d80a201c43b39217001216541ed80650c623a2494a8e368b2b16542ce8e888a830f4c6c2937522a50cee00e85750bba) (ReplayFast.packedGroup 6 0x1e4e3c9816e855f0abc732518d8de60a3c8c65431a86250cc0f081ed1ed550ce7af81e7210150c685390db03be3e12a17c4c509862ccaa16d0cf1ee6079c879542b8af649f2a14c34b069e245a658c4f709ea32c2a13d169240950961b381531d57464c7558344a8471f9429a54218a3214d28c1c34f2305507e28c8379283b14d43c98170a6db36840b84e7d803239f285ac1b121691f0643c9169041e0e443e042db8706054416d46558caa4db2a0dcd99230a4b829dcc509277150661c18a0ca7cf16a42564d8986b61e2443688211b1202549f3541789fa372a16dd1690fa615240b5825905b5505623f8d9aa8270a149fb53fb86fe4fea2c2c5850ce550461838179120d071e2c081c69fe30c347f851eb873647ac138813ca7330dd49cc540f834a008c00e813905f5197e300865f0e154a1e1bf9286a81b457c6af53ada2e2486a928c12724a1361608e93ac8173142c1b580b91b09502e2969282a7470e449d15409969e06a45d54ffd8702149408e8ffd02dd501e3518138a7a70e249e9540586c6048aa01c26121b150061a482a49e371914a0044d1869e1bfa16ec87905ba134478d54018cea1b7a9ffc24f05b519062d48640a7fb44fc33e93fb8f2e4fe63eb9150a7ef08241a88770a2a30a148a840078ab6001a9fac30724bd3f961c883870a4a497c7f282f284671ee43b8829d04654c7e6a0931f175520761b6881c9d2f3a5c6e553f386da194c38653f186da0d129f7c30705e54fb62c08606a7d7023c211526987361bcc0aa919324d246ba9f4c69b250549a62fd9268a7cf17a412251a9a352372a3c7c2850f1d4e161a98105270a372a9f2c62d1cb14f8e9b5870aa7430e2c1af93a0a6430e1c99053e1852e0bca9efc39123414c5e1bd9316a60b0e5c2ae85610c524c129eec55d0ac218a29edd16910f21f029ecc349279d0b7614282dca2e745cc3f880ff27614f5e7bc8dcaa7ab06840fe53d3860a0eea091c509024548ae9158d42a7831cfc9e040bb836602ec122522ba45630329e8c12124a10b76377867d05b94e9e9d387e6a79f0dec1d253cd8d1246229e5c37506f632529e4c7a1277f14349df533b83fa4cec10152ab84064aac13653c78c7e1ad29e2c5090e194f0e8d4815ca7830c3c1dd53bf8bfe197c3844717872a1c5a311c50d185a1c342fc85ff0c454ef61c4830307754eee2d18564a773198438453b78e6247aa94fc393253d4c3e483826d06724c3a9dac5c704054ece1c8830327661e6c4408d6d264e19d43099336a7670c0c1c385251e4e05bc060811704cf099c48353b18c8a45b29d7c3890e721a7486053ad86fe45a40b580c104d1099e19c925e811b099c046533b80724cea9ced39d272d49461c0868924a2357a9d5c37907414e962c093a4a753195472b53a7a2d23c9a9d2c03903894e8e8b4887905320ce43e053a1841e466443e87950f814e7e0828438a73b1e4443b918aa73719143715399a6b24622332c6650caa39229cbc4ff1b954d669ac83a0a72b1fa4888519986b613fc3c4886d23311f061c387c0a7271e1c6e5538f806e0452711c37f1c454e2e2a88672a33320848cc86fea7131e240af53858f164dfe3e882a0a50f049c28f82df250e05ba9bec7d10f2d4dee2bb867284bb09742a4537987160eea9bbd1a905494dd63f884ff26e721d41d48dcaa6db19942b2536b848e090c9b4c03f161d4d860f581e91f094d7e9598d98a57f4afc3f3535d869608ca724c6251c9104be097876aa5870da49618710a68f0b1402182c2a67f459c89f532f8a4a0e1c0b7532386d219bc28487109e4f0e1c7935321874a45ac89f531f8be63422874c64521d14c6630980c104d906f6097925e821b04340de82c6a62f3fac38d530f8e3e0bca982c1a304d54c0692f806504d94be6295872ea5eb43d484982311f71407699383870a4a4072979c1ed1ee54ac616092d303854a2614786671c3d0b4e37b92b084df1564304420790f24a24377837f02a245a443c8f2705a603042a4820704dd4ba6097812900494a96283916c85a70e042928d6d05a605ba744c6f51d111f261b486630f91473e28391ce811b023495252e78cc61cc46d452e186960e9a778c66f1de1454e1c99152a5bf26ac01252c98cd2142c96452dd90d61bfa14cc525070e45a443c8298a5b70e5498f52d38582161416252cd87260bca715c28f1c554b26088916ca5870b0c2c08ec09ffb1e5c3c2814a8437086c1a24fe19ffa08c47f052bf90f235b20e7c37b074d07360e781cd261d0b761be88790fa60b742a452af8e7247aa954c52d03014a9e34e82f4a54745c43f8529f8a5a04cc0c052378b521ad2869c37d070a325284cc59f246d3de68c283a49ebb3d7484c90d31ef13d767ae81e703da41fa94cc06101f549a648292690f6148e67bf90d903be4282154c365055248e27aecf5d03c23da201ac365037200d294ac3650cda18043854fe58cea045c7f2529183de078c86d52898c264c9a92dc35b22e5195e24286950cae190a92cc7b11cb21b4c3a74fdf870e14947ef93269ecf3e640f58f66a4130e1c904524b851e0bc273cc0611cf148ee7bf90310286419a91cc2390689487e90f85cb246f1684397522f8b421ad2915c61f1a4910e61ad843922e548a61568344a44f1f4c3c35221851e484e34e82f2a417018409e4035806a)) (q (ReplayFast.packedGroup 6 0x3d3c0fa94931b063a0c0278ea903b613ac7878ff30f5e2dd493d821d00e200ac707914d856a367a275cf4f03ea3be4a5f8e8303b61bdc37994c509d652640fa8ee50b3a3aa4a498d83009e076c0d085a51e26206471980470e92525c8a687668967125416684b28e930194014802b1b721d2470754c59d063aa437b8341066e1bcc1348de90c6621ec2d38ee4a9871bdc1a083370de6169c3da82690c6552fe7a781f52926360ca608f4f03ea3a0ca498d8303b6136c27494bb1b3e0adc15a8492a97b3d3c0fa8e832926360c0ed830d297a38cca5f8d9f297653061fc8ee4a97f0c340fa94931b06076c6cf94bb1dca2064a5f8f12a97b3d3c18681f52926360c0ed94bc9c1b3a0c0278ea91c1a3c3aa5ecd9f297a52fe3698f14a97b3a0ca5d8ee529323c4c2d594bd1b7200a46f354bda9763b94a4c8589008e0684076804f1d521bcc77c83f510f637a40328089004a03dc707802b00e21d9c318927303a952eea4c85a71e1e08740278b751d5152e637a86f30d661ad424a82cd218952de33d8f30a18b431491f53bb8dee1bd49dd4d9d805200ac6ce514d8c62485c7f381d5229a0f6a7a7d49329323d3c76194a18b46080a7a7d499292635dc0ed83d31e9e3b242d0859f1d3a3b64a5087af296b1ff435c54b384aa2f9a7a7d4931e9d52c62d39498a95f15a42d954ad85b238a2a50ce771d9e52847f954a387ee3b0aa49d49303e6528c1fe80ef1d8d52ae3628ed8a9532ebc6098277198d529e17c8246a94b03bc78354a383e607dc764549d8dee1bcca4e549383e607dca498ec8a9433b0c02e8e76a93f33a466c846719a9524e07181f329263a743188e771b763772a4ec5a70c65524e0f98e9d106e07cc0fb81db29263b22a4cc6f70dea06842c38564a9271bdc276834309c6136c0d094930b0e1904a4c5493a9261bdc37a81a10b0e15942d294999db21b142dd54939d863b3c2c785b50ad239dc42d8ecd094e3b1a824d0491bc237544158df0a093485c3188dbb1d16412473d548986c652229b4c1e500ba066298ac05503ca094c0cc52d18b06521a94ec5910b6d06662c88198a2670de41a4828507420b6c3f34ea78de63a9a842c3690a0a4c525fdc2b726d11fde1b291751f4618b223ec061253903962bc85a10fee0fbc2e687f70daa1b441f780e51f160fe4891883f292503960ed8fd103ee448c85690fd21be0fc42ce9125094e49c48978fc5035a1e7c318847d01ca40023fbc6d50d9a1b4489990851f1636947e891230fee41c403092d103b607dc85690fd21be15cca4c80f7293a3f145fd879f0c62485c7f3923f059a1254905549d9fa2448c93880dd224a21ec80054998a0e44cc81d92ef22da00cc241813d0f3e4bc616686311fcd4b46030841125a11fde36886d5210a3e2c7e891230af21b3489984110b42173424d81db03ee42b487e90df0ae6167491f87f70ffe47149868bfb08fa3f1406e9000a10b1b4436a94930daa1b448429123080e20fa842c6d10daa437c36a86d1210a1d9c3189217247e12542ce86d50da243f40f1847d1fce36fc9789000a10b0144a4c87ff210a44949388fc521fa52560149494a10b48fc24a9085200201940ba814924ba40eaa4cc59d261a5264800949b903643f2847c02d211d5266032930d02ea52640f190fca93305247f3903b059a46e2a4bc04f292b078c0385493828e41c291fc59d247d4bde97b915ca923018c03e548f8f12496a7f5cfeb2615508e28b942326155026a048c5aa91b149c8964f879f0e43d40f490a8a91702dc12254898e821c32a43c50122d939161b283391c894ace92d92b302dd52166e592b314194f4614293d0a74f4e9c18d54838a2e0d3c1bd8535290338d4416547f8e7e4ca2a3ec66328b54f2639893b9120a17e49e454058e7e5012394c3990e5151ee2d183e48bcf17e42f354798bfe19ac388547786920e92a3ac7350f8548861a9815e9f9f0c049104d5d80ae35725c1c34d1705197e1b6865e9c5b085c7164d79870a3f3a19dc3671af100ce019833aa6a30d4c9a85473867e009c2f4832d048d1db60f3876c96130e0458440c780a6031a929c38124a520d602e8834a8e30ba49a25469869a51a2871c1eb03ba438a6b8c3771ae12f5e1bd837706ea2f5aa37c4c509722e92a36c3590df951ae1ab816097070d5c5c154699ef20582a33d19b102151961bc8a0ca2cb3594410833922c9518e1bc8862a8c3209429a47938f2614d2a2fc4c5098633e2a2ec4e709b2124aa2dc3690e21508ea118880a8b3145c985545786620c9c16154558a2e0dec8fe544983425122a29c5110e2151467ae82af1d5235cca27c1e71ce551361bd8df6a85b50b474e4b8386b62e0a728c3671ca11fee24187fa8283120c0a05437852650da715c1551c5536461ab8d90a85b35dc0f78ec89f0b3e14a16544b869a0582a24c1a30485073e1a781cea88f200434854458bd2009a7e6c22b04523f32a21c5770af60b0aa20d16b25c150fe1bd91829b2b0d5c13d8d94a5230da49a487109f0b4a447c281e51ed53e169488f84a87b06840fd543b87a2005c2b24e239c4625e2058c0b100491fee14887fa9c23154470846718ce20b0aa1cc4f709f213d453554378cba395aa1ac4c50972130c6715433864e1cba9f0c33101f91a9e1ca86a727c139961a783a4944b0d341a5834f1449) (q (ReplayFast.packedGroup 6 0x422ca4b4b5b86820cdc37982690c5d2d562dd8dae9527015c22791f4903f485c31883bd03363f9c91f86850d121d4c5ad85eb167d0be617c8b548ff303a412347af8dee1bc49f6477590b63c5a3aec4991d251ae637886f30e89183e37886f3077214f43a545bb808649021fdccd90c3e33d2075c341065e03aa17cc5bd0ac9074e1f791c70c1e16ec01f80430af6070c0e982f907de0d0419783fb0c8319046bd83ff1dc1183e2dd83ef007e183c2e8464187f20fc46bf460f807e03d42fbc4db09d22c6a2ddc5bb03a60be4a608d828b770be40e9827d07de12d601f8341065e36c48e383fb816e2a4a13ed2251afe0fec77040eb81d6091a0e9c0ef04fa0be401f8db12932087419b834100be09a403086f30c5e074c7708de11cf63a8477684530969074e19b834104d21bcc31781d3094238847128e2f1b9a113c25ac25317f912862718337068209a4379862f03020cf427484a11d5237647398eb10b420bec25a85f689431bcc31784a11cfe3754745844f04ae2ff2250c4e30de618bc19b8181094237946f885b384aa11345fe44a18de618bc2718337067a13a412985851e1e3c042d0844f05f612d4250458584a611645fe41d387e63a946f28e7f03a63c0213ec3ef04f90be61f78585024a0be22cdc255163d049601f81248b0b100c259c09f1d0600fc6d88ea903c652ea17cc3ef013e360c1fe8d7f007e36c42c38341065e376ca53427d807e1fe20e9c1e500aa2dd20b1c25716cd049603187f8813f06842bd93ba807f524c0928d6f1e9e39cc01f81db0dee0d042768343065e138c19b84db0342161ca4c81d31cf619042d38e9304d601fc73f8ddb252e091c6cf82b7061a0c2474786c1295101fe20094990b4e3a2c27181a10b0e136c37b84ed0686190474980470d8a479441c8775028e05247108dfb01ee01a415a811523a2367c0ad816300fe08746d38029013d074ea4c8047292604946b78f4f007e07d40ed83d300a20fec0e984131cfe1eb42268e8b0b4a3a4c362926f0d71074e09281db007e39cca498d6f07f60f4ca4c81d3005637ec2488e8f0ad6207c41b92170d723a4c2d280e72091074e09281db1e9e00fc73994931ade0fec028949903ea1bd43788de700e2210c749927b1d0e169441e843d1d16207c70891e51d1e3a443ae4125807e524c092827d1af60fdc0929493007e076c25988370c6235cc13e8d7b00ba3fcc6c58dbf049a0be42d28d9324ea359c2c88dbb1ac2074c1669217214648fa17cc6f70de618ca13ed4b1024a524c6c594931e9e04946b981db0966095417c830d10761f1c13e8d9e85f3076ca49803f0b2204947a78d73096620dc31881d3059a166c90b85850b7635ec2d983ef07fa35fc6b482f88b67526416685cf1b2635cc1a083370b4e09ac6c585b304aa0f7c5f445cf8dea1bcc91b45bb8de601741fb929b247e4ad46c945b39ae60d0419b86f304d6362c12a8c1b0d12301a0e9c1d31fce093412a8d7b293a362a2cdd4931e9e04942cd803e8967524c7a78125007e12cc2cdc6bf0b0a1b1c6c745858dea1bc42cd44b3807e076c2dd8125292600fc2c881db07de16cc2b48d871ad20ff46bf4125807e04942598631106e3d3c0ed85850b9e207c75a45cf9e9e00fc25987af24f618c441b812507f6161402781db292a37d440f8dc50c1e173c78c45858dea1bc42c24125896618c441b803f0b223d3c0ed86f50de204943a48585856e161424886d9029238623a4c5870dee13b41a184e309b60684707856b0e923bbc20086410b761b14796412588c61bd437881250e920adc2c286bf080616ea092c5910dea1bc409282b70b0a1afc2d941258b22385c6ed8d691dde0fbc0924e1785f20fbc2028df51dd10be62c38341065e136c27482f90926091c8a64e0f9c1e10042da4e0f8dee13b41a184e309b63b84781864123c63c12259c03f080612ca706cea51b763fcc7808ee10f6a37923a4c5690ad63c647818ddb1ddd12ce01f8f4f03b61bdc27686f50686138c26d86f10342161c25987491036190475c84711d6a0adc2c286d91d7d206e3a48ea1103e3ad424887b7829238023a4d499106e485c3a48eb10b4e169475086b91d711d263db8dd9107a49ec02780710052037c6d544b3809e00fc2c88f4f03ea076c7f984b30e920adc15a8f251c2e15ac01587fd8b6a42f4a4b4749809e3fcc6dd8df10b0e164495082cd0dee13b41a184e309b61bcc0d087fd1e5219047768819292a37042e78f171bea20dc90b923f024238e4032874890331d9c93d9217107a48fc2dd84950d7e1ada3fec04f1fe636ec6f894990dea1bc433a92750b5638e403387491b82525493d883d08e216ec792875d8d7e16123a4c04f0b9e022478b91d11bea03dc41e8e1724f64b3a307c5870dee1bc415b81b11e323714223860e896712cc01f459b856e1612259c55f03a30934379862e807f3d3c0fa949303b606847548d831d0652f4a5f803f008e52642c485a70b4a3b9478988191c6652d43d7881b1bd21d2402786f70de60744789859b03aa4a8412686330b4e3b9425984eb8ffe1dbca4b44b3896648fa0e8c6f70dea1bcc2d291970c660b3412681d0807f13aca5f8f4f03ea524c6c181db1d06013c7548f0f1fe61ebc93d94951b7200fc3fe85970342161c94b8ee51caa11643ae8de91c661d2470644eba97e) (ReplayFast.packedGroup 6 0x39861158fb49cab428471cd0c903ca4242719c3811bed38be39a881c9c4300f41214e1786d24c4a709c357045e0582708c3630e6a0eea707c349222138261b781229bf745ac9b84df5860e0bda6f8c739071e36761ae8d9c9bb71ce49e94dd7873e0652413c805104d37361ea845a9b83119c29a4daf873609c26d3c3832909367618583ba9b2709dc132c209018a09926c7c0b51ca135ee8b893708e034dc48b887009acf143c05a816697f70d247794b5586de059a5a4c399234116c617e85b0952f0d3c779485b8166394240dc35d1035213e1b482c4908f0a3c1ca92a690770a1433f9286906b19f40e490dc9053427484681e31ec9207e8c2815e90370a3c17e82c490330d3c88847fd869a48623fcc38905e11f8618681b1058d1f1e08b867509611ede1ca8fce8f5f045c8ad47a98a524bfa3c9c1f703891dd628285290e6614fa3aec52709551d2629384ac8d8f440c84a82311f751b061c592228bef0e5498745bb8a5613c22dac51906fe1e4a2d9c365036242248c044b38966496a2cdd4671b3108361068e608b131914786458581fe496a25ac35b0f1221b489888208967466c6f744718c8a03fc786440f8db619ca206c55125710afe025840100e10a26028802d152d079e0408dd6835b08a40188429035a48349c841d3848a2e320e8c46b08d233fa092c9c311a20314495409f9a7e2d3c2d78ce8807f1414a44403d807a027c763803f01ea161c26d84e9051103ae34f84aa813f00fc07a809f056e0afc7038125007e36c425380ea824b05246bb409f807e027c2c385bb09b613a4249409fa93200fc07a829b03a612d4207840d080a35dc7648ed31d861b1c2b5805103a23b642d28ecf1cee20a474e403d813e049403f9499007a16942d4812503a63a7473b8ec310b63b3a01ec125013e16b4a4c803f01ea074c27184e923b600f40f394ab16922ccc1ef84aa85030d6c8c38dee83cf049404f807f83ce3a7201ec125013e526401e807f08e200f40928281013d11c624a84b308e10a060f38eb080ff169c0f382f8807b027c09294ab007e03d42d691db00fe0a040e98b3308120f0c3d7803c824b01fc2c3803f09b613a409244b380fe1286204923288e3184c04f85ad0b56526201ecee9093200f21eec30123b50d0e77684991e510be675084991d71079e0f28e7683a318dc94d884f0c9d027e03f803f0b0e136c274809f024b1d5c3fe409f80fe027c2088ec8813f01fc04f9499007e03d402381251d86118c0e8847d00fa017c2508e2883a30cbc19e82c50cd21744764412580fe027c01f80f50b0e011c1a083370b7601f402f826916b604947418ea91dca37a42c28f0e824b17dc2e8409f8812049203fc587007e074417c85bb013e01fc25994990b12074c7728e090b3e00ac7508eed1b5e39ea03fc09f007e161c17c85bb01ea0adc0e881d300fe3bbc704856b00563a840f38e7a80ff16b404f82f9007e03d41a1807f293200fc07a809f0b5a0d0c17c82b703a20a04231858903a6013c2cd807124f620f43a4409f807e03d417c82b703a236c410e949903a635ec6c7809f0b4e35cc6c18d6f1b161b1c0f28d6707b90be617c8d76889b056c0ca42f983a20a0401f8ecd0fc23b0ca4c858903a6169c2388e9d1d9e36bc73b4289856e1ff20e8d49903a20a2417c8ea91d3a4b2c3db42f983a652640e882890502162401f86f305f2167c7858e830fc211c49398d6085f30be47418e77259605246fd42f9850252642c3803f03a61bdc37a81a103c6216c78b8f0f0fc216842268f29005220d417c8b3085130d0419b8d731ade360c2cf826b0b66362a0e8c1d303a20a246b98d6f1b16079442d42898b5a0f4ca4c85ab050200fc07a81d30de601441a182890b6a01c4014844d0fc21dd475645b58ece4bc440c444d9b56216c6e04289850200fc7438e8b0fc21ea46d341d18b5a0a04a4c803f01ea1694226834303a23a1c74987e108e2379a0e8c03f01ea16b41a1805107a60a040e9859b03a20a2440d41d183a60744a4b459b8b0e00fc01584710fc2384c2dd8ecc83a31d9c31881d11b7d11c62c3803f00522d546ce444da932169401f80f50536074c6b98d6f1b2607946bb82b71b1e18dc36084710ad63fb2140d499007e0a043ae87c70b3611346bd459b9ae6360c1a083370b4e35bc6c5826b03ca166a226c03f1b6217a41a0832f048e074ca4c82810eba1f1c6c185691ae6162437886f307a635bc22681e50b4a16d46c98837016e207a3e3c03f1b6217a41a0832f0ff11d7601f8db10bd20d041978247050252642c481d3013e167c22680b71b4911366bd8d731b1635bc2eb844d04aa211c72a428180da17a4231803f1b620874a4c828109661d742098bfa8ebb138c274859f0b4212ac3e3875d10763a8475c844d0932347a3aec4e309d212ac73d844d0eba347a41dc04f03c62dd23e3c4e309d212ac7588eed1e523a2c0f18499168d0a0603685e908c600fc6d8821d293203d40e985ad0ad22fec20985a70b5a16241a083370de21bcc1a1826b16b22d5c2da8b41163e20ec30f83851af21f1c758888305021d947324bfb8b0e074c01f84ed09b613a48e38b31089250b45fd8dc58b764bba3fec5bb09250d0e036834106860cdca1681ef28a1079e0f385910ff936be12a8d609ad307bca274d6784aa35ba6b0c1e3009e)))) (q (q (ReplayFast.packedGroup 6 0x93413582690c2603043da805704563c2c7748e870ada4da202bcb91203a2a6a028c1d50056012c0eb805f011200ec6dd80e303ca074c028805704a621ec5af822b1dd1015e7418e7b00ae113c3d640518de60fa42d380510d663a2a0f2cdd503ca1c8402841e583ae1bcc6f48dd51bda37842b6822b00ba06645c88a9b21462e2202fc08903aa00ac025834109c60cdc379806100be060413481d700e62a520ebc1eb03ba3a0a0e9cef91cfe15b498a408983aa00ac025803b1b761bdc1a084ed066e136c37980e901c6112413483d10aa218cc02880891d05058e45d88bf04ea22f206ec4db09d2491a044c3fd1cfd0146028808916ce2ff40fc822b08a637b2044c4ed09c6136c274825326cd01460e98f0102c63792025cdbb007a000472d83fd09d213b401e84e309b6396c02891e11cbe15a41a083371c8e4c546e887b50096075c0fc4051807a0144038c1e51c8d014601e800107e6397c2b48dd3106e485c5498dd10096037458a404b807a397c00084ed09b603742248da308522e1a015cdbb03aa00f4025802b1be601440008e5b165635aa028c03d00a209f40f5807080a33be47858d831dca15c40f483f5051100ae6dd86f70de2358401e81d30fea00ac72f8f0b1b863ba2015c7f5162a010401e822b1cb6394c20081ef0ad2374c2c78051108620dc3d6802b089e37e46e8808903fe391c47483c522de3872025c1d5007a37cc02587f50f3e396c1158f0a8feb00f46b5822b1b0d1e7e0ea8df30096074c20081ef007a07fc59841d39d8e3bf2025c3d3007a012c0e980011afe07ac016879f1025074e025803d1b76074c6b581eb03fe2c4a0e9c03d080207bc038c1ff1615012e0e98df3007a396c77c8f0b1b0615c40f4802d242a1e9493d804b01be37a2025c03d1cb600b40f4804b07fe01c20e9cdf31b7613b426d8449162a074c77c8f0b22f236e20e9cdf30fea2c5401e83fd03a52c5601e8db5162a397a6dac22b045236f23fac3d3007a00046bf8db503d61fd43cfc79f0c6239fc0278e0c9be736ec37b86f11ac315fc304402984aa00a46b04dbb807a0d0419782410c6a38826c5c0e9048135be0c78a5e965710045c64b15845e368a54aca95166e2c548518b2a894f00f46b78d6b1b16361c11584a69b2f07740f48d6e907f00f47398e4b03be35ca0eac1d500090d0e01e8341065e090c27484e309563ac46c5834303f20fe45c5482b9a3e301430f8d368d670fec5f341f9807a398c1158f1683ab1bc437986dd07721d1a002d107000906167378e9903ba3afa002c0051e2a061477a8edd09c613a40ea86b30daa20fc255882b07f2365c0fc8b23807649e24cdc1f90ba120ae7218f31066e0cf41fc8d971d320bec0fc82d916451ace0ea80051e2a17440028f15030a3bd476e81f907f2365a2c6c6f50de6168435941d59d323b740c28ef5000a3c540ea883f0dee1bd4379858d1e56167c2bc85651056268241fc6d509323cc2415c4950dea1bcc35994b7133516363098341066e3afc0ebc26b296507560c28ef503aa3cac0eb87ff261a3a6402e8ff31d7d075e91f8e9883ab001478a81851dea3b7437b86f50b3e0754474914c83ab00f473781f91d32365c75f923f005a13aa002ce99030a3bd40028f2b07ee00f4737856d03a900160c28ef51d320fdc01e8e6f0ada078402e81d71e624e34002929a83af017401e8e6f03c20fdc2c7856d0b4a52e435f929d03ae20dc1669217222d129e12a8b6683ab20ac75f4185a20e07542d18f15030a100c1fe94a51b2d061641f81d50b461634034803d1cde3c542b68e991e624e340c28839106e365c8e28631094d16367988f150d8a3a642718337067a13a472184af05f6127416c8c8b028a459c36f41d5907e3cc401e8e6f22e23c542b681d5271a20dc318858d1c8649d474c458d907e3cc48b88f15007a39bc2b681d5271a20dc3188839238a01a42538d971d32061601e8e6f1e623c542b6938d1072471401681af053620dc318858d1dba013c0a492a11c320b3424880450c2246e436f81850625129e01e8e6f1d323afc6dd87f51be603746e441d5907e3cc48b88f150d8a163420183fd1b2e3c1c0318721094e0b2c7958f231be652bc41b8e990c62098402a81d4a2e31bdc37a857924860fa241fc5a9107e4bac6cb483f907e051c7215167892238628aac6f50de648ba8a6c5790ac9445e2d286f50de6465c35e849507b60fdc0728f14a20f3afc01e8e6f03ba3a62881c38f25f11c9639286b29fd30ce419582c08163011c6d8877f1fd102b605480b0814b02b405250ef802a49aa0e8c1d119a9436e3538e4888d711ac2338cd8a17b03fc8ae50a39af2459c43050958eca42461a69110a11b1f9c9b8508ba3f63f3a844c0d7072e46ca3e3d16910f2456c3e3930aa1030dec7324781872e1e02824c6a31be93fb629487269f9f0d349e74fbb872a1cb2782c3891e093ed617e91d89c230e3c7084f659ffe500c88a4f4f87164682796d15521de095488b4f298166090278cc11d0b693c4e07f815e9e1f1cd44244f0585fa42e2781c38714193bbe27b946c9ddb0ee48794ee187720812749d2631d2607ac0ee90da9d9f0d8c9e04ecd846208a48834ec7807a00041158ea49c430d0471041e3a102424c0f18f5e9d27433c0f090f29d1f035c94f4e819d0251922d8c35d0b61) (ReplayFast.packedGroup 6 0x9ec379815517a645d45bb4187873e11fc26a85070a0212bc2558c7b191e1d2c08b83d31906145423384170a6a208c8b4880722b6116c72e8ac682cb13dc37291db0c8a30840f290788117142c9648c2108fe054c1a7896102ca1b64369808b22da21ac43b810f030e201c3b28c9b28ee4dc4379852b0e6e0dcc56384f1095e12ac647872f082a4d3c1e98613083e320c63d851508ce116a0b2d2c9184211fc4b08187193614ac39b869b02ca323c25784ab10d621dc08b806922d21d948ad9477158e0ddc72c8bd30b4e19941f484070dc9059623f815312c21bcc29587370d3613c425784ab191e01a427b90790c8a45b4372810f236a107c91a408b88fe054c1a789610db21b4c8b6818719361bcc295873709e212bc2558c8f00d213dc8da91b90dfe108420f808b1cb217a463d85a710220594316919116ed061e23f834f0df20e7c389837b0e960e9429387e71b36061c563442b898631d464183c318f613d423384170a6a209c215458b8a561c9a2bac37b0ae30d242b4c4ff27ad157e28285270a7e4ee43309487225a01146f145458f1221b492d917b0df913ae39983690e1908f629485050e560fd43964239847208f41a244db8a0214fc26f84a78e46124a23ec087068511062ce84eb118d10fe294862e887319bc8b644018ab20c0414785511c3d0fee1b693f30cbe46bc2fd856487eb16948fb91ae87e71a7459743db80ce0f9a1e2c5dd0b4e15921a1c52700050be62ef808b08450bae0fa942a85af0fa42ac8422857f018c2a2407f80721e4a02ed4ad1ced00ae07b92fa800b0014015805d00fe100c6bb427d869e38dc83c407f800a16b4015803d00ba080403f8b3083cb21d41d4935080e3220c3b2911080bb00142d6802b007a01fc0fe8b310076017401e85ad03fa138c27481e500e252442564071807a0cf401d8dbb066e0bc42d681fd00fe1bdc37a86f10de61af42a883d10c1209f421f807084fb13b426d908283cb13a427184af2466528a038c05f1625017601e85ad03fa2c8a02bc6cb05d5001602b805d000a00ac0f2857900e1066615f8d7680e31bd437b8071033215742e641998dea1bdc03890470da21bc49dd8dbb03323a746dd8341066e09ac37a86f700e2129c13e864124e2017c58982bf807a07a4727427d86820cdc13586f317ce3b0c1fd834280e350f403841e580560792105c1930e89079601e81fb0ba1075636b937a83a700f47278ed3053e381a0ccc5750c11017e01e8b151c9636ac1188eac80bb015c00281990a7a017c015805d067a0cdc17986d10b1a04b40308341065e00f407482410dee13b426d86f101c6074c2ab8609089236920e9c34109da024c4324199800a017c015805d067a0cdc17986d10d71017627184e900ba06640e986bb23fe12ac0c4813a83a7066437886f303261d1a0ccc0610dee1bd40cc81d300fa16fc2e1818b01ba15920e9c18b24d9066637b86f50de21bcc0cc926d03121d2a0ccc06100fa16fc2e1874b0aca062406ec023026d017e0158005066e0cf402f82f100b9017e071805e8113077473b405f89c613a4257802b00bd01c62df885e80bf0cdc19e82f11c520d0419b82691db2377474e8e77093a094c3e2405d8da2455202bc02b1d91013e027908e806700f40f58070805700ac3078004805700f4015805d006615b4725403381ba0014015805700ba35a40cc8e73059a00f43758033088220e441b91c50c62485c2af837d0772017c7348d59005a06bc409828527ee1f540a382de80bf00f437986d301121adc24a923f1ca600b48e1403380ba00ac0ea805701ba35a40cc8e7300be00f4379803310724a7433e81e48067082c019805d005639cc2c8819b238a074c418420b83aa015c02e80dd1ad2017c01e81ff11d500ce002802b03aa00cc02b805d01ba35a40cc8e7305a20b5c2c886eb0de21bcc31b86770d0616dc67c8cfb166e20dc36c830f0c62355c7928ca50abe096c1a781f9a43a0e8a0e9c00500560754019805700ba03746b481991ce6017c01e86f303a607960ff8b3683a7164401e86eb0cfa16dc41b883d0c6249ec2af861704163c047318d55005a06bc40982bf06a21db20ccc00503aa00ac0198eb101ba017402b802b007a06640158e728333013c725858b254218c441b929281bb017c0158d7281131b4c2e7405f80ba015c00281d5005600cc071803d1ce6392c7588dd90ada078413080550331017601581d51d51015e0ea802b1d5200ac1fe8ea480673aa475283fd1d5200f47258e7303c23a9437a803329863a8402b90c5092a3d8c17c40579d523a9401980570dea1bcc16691970d8a3ae202bc0331d5200f4725856d1ce607842c886f3166633e42db81ff106e18c490b8057204a3a8202bc6f500ba0f6c7f384950d123d8c75c40339d5200f4725856d1ce607842c886130d7e1b6436985b71d6a3ae441c8837238a18c401992751c02389407b8057006e11f4030830d060e4bb409b4057907a49ec41b863110724714754803d1c9615b473981e11aa21bac3788d7303fe00b42af8b35057e204c0d7820906b21db2015c6f70de236ec6b0802a80a313fca34404ba3720bfc308402b80560224025803b00da36ec27684e3066e136c37880e3030203a40c1811708922c5450c80dd171e03fc21c404b81120754015804b1b760d0419b86f300a2)) (q (ReplayFast.packedGroup 6 0x3dcc0ef90ce8f2706840f18023002e04540d481dd03d21e4c7a148439086214c1b0835d115a064c42f89e700f6130c4ce485f90be21ee27f8865a6e637ba42fc07b032624f4261894690870684421885391ee0d8444684ff06ba23941d98189032622ec4788dcb0a321e1c3c8916910ee48148c588e70eb223d2421c3b303f520f60d181a506be5124a228344907325244f5864913dd20de4f289470c92279a413c60506da5122409c1e903ba3dc23fcc01d0046069409c92cd02791d8e30394488eb3007401181a507121d8c3ac47f59b124e523acc1a50ff1176e39b8dae8b130de41bd88dc84b33c3444b4249834a0e4c09986a305f5080618385c70dc907e60fc818f0316064c1008259020a24ec460825b069a250ca3291690fce092449d83f3222224e212cc8931136222c12d8349049d08060fc818b0326063c12c8893113608044454259820a25220fcc18f0326062c0fc88931136222c1a4820104b6093e77988a684030d2439b853926e23bcc45b87e7282a229a0fcc18f0326062c0118017022a07e41278259130e231427f925b0a021e1c8b482010e6e3c344c58645070e45b4a4289788403096c100897907e628341c3898a84b30d4c0c5825911b615d492d88dd0f121cdc1f987e92222230a12cc35306f2096439b853926e2207c77987e709fe1fd4a0a89d684b30de412c825b13ae521427e84bd136e0f0c4ce425b8a0215842ae85570ac6149c29f847708f250ea12cc3790ae1093e0fc893b1182253c280925b0f0e45a4a3289430b1245b2124cfcf12a50806711895683f31cf42828017004607e429f84df0cc24d0492441f98cc21cf428285610aae1c2494684770c1505fe330916c81070bc40d181a10f6a020c44981f912760dd40bf91930de2393c4a784ff050251a42f480950462092447f417f8402020c3da81f91276224c0118017022a0e6c4a98397123e0d340a7817702f61bbc1ba824f028a40a47e982cf02fd093e377837520a63f6c129825904c20e8458487e684031ed40418023002e04540d1801d034204dc460811d202e41140a48f5301d241741208fa504521e4a0fcc7b50106008c17881a3003a06940fc8345071a04dc460811d076241c20fcc189003a008c09b88c1023a38a2041c083115905fe12c825303f1020e0828023002e1ed408a903b050a008c00b87b5022a0bc435f81a3034a0684409834506e608040bf814f020a0d4c70290212052209c127881f0aea3f3c26487e70fd221e42a487890f9e1c6438d815d28021a0c12d85db0446020c2b9864d10a61d62127c82727a204148148e0506a6053c14283b112f2093c3c387cd1b960a9427993b0849f0ec41b991690a9244fc462839702f6093c491482786e61fd440f83b11315207e1a993d68feb13e427f89e90e7a27fa0bfc20102fe22da100c38f0fe905fe9e888a706e60a142ae8557002e11fc0bf916d290e4bbc26a88ab07a2145c40f8407057e080240fc4ab095a19d408b924e82ff11fc2ae86cb0dae080415f801d004612c4255817f026d08060d094310402223240ac8770eca51da409c4e90de6138c70381d3000a041436588b727a205244538d77081212aa127c259049e3fe23fac39b0fab1cdc0ca47c58a564fa2178c017003a008c0aa81530f6a045417881370f8a1f54460811d1c4d1f56011801d02aa0bc409b81a11cea39347138e0305b20a7c76b8ed10d963b6a3e2c02305e2005c0a987b5022a225c9c3893885e30cd40aa801d0046069417847b5834a068433482c28f5b054c378836f23251e7e48a88ff0c92245a3c9c8ff020a223a3b6c9a7136625c466b89ba85e30bc43b1d40705e51c9e355858a8e471abc2958e571c92479a362c15702b2009411693528cef0e2c1078677102a51ca33bc6c50cee0e2c8ba820f06ba09040dc87231f62034413447238716035491146c58716083c40a46bb8d763bb497990928d774d8485381ef1ebd19de1ae833d007a0b0c1c583bb0de21bcc0c986690e8919066d0816e8c230a3c92f460f86ee179e13b941a8b9f169c23c83e883cb085c2f3408b86f60ddc64d808b17a5061e0c68c71030e39446108349031e323c641851503062b1c9b887ef0fca0794233846918f60f0c63a4187830e063c64784f5016a31ea0c3c18f191e060c563851901662ddc05a8c7b030e14d42338c82830f0634638834b030d17369e78d9b0fcd170e8b588608b6f09dc90d459187ea1caa0f2c1e50a69163e243812b095d163635586a50ac9022e0c58c8f031212e4644808b098a325a045cc8f01160e6426284b9192e09c4644442b86f646f43b18fce882b0d3c97241e589f2292c27b8c9906de131425c8c9719125014091808b811631c20c3c82d0eca060c9b88ac6811711fc0458c990e7a1cc42848661191e326c24984c30a2e03fc63a83c318f613d40b28a4b06de1c442f4842a82cb0d3440f8fce8117022c5258415069e1be423f815b09fe07940c3847d0fd23f3c9b88c9b158e0594a0586d9061a129a23ec78910da45ca20ac6f9073e1b2c34d8c9b0e963f3ca4387e9055703fca4741e583ca1be41cf816519361d2c2ba8c2108fa476a0b2c47f0e6e14ac64784ab098605942038c7483cb2c9427f834f0df20e7c23f86d90da60c440c3849301fe0aac92d87890fd23f3c9b883a50636326c563837306ee) (q (ReplayFast.packedGroup 6 0xe2419381a50342240407088e706120b0c160866f01fe19144b3811104b103861c4838b12420c9c0d281a104ea038418582c31d261b5c87e40e187120e2c4908275064e06940d0818501c20eb41614185834242841d7909281c30e244b28563071e157435a838b124209d40ed896b071a007401181a101c207841d8923921fa446c887867b24ee04dc4ad840b0961038686c83af219d017e015838900be258205fc07b0b91017e05f86f900be00ac1c58389071e15842ae85570ac618ac07086b50ce627cc4968f2d0cfa27aa070c0e102a202fc02f802b06e607e40c2802b071624b20c2c91312920a141aa86ed0ac215742ab856304121f8c43b8eef1d6d038605f805f00560e2c1c4838d06e622f446088c3117e0a1410483590dda06142a4814f01c106161ac87cd054a0414070c18d111502fe015838d11a602fc015838f13e502fe02f802b071602fc47e83890716248448f86ef02a20e3400e8023026e04740708795265d03861c4838b12420a141a883730f9e1dc46ef83ad20b902fe0158389017e03840c2896503260666262895e830b008c1c4801d071a04dc2b1838f0aba1ad41b98185129a19f408e83ad20dd06163778151050a4fdc9fe891481c302fc377815100560e241b980e1280a245ca09894e81c350144b340bf8056149443e83730f2a05c406083730e360ec410f405f80560e2c1c4838f071a0dcc070805f122e27fc4a788db12ce02fc499405f830a00ac1c58389071e0dcc37681d302a2146402f8953123225ac49a835504120a143b887952409017e0e981990056017c1c4838b12420e3400e8023026e04741d6907080bf06140e985190332017c35f802b07120e341b98197003a008c0ea8719264e18dc2c986171292192c09b82f1110a1f7c25c944685e30bc486c82d920cd0bc612a811d20b5087e3098f6504ae09547fb41d583a60614015838911021e6c0ea913f1271075643e878900560e2499f818d26a2225a0e9c199030a13dc376802b07160e241c7838d06e6068445e88c111ba230c45f83590a2e0a1410481d310d61bfc0ea871b10fa4fdc735822b1d75075630f88ca83a721e42a4871b1d76095474a4199876200aa0c2c05f03f200ac1c58389071e0e341b9890f13d223444af892b017e251a070d40500bd02fe14281510dde4fdc3ca913e80bf19140158389071e0e341b98839007e017c48c88ff122a22f4480890f0cfa1efc9fc887e80bf20e42b1802b071e0e242ae86b513d6191419393c5071a0e3c1c4838b0c8a00fc02f83af13e6258428b81a10cfa252476a867d06a2494c87d821f2155017e4f488d112be24ac02f894681130cdc19a847f0a4e0b8a02fc35102a2149410492528057038405f802b03260634489805f002e06840108e6f1d7e08a41158dc9179a3c8a02fc023002e063408a85570ac61bc433983b903a601764a684c5128d00ae070802b061e017402f808911c1017e070805d017e07e4015830f060a017c044c1a10309017e37586f10de6068447288f711f223c4473835509ee0a141c08d5b1cde3afc10f822b0a924b7202ec3b9005702fc070832f077600ac01993d511e500ae2b085570de2182400280170ac606940ea86d10b8e0bcc044805f1d3a066447288e703a63b64015805c833303a40cc40898342238474e80891c9d02fe070832f034a068405f82f106160eec36b82c285e3038419786f10ac2155c0d281a105e20c24a1e82c30582182432280ff022203a402f89171e1a223a178c0bf0aba155c2e5420b82223c3444641d786124f52019c1a100663aa472581e11ce500ce0d0803303ae396a05fc0e1065e1bc42b08557034a068430480bf05860c2418581930416017c48784c51229082e0d0819301d220a441f80331b2e396a05fc0e10cd2082c2d8818d03260624002855d0de64f1c011801d026e15842ab86f10c12138c274801700420f0c25780bf00be51bc487420b8de21bcc10540e181c21eb400b8021003a068c0d28363068a002405f84dd004e17a43888c2d0aba0bc41e1922c85e3068c0d280e106c60d1426e80270bd251fc3d680170042007400480bf185a36b40d083b901d23b8435d882881c3244c07082f106c10ece4f785f3135d0d860d1801d034a01641a242f1876e03843c980e903420bc47308fc105e30684118822f214105360a68231045e42720a6cfb304563efa070c79305e203841d9943d10a60d741d9943d0eb21e7c0d1878f029a037c1b08269123e09d487e479f8aae158c33981a111c21e7c4094759876650f41ae875911c20d8447f475986ba50f40d1801d0046214c3c7814d01be06241b082690eb224e4460891f026e04740e490528f1f068411881e2829b06840a6822b03c505360d08fb71e6e077c7d540e185e21e4c2ab8017034600742b181a503420d141dd800917c61b140c9809501c220a40ff8309081e068475e8e6d1e5e08ac3cf40e1829a054c0aa8017003a0c3c182830b1176223447b88e101c2239c47283570dda208410483830f1d0bc60d181a5076e0d141dc81a117c650f40c982f1105323c426288f48f27009c3c99192902720a440990d503be3df2475c0d704d123a60d08e54908742a487a82291f851e4e00b801d0342210c0ed83b31d261e4c449c41100f91e4e1ae884312920d861d9836106ba06843c981e310bf) (ReplayFast.packedGroup 6 0x66651282cf03160664262890e859f236c44588c3254620620ccc19922221fa443682cf116a3bbc45542cf8fe213144f341d382aa074a0e6c1cd097e273a0e6c1cd0056065412d80890cde0b3a173cf2726324c9a167c1cd059e00ac06e80890d7e065439985890e0a149c28286f10c8a068c00e81a10d9a0c4c1d2847f0fd61d7c19281ff01d200248c982e709e10c9635f85ad0baa1b2433a8342859f00ac4bf41cd8056062c0e68360853b243c13b892a839b00ac06e8089031607343ac81550de2005c0d18023034a066417f8393022a0d1438284c5121e22ac495894704ee041481841cd8d7e0b34337831281131c7404481cd03060b3c3668017004606840c58759121e251c4558115125604140a7837704ee082480f8dff205e0e8414e921c859f02240e681830e3a0c9406e81a105fe062c3ac890f12be22ac4958e8d0696053c13b820906361f9c3f487890ff2279c3768281104215242f48231059e42823fcc1550de20da43879343232518ee1c981a502662aa2168c8a71286242c49382771d2d073626281cc859f068483f8563059e0b44821909f02ea49347f0826121350736044871d064a03740cb81a503422454444834b0316060c3ac89e5116224c427c814f04ee08241bb83a10fce1fa43c4886d22ba05849a880ff0206040404b894d05fe0b244b2836913ee1bb46f590790a9217c42f682310c7607323c9c37906ea230a127d03122320a7c85040898112234a0a6c5270a7d022619289eb064a03740158089049e0c4c0c787930e3a1b341bc832503464dc43f387e922d221b40a689e70a3205c40608907126621844e4414d834213144a3890f106e4844408814d016a26aa173c2e728e11e4e6d487ad072a1d32127c08903af0d9c3c9408981ba00ac2b08557002e068c00e8023004206540eb82ff026e140412786f106d2516c38785e90e66009c30584bf1d5602244ad8b1913b5093e38e8a251de64dc43f387e922d21e24105824f112e256c3f1d25b0f3f03fca43424fa40a144c29189bf0342521c07f912d24b64d8c263889e8417259c45a89d7240a521c2648f1283af1c743668023002e04540158195064a521c0eb824f290e0de425f820b078636444d3471d864a037401580170046260c38e879f12fa063c3f182ff022a521c3df47e3803a008c09b89830aba00740d087bf0a4e4d9489647bf897e25e23cfc4c513051e4e0d281a102220b223c7c26104ae434238ec9830767062c1b0c4c512f907360e6907e864b0374015830d060e07e41b089031276255c4be8351050a1c7446281831136053c9a883a90eb2248c104837d064a1bbc376898b0766261a3acc1a3072e23aa38ec95712fa0074011816906fe146409b92050f2e1f5c8a886750e3a12e44bc471d8aba00740d0936509610d8606e830d0d9a0c1c0fc83610c96008c00e81370aba068437588c31de614649b8895b0fce1f144b593650f8d1bae06e830d0d9a0c1c0fc864b22221f9c8b48b0d11a51b361a4834b11fd192e4a3895f1d3623441a4811d0c82148c4e1436181ba0c340fc830703060d8448088ff111e243c1ba840b89f2207a1b0c36101ba0ecc0c1830d03f20c1c205460990f213a628b871a88170d2c1c69305128e22ac4af89e9279624aca3b814f050a1bbc104921c8767007401181a10e6247ac482876b0daa038c0ff438d86964c145eb83a50fd21e244a4935111590e069a8889086c3008c06e8017061a060c08a815503f200ac0d0837103a61d2c982805f223240c48508359853e252219bc9471156279c2ba89e885e3228c9a8893e84b313dc8c1420b93a6131c4c941d7922a12fc48541d38de60e6c8c941ad918a262c49190a312ed037606e80bfa87a4f542ae8557017d06163f392e082c714445aa40e1a57e3f3a06ed43d0056068c06e805f01c609a4136839927b903769ea85c701ba1b4400e802301c2058c09b818b132e130c4f04163a7aa0374368943d01c603843fc81a3034a241c1798249072a27cc49688d321462712070c2f703a6258206ed3d5287a076c01585610aae068c0d080e901de038c06e90fd00be09a41cb945703f206546d48609224a44bc8569001035a3f1206ec6cd01ba19a401581f9032a2414982805f21f9037607180e9005615842ab81a3003a008c0d281a103060374193836f04d20bcc304805f026e074c97a890081bb198448985610aae06843048e0b0766210a02fc92d122609dc4bf402b80560e2402f80dd064e0c2c070818d01050376070805f00560e2c1c4838f071a157400e80230ac61ad406e891911ba24d44fd8163026e074c184820b11f1058e13a88f9061250f403d84c7134103762b1802b071e0e242ae86b501c2017c1c5838d06e6007401180dd061204dc0c281630a4a075c47188f50cfa047482c825304aa1c720ebc1a103ae19f408e904d03ba41620ebc91504ea24c20c2c18503ae19f446b89310417072408e905083af435c83281c9023a22fa0c2c8bb11ea19f408e906481bb158c015838f0712157435a80e1071a061406e81d3a1f6417416c90ce81bb007406e4185834200ac193805f034a0b041618563071e0e242ae86b501c20e2c0c281d503a6245441a88e083ab068449888e30cfa43740ee90aa83a709d433780ff0c8a082c47b418580be155ca1e81d70aba02fa070c05f0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1744568249018615d425c89da818709241c9805d115a0e7c0d2869d03a6030c17d8371022e073c06e87e8839f13e41a681a1074a0c6c18e8d890f06041425c9385029607a4477405d80be22b41cf81a1128e253c02e81f1039e208c412882d22d21e24436876522ba0b4407f8645053a250ca3288c11f9e254c0e98d8906e1073e0f882ab039e191410582d08557005c0118114839f07c427c834d039e0aac0b041cf83e2073c155c78722d20a7425c8942853b092423f916d0d46230426a87af095d073e0f8834d0416073c6f7420b90ee12e44a182490d91073e27c84b9128645cc12485071182073c17841f192720d3488887e903e224fc28383c308fa24f425b894283e30d340d0859b0fea23fa0e7c4292841017602e805f8b5e22b4105805f039e0ac415c81a503420a741d982ab064e0bcc35789fb03e22462155c1a112c20d341ba911105560cda15cc05f0ea90ac602f85af0aae005c01185630e0a073c10586cd1159073e02f820b0b5e06940d0871d039e0b0c24882c0839f16bc02f871d06ca245c02f89f70b5e103c4568d91136e0f0c263899c80bf27bc45685af041607e43da832706ca073c1cf81f90e6e017c37541cf873e07e429381a104e20ac402f81ce85630ae412dc50308ee14fa105c2b104b619d42d788ad0bb6082a158c5af0aae005c01185630e0a0ac40c588ad0b5e096c33a85270aba155c00e802308fe0d0c2578117026e0bfc17485cb0c960bfc379834d034606841d287e90fd61e243c2858501fe4adc92d814b140623da2c2c2ff069a005c0d1801d0342521c32282b3066e463447b90c310b90ac60c588ad0b5e0d342c483a50fd21e2415889ff066e0c9492d42b1915a16bc1a683a50fce062c293847f1b361ecc46d425b84b616bc45682b10b0a176e0fc830103f213fc293834d003a140423f866922da11f425780ff23721fa40b285db222225aa2c2c5af0aae005c01185630e0a22b42d782b10b0a0ddc1bc837304b6149c00b801d08fe12bc31d86f30f5a074c8c986c5117d18ee1ba837b0b1204cc4b54585869a0e9419b87e90c8a1e243f142b184b616bc45682b1081f0de41bd837511b627fc31d89668563149c1a683a50fd21e2423f84af022e0ac409988db0c821324380815f064b19143cf42b18a4e11fc257801d0046062c09b420b915a0d340fc830112ce0dd41d281f90b5e1254456834d0fce1fa48b487890cd2082c207425b8b5e22b412d81f90d361b3c15889ee857326ec2cd8918856327cc15c82b1290d096e2d788ad069a005c011858504b603fc08a82b10ebe1abc0e989670f26236c08e90910c821fa4264938884b70e7c2ab8563290e19cc15983250e8e096a192c34d0d5e074c4b3879311b6047419286408b0b16bc4568557002e008c2b18705069a06940d087ed0d5e1eb40e98793074a0cdc3f486450f12161416447ed93e61ece15c87ad85620acca43475f93fe3f3c3f38879261614844e447558b5e1c762ab80170046158c382c673022a521a380c34d066e27ba375c1a1039e27ca366c365076516be456818b0b5d1b261a687650f224dc492d81051181192e1bc88d28b5f0d344e78ef311a516b639b87a888e30bfc8ec440f8316236a02fc1a300be4f7413541cf89fe50fc0e782ab8c8a1fa415582c6876706940d08361858611c4160429d86f60d3427f829c85730dec1a681a5034213fc19b8e9f02c90a7619b90e902c907c61a681f10fd24dc414e41f189fe06843c4886d24b620846cc8def0fe21fcc07f822f046226ec3228953058e0c6c1e182ff0fda268447c87b30b5e01bc0f8429d831623720e6c39f0b7106b63f381aba2d221e41734199869e4dc20cbc34f1af61fca092c6d70db24f5206ec78926a1030e0d2839527dd02260d080dd011219140cc8183031e030c18683070db607fc03d8661024a065c3c986cd074a1fa443682d10dd6259a0cbc02b098625ba092c02b0c9625f2061c199031e060c04480dd0056155c2b181cd0ce60c4c3d68395072206b406188d113d20a7409293a6818706640c180c3098a235a061c02b0332060c0e680890aae158c33980dd06261eb41b98395072206b436683a50fce21e48b487e9059a065c0d081510a32456c0b88053098a2454444894d13f624c477981190dde4c2c38d827727ee030c2c98261050e1a4483f885903561d520e6c199031e00ac0e683611305073606e80890566066415c8d6705fe063c0c18645002e00740118021039a50a41d988d1121e279c38092de87671e4c1d287e70fd245a443682d111b6259c1c6c51924090b4627b9078839b19bc0444199833207344f542cfa82a1f9a0e6c1cd0cc202220e6c08901ba07342ab856305fe0c1c33941cd8056037404486450332073451282d1061a22c44fb82cf12c90cde95183a485a300ac06e80890c8a06640e685570ac60684339840f06e21b3c0fc81ff032a01ec0aa875903a60cdc002919302ee502c168838d111d0b4627c84b905a107364c189031136261c186830706ae13fc49d89571b96041414293768333022432280dd0056155c2b186bf039a19cc17f81990766226c4c387f112ae21ac8b492050a4625da1d9c645144a0de41d287e70fd245a443683b3111e225c45a9205099251b21d9c6450fe2259c90283258a462722167d2a3222106660cc83b31189) (ReplayFast.packedGroup 6 0x1b7400e8023034204dc462811d208641440f09060834b05dc01580bf12fd05de02e81a11d26076c00b801d1126078a015c08300ba076c2ae802b06be05dca248d53006505ee02e81a1213a43540f0910c82ef020c1d783b2827b187c132408980ba068480f902703c240b2041c0890056087445d805d01060ae2044c97f011202fe05f805c824b005c0d1801d00421bcc1cc9424817f09ec04140bd828a05247a8408980ba076c00b801d034216bc449923880bb02f4479808903460694092805d06be51242f48027085a02fc1d883a90e8902fe02e88f3117622fc0d08ebf07660eb4125405d824a02fc05e88bf11e602242b0855d0346158c0d2819502aa1d6409e805d06da0ea40e9839302ee05ec31586b505b1017609e80bf024a22fc4798089002e008c2ca8365022a40c40d090a10aae158c339829f00b904f605e80bf032a04943a78155017a23cc04481a3034a4d0c1d44125817e02f445f88f3011215842ab80170346007401181a5034209240ca829d230209141208115064e0db412781fd03f6038c30390fd024a1b443a593ef0ed6110c8b6813c849f06844798249017e005c01181a301120a748c0811504820db402e824f03fe038c12280bd032a1d642b0855d0aae181c212830f0da64f943a5430f917e23cc044821d0342443c7e090a11ffe15b4366424f917e068436e86db049d0a7e14f9118853b23cc0448557002e068407480b703fe171c1e8424991e6068445d830f049502fe47980890346068438240bd831e06840d188f3011202f41b682412892092400b801d031602fc07481ff0bb614e4381829d290e11fc2ea804b09590a7605e85db0e66068447981a301120db412088270492064c0d294490bd2009c1d48373012a22fc3df829d0c761db22edc0bd049223cc04481a103460db412080df017e064c0d294490bd2009c1d488bf0e1e15842ae8313113e0e4431985db222902f64798089115a02f43b1819310bd1d8e479808906ca165205ec5610aae0dac05e8762915b23cc04481a3034222ec8c0824106d6217e02f885f115922fe4798089043a020a45ec69b1cb11efe3df898290bf261c0fc885f127522ee0d181a125ae00aa45bc34b264122d62e191d69163092402f48ab86d20c62453c33509ca1cb2366c0810d99228e2b0855d0c59227e37983952325217e9ce8982881f0d948c642b187320ac20f1c1a103c6103c42f41b5836a385244bc655112d226e1a79320912f142c8da916c80a7080c01c81fc801f014c040800e91230a54995488f8cd21b8a446c4fb082e134a445c47f26b522261b79452856f0adc58741f38eae07cc6e2488582ae4c1ca39487f8a2e4c5a42ec7e71f9d21661c8922290a714ac34d873107321caa423c34d0fce1fa48b4878922b605140af483f87224b123f6cecd1f7911ae18087ec847300f411c44398a1210e20e8c46b03a120f60aa91c890730cc4962414d8a0205320bfc50902fd163e296858e906f0d7c9bc483587123ed2414c301108d204e286947886830ccc1a0443b830e292a1f9c73707e50be621d82f880ff15ec03f432f865e38823fcc5fd1c7508ce1a882328fdb0e4494447eb86924e623f1c37f27f90aa601e82a88f6b0c0482542af807a0aba3d9c37f22a11ebe1b692688f5b0c149d7434186823b2a3cfc52b23ce07942c647838a561634395475f8a561d561b1838f0b231cd42c88f0e8c971cc40914569a7461f9a1c0c38f0e7209c211ec7c5043f1d3c3e141cf8e6608f2061c36d0c0a421a041c9130ac215740d181a50342073c061835f289209042f48027085a0e041d4862b075a0e241d8808301be075610f901104a643b2041c35f289217a4013842d03460684120855d0ac624d4490870501d2020ca1e86b503a910b60d181a50de60e3c1a2438186be1652061c1cf1226068c0d08381289209148b0836d06d6030c0d08245012a51241b5889b06da261c410879110ee068c8b080b700ba13fc3f989830f1a20144b881f912fa10b44bb40c380ba0254456805f01860ddc05b875e8187017c45681a1126624ac3aa84ff104224843c880c310ee1fcc4984381839e244c0d181a10bd225fc2b4832706e6090404a8381104e1c1432545698bd2009c0d181a507020ea637893f0870306840d187050b2a22b41a3836500ba0e041bb856913dd0e060d081a30e0a017c4568933125637bc43a83a90701073e0e78913034606844bf835f0f061b020e7c9130346068438288ad0342068c382834d0f3e0de438093710fce1fa48b487891b121eb40e7915b028a45723d6c1a3034a0684378836d104e512412085e9012a009c31d8345073226ea3cfc75911a51e4e1cc83448f07037c120475f802e0074011802128d218ec27c92de8eab0d343fa471d86f60a02382c36b1e511c060d693708dd73c9c12b93268b2b15842ab81a3034209042ca94488d9b00c49c092148d930a14928464b915a26bc31dc4fd28d1176e10f892c8b5f23a42c490d903c2443a2c4c1dd03d6439a2c2c55d0aae2fe2207c1a103c607740f48f6a876720f40154371850a5002178c34d25ed0b6686c906722363d9416c8920857306840749238856314a439642ab87220bea14ec89b116222dc66b88a6849342140fc420b89ee10520f8c34d09fa057a0e7c05f13cd017602e893a8187030c02f8dd68187)) (q (ReplayFast.packedGroup 6 0x14fc231818b138e23541bc852309c624bc998861308b620243c485631b961bb44a5870f13e10cee4fa833b084a06440c5899911aa1b3439e89ed0976274423f86d32646252c29383490b991b4e38183b5290d1b3619d870f12961b340c788ae8d9b0dec35ac4fd103d1a261a783bf07821bbc0a886228bab4aec327433b831627d446a89f10dde1754292833a859716a416545d582a20f041df84fb0d99171e4ee89450f922752271c0c509c516be1cc81ce832306440c588d489e704843f544a3851e454a19dc52111990646251833b032211e43ba85d48947064425184790ee9138e1de83bf0a4611740b844a3867627341bc833b0a46063c45c834d094605c44309205018224dc4b683a50fd21e2442c891b1b3216ba251c33b031e22e41a68dfa86770cec230c3c313610cee0c8846108f2141429f85270326063c19d8e17094622a444e8bfb1129128e29283870dde05441e083bf09fa1f743328787023e372c4a2446183221d040c788af0a4a1bbc0a883c1077e13f43ee87e71f9e260219dc33b0a4a1bbc0a883c1077e25ec0c788a91f9e13f499a433b8a4a0e1c37784bf023e19940c784fd1165064623c89f10b8e0644280853f0a520cec27d85ae86771ad40c885c713e2140429f852913ba047c28986ed0cca0de42ea41918d6a064408e811f12ba14942e389f102a2140429f89c108c224a427984e509c61bb41e083bf09fe1f743c38dcb078625144d491771b3224320c8c525070e27c4376866509fe22bc292932f0f2e205c35a89f10dda0e1c33284fb0d12128c3cd8881237a06441e1833b12e51a261e189a889470f041de868909450cee5fd89b50676250235ac5c7029919960a883c1077e134c3ce816e8b8f171c4f84655859e3f3a2e3c5c70bb6064c2e386550cca063c35a88b88d9b1f7433946b5869e14e477988a908fe1a866cd86738fce0662332c655031e227219dc33b0786256232ac6ed02a20f041df84ff06b61f743e587870fce21ac3ca925b1b961bf490280ff0c8a1954332811f26e2521c4bd4665a65e05bc1bc898c8cab03fc0a2932f12aa206c4b645c78dda05441e083bf0b8e13fc1ad86550c460de428f835b066e0e9432287e90f12496c07f948713a1195639d89808b8f171c291818f1149171e3898655031e171a32ac529031e0de41a78ef30c8222a408b811d25061abc44c462b917213fc1a786ed02a20f041df86238fba42322edc5230a4a27322eac1931319171e44e873b1171165e29487370a7d13ce0c788a888c311e41df81510b2e148c1e086ed0f9613ec27980c5077a14fc29488610f321d84230861f0b5f0f0c4de45978f2a21822cac5a9057d164611b82ae8b1b4c8c3378ea28b0b45a443c86ea8adb0a3c42745659b96489c4174563877e0f043e54561869204147bc815c8abb17e401445578a0a1c4224ecfcd0fd91266284839c88d70e4418193368887187c6fb43af871e0d8c28683ae886b127424c9068885b0854049440181ae09b21fdc7371fd90fd60c58ada878b41a424c906e8767168436885c8802f005c44b43b1802e22121d7c0170b210eb600b8754873b005c3af4359802e1e0a187c0170f3d0b6600b87228573005c1e242b7802e163214fc01707e90a7600b83fa839f005c0e74265802e1002052c017014902b600b80ac849f005c86d424b802e45ba124c017279107e600b9290820f005c08341e3802e19520ecc01725d1075e00b862283a7005c23541a5802e39220d1c0170cc9068600b87b482fb005c71f417b802e47c20bbc0170f41049600b86a0817f005c9a74089802e4d22041c0172369017e00b930680bb005c9844047802e4a02019c017240100ae00b84348053005c2b24025802e0092011c239038500862cb8028803b011c15b401782ee020c02e81db0b0a01740bb81db0056008c01983190042068c02f81a5003a005c0d08f5d00fa020c0748009231a1d1c9918177005600cc02e81db063204942b0855703a5017e0bb805d03b600ac019831906ce0da402f897e806700840bb830103f1008e00e805d03b6005c0d081a51eba00cc01081770056020c01180e301de03a400480bf032a0e4c94f9193019a07640bd817d060204541ac808882fb05dc015808300ba076c455874e817f007402e81a1034a3d740bb80e9001202fc010802b0106068c382818302fa1d3c3a6836f113d05f600e805d03b6005c0d081a51eba01f40bb802b010615842ab86d902fa1d2c0e9888882fb020c0bb86d3004215842ae8395281e14ac316872e824b068c0d0917e817f01740d081a51eba00840d1839102f9008602e808302ee076c01583170dba0c440d181a1034a3d7401083651b150086489801d00ba076c00b81a1010605dc01583170dba06947ae807d024a1b4c18885610aae08740108e59017e4c8c0e9c3c30c1502fe041817700560922010c08302ee01740ed802b062e1b6418880210dba049405f839d0e6e075c0ca4021834a0174041817703b600ac18b86dd00660c4400b81a3003a0084a12824b03c6074a125c05d03b6020c0bb802b062e1b7409280330da60c440aa8e5923260da4124c18b0e9502fe1368177005601740d080e312fe02fc7ae412591461d6409293dc83c722c40ca4125810605dc02e81db00560c5c18881250fa9074e0bb802b12ae020c02e81db062e) (q (ReplayFast.packedGroup 6 0x9234cc7310cbe0a749f981a50d321ca2349c6930349215e30085fb005120c618386631c35206e95f90908f431e846024801a2d22184659471586ee1c523edc5190fb5106e20d854e8fef1d6c2a747f389ee14d48d688108fbf1e248b247db8a2a2b923dec521262d1ed637a91de8ef70dec1bc8af68d2318dc34888010ef51ebe2918e848cd70de433547a19a6e35e468f400f9c8a1fda005c00b001d1d4600587508a9f002c2a7479f801620c23bdc00b0fbd1d4e00587528eb7002c3ad476d920e038c10147278e4e2bca3aac8611a3d1c9e60388611a411c561ba8bce8e13186c38a859908b51bae2628d208d1b314c9a88a7a8cd70dd45614665961a3232311c28f1ac9171e2918d1c8b17301c3f98bbc8ac71e543cb87710fae4ffa2a6c36d039d152e0e48279219d08d62f482c3034e08d22a3d3fb24090d861b281b1051e0d82299c7e91031138e30f931689a70c6417b44b786f60d2c6bc827722bd12b6185867688c3119c30f944c87db0de413b944110c10f0614782ff1fc90efe27f878710d6384c6f74263864e0a62124c79510fa35b49978675022e3c120c8c7d30f7a0dd413c81c904c5002e3cf84c5001627b20bdc5a907d9058635781330fa9002e3aa816113e2002c0c888850f8a04cc0bd89811032258a0b0c1910e624ee428482490f621ebc2ee80c98afe182a006c787104621ac41091310a69002e3f487890dd61e7c256915d01fe1afc27c84b91b96002c006817f13e1003623089d90a12171a005c6eb0f3e13e425c87e7029e0f041df86ed0fba14544e0854b0d7e15343cf86eb097211842a387e90f1213e46e5886d0fe2193c42688570d1a1dec1df83c10fce053c37687dd0a2a12b48ae819102c20034005869b0f8a05d406485330292402c0778f3e895b05ec4c0419182c223520bdc17b02c21e7c0c487b5098a1e820bdc16108c2062446f416182c21bb40bd89f082c31e7c25c86eb029e0efc1e0879f09f21464269876528c605ec375814f077e0f043cf84f90a321f6c43a84ad02c219143f88563104a06443b689f90982267c1e18622895b1bac0a7879f0a3213e41df83c109a61e440c8817b01fe138c8ae84b9098a1db44fc41618dd61e7c27c8519077e0f040a784d30f3a05ec0b0834d06a60d6c4c48951103648144b4429f8b2a12b20b0c6eb029e0efc1e0879f09f214643ed887502f605842f48def053e26e41e192ef133e11fc25b89d8853f1bac0a783bf07821e7c27c85190fb621d42f48def0ac620940bd858a82c31bac3cf84f90a320efc1e0814f09a61e440b0809528ba158c412853508c61f6c43a817b23ba0a7c6f786239372162e6e089ca853f1bac3cf84f90a320efc1e0814f09a61e440b08563104a14d4214829f12e6162c1bf895910364d444a0458b8dd61e7c27c8519077e0f040a784d30f22057c0a28664853f1bac0a783bf07821e7c27c85190c4506460bd879f0a32118437584f9029e0f041df8a010dda0d6c27184d30fb6158c07f879110ea20940b087f10dfe14d404a91310c8a17a423190c7137905ee442847f0a1206443aa852b0cd615fc196870d0cb20a7c2c5872702f50a7e14f82b909550cb62958327065a1cb49ab83588cd714ac23f85090de21c248d7866b064e0cb41ac93550e591d5623089f483231d541cf81690dd6056c0c881948eab11843aa885f130a1cd44fe48858f3e12e44e8485f898a1e7a427c6a31e0911863cf84c3133211843cf85170dd613e41e083bf269a209429a8467138d209e28480330e11205e334881a87db0fb48f480670ed5205614b91cc90131a7c34a80288fdb03fc0bf47eb85fa19da271c6eb029e0f041df84e2824f0d34093851f0c81190e1bc9468890b1214321417b8de61cb4453832702f613c42ef91ae8fab11fc29784ae8f7f14b405f81808ebf084c10885428e77205426846eb8322278c45786eb0f7e1cec3af89f08e771efc37589f10972130c1b791f9280a1f5431a89d125920f0c39d47d59ca21cec1e189988e77145c37789b1138e252c4c084f50e7637023dfc4c513d91ed625c88ce8e770f041df87b48dd71bac39d47b5904620b43ee8765063e51da375c4f70dda0f041df81510a321f743f381990dd51e861c088d88f3f06444f14439822210e23c1c60523211db64ec838113111d8e408827727591d7e704873113e91d66378847f05c647e23aac73f0e622632067c0d3019e00923a0c4910f4d1cee0c188d4875b14241d647238a5e0eba375c18d13011b4e180856c8d9b072417041918322064c4c04689a64e114c793462b883a00a2271d25b09fe3f5219dd0990b910646271833b032218ac4c7818b031e11dc46488a106f212fc1a683a5132a1f9c3f4852708fe0c946cd8689133d0c96436878924b60c943f846898eea268a315c4c709c5176e293928289c7138c4f645cd8cde1e9a271c33b0b9a138c2808597137a11dc0c785cd031606444d188df097a27740a6873d1402176c31545cd8316140446a818f0b9a1a2445745cd89c61734293853f0e7a27c22e6c1910b9a2662344c52509fe1a222e6c4bd13a1138e19d847713610ef633084a68677063c19d88af069a0ef439989f1031623541bc8ef3066e27449b886450fd2521c3c484bb81fe07c21f3c3e507ce154400883d0877b140445784fd029e0cec29483bd077e) (ReplayFast.packedGroup 6 0x287413b889e833b0ddc51284c509ea14542308dc123fa20b413b8765176e2ed440c888b16f5026620284f50ffa24b427a85151b8220b43b280991472420451d409989ea14546e0882d0eca209443687891046105c10e8495029e0d348ae944b1b9603fc080809912461bb4268907910321f742f58639051a06740cf85491f9e2f5c5e38133253e2244069844292473f3c60e47fd89ea0ddc3fe892314ea29dc44f8517098a09e429a8a73141e2094416886d0eca134483c94770bd219144258a3e92470ddc27a89230a6a145c69547fd86ee13d428a84611b822094416886d0eca1a54a3b88631522285452284d120f213142f4864510962a3a22fc3650071101620287fd08be23665b08bff0b3628c222fc4f50a2a37044118825105a201c3c4876508be23646cc8b6910322d723feca250ffa2e743078a708ffb0ddc27a851529023702202c7fd17fa1c5c4908a7106ee13d41a6881f24321fa43c4886d22ba130c0a48c4b117a1a6c1cd86f30a5a05546948cd909a211fc2f484ab0b4e1024202800f1f051ff627a85151b82208c403845f105a1d943fe88d9123342445e948d99472206451547fd89ea14546e0882d0eca0ddc1d2834f069a2a2a3f6c1831232083429687ed0ffa2fb4517851509f214d4416876511b11ff63fe89291436299425b8a6c925313e44948d0512622e4a494c34d09f20ddc28a853523fa208c13b88791af22e623fec3770ffa29945368d7911061d94a3b84c5147a03ac53447fd86ee13e449484f90a2a14d441188791af234523f6c919041a1fb427a87fd125a14546e08825105a1e243b28933142e28ec49ac34b279d24ce6cc8fcf16d51ff627a87fd125e287453b8931869609dca2a492f89ea183c4958ba08ffb0ddc27a851508c2370441687650ffa289c13b92e08fdb13d448c820d0a5a1fb446b8928925b28c4600892b8a2e422c29a4929924229c440f88a581d6312a3f6c919041a13d428a8dc1104a1e2445289290fda28da494c4f50a2a3704412878908c22a343f6c7ed22b9229627a85151b8220943c485310e9a229451b8dcb098a1c3c5e148a589ea14546e0882d0eca0ddc23084c50e1e2292493c4c51a01246648c88cd1241248e416834d1c6924862628d269233246446687de923f425441645df86964442064c5df0191246627a85151b82208c403845f105a1d9441287890306083448f891912420d346e59111177124865158e0f1451246627a85151b8220944018918923f083446681830a2a13d46e0882d0eca208c403845f104a200c1bb9477098a246452190911845246699185e925151a7e1a68a40841b060c1068cb4888721b46f785e91b12017c1b281b90d3d08365ef8917123232b435f8cb1092a000c22186ed082e14546e08823104a21e43c4886d1af2295c0a78def0fe2496c6e587dd0bde18e4080820c8887110c6684003882e1454296869b117a184c6e08823100e000a48dc6130007116c1e980028e2f0e6c05780a701be1efa22fc52d0e2e4a7c309845e923332b45ef8917119a18bc27a8cb51232246c6658e3318e1246e099929f01ce038c83b81471f29246630f8cca922f13146634443870a110a2dbc34b0b6d1d8e1a7876291cb17bc2a7445f8182117a44fc4f7113d1f7e2628d108bc313dc27a890a894b14b41ef84a5095213c472c85e10c59041e0838162827f2894472813e807321b43ef40378b4612aa01ac039006e3fa401a41ed83da42820f0c1e100011f7e8b187de919300a442b88c88487471c6c68242922b07bc0f490c8912b225483841d583aa3d92489c4c3098a2fa2480c9010b95117e28a845e83c3438c0f0490f8afa0b22197c32f06be399c1dd490d871e0d620f0d0d103c24412485c4c51a2d150e38385fb0a85240e15782408b771bcc2dd490187be168425848ff8a561c5a47ec1b11fd2460247cc2110125018e030806322591aa619c821305ea1aa401448f7a942233e10188cf03f523d686c910f03c24282479d1ff0955055e0ab91b68833106412248f183623b148c048ef848e160412048eb8f6a180a474c13525b1239e27b84f517e923961aa835314a9238e142810505491eae20b80c50f55238629585fb0c023a9c15b91e691bf04d409680aa91bb11fc2558069250503ae32b847f26460ed442b83df01d5236e1bd8375159523667e78bf691af0dec1bb8c0083f314340fc48d5834a0c3a469c52b0e624b6a1dac36d0cc205fc8fc87a707692346457940a919f15ec2e448cd8e6236ba465d1690ce522ae01d90968b7b0db42de86d710ae1c42055c8ab01560092464c213048d1e4e379820f0f25231628c941c91873a9c13548c18bc24faa45fc27f0e5922ee09a812d00491a7e92282468d2b09e418d429d8a221a7c34a829c89470c0425148b986f6145c1a7864091670bfc85c48b1851e0bea301c6030bfa00a2455c8ab004922a633187a6901300f4914442181264d1421088088d9730bc667932d19a11a5634a86cb11510b5e16b84f0915f0f2c40448ad826205d405f88aba48a481a454c8571111121e00f84870a85229ea3b8c4e914b51dc63348a3852a0ea2450c74d1b51227e1a79454913b4d4462a48999fd2452416348978362460412287031d8922560a1903a91274f0c153488586da048a43ac2ff0d6d197e32f81768e5305dc394485f852a)))) (q (q (ReplayFast.packedGroup 6 0xdd404540878132021c0e8427d896a14ca043c08719fe09f40438461053a2fc468988cb10c109f60438cff010e09f42c98adf17e2428c3f68d14853b021c13e8ade810f164c230827d01320a7404383c88403184c98b408789ea119c2988bfd1a520d3c2108d2b0e9635c4990907919061914351820111721b7c08b808725a910861a783790a321f1408b86408793119c573429d8b260264233827d08c21fb446b8ae71a562ff428c83c914e20dbc14e8b9d0b6e1f9c8b487c722b63c9c1f0817f23f2043c0848117018200942bf80a508420864305429d86de144414e846d069210e4625446d9a5618bc9908c8308fe22148fc88150b7a215c1ef85aa879313d41a6881f0c1e4c846258b9d108e320c34a87fc84fb1a442f084610132164c1f783c90bde12945f689a51a06341427b834f0a2e11b4407847f26b631dc40c827d262e37ac3f3856f0c3a185c43c879f0d065162252c3c90306145437e8d1509c62fc21e4cd130792060c53343c989ee2fc41bb869b0b1e22f4379852d02aa11fc3e288dd09560f7c25294690c5a136404a85e30792033c04980248dfb0d3c1a68a6a8d23178423081830b2633fc28a88cd1a2a2fc4533861f069a4c5a2f7c37706f62fda2f0c1830bc20264230846714e22ff4694834d096a0ddc95645e18b260264230818308ce233446b84f50a5a29c45fe860f103e22945ce4593813213148ac44cb820a4aca044c36901121c32230c099041b32b40b6c4671969026604c849502da083423084cb11ce178437e851906f214d44118825105a45a44368765240a51dc448944d2846164c44f86bf25922f1448e8bbb09a241e42f585ef0d21227e0b6820d08c2132c04c88e70dfa224428c8535105a1d9484084c51831224647385190a6a20b43b2819918391bf64738ab529062aca2f0c8e70bc2239c55a892b1409178628c8535105a1d94a3181991471132e230820d0996178437e84f517e11bf61bc85190a6a20b43b2947708722f022f0c09924fd132e230820d02da02645538ab509ea0dec28b8535105a1d94a3b8aa3099610e450244cb9f9e2ad2106c16d0132083426585e1214613d467f45e189ea2b7a265c4f51a29083610683770dfa02642658517289a14d430f8823105a1d942f085170a6a20b43b2947715724b2428b8535105a1d947e78a06906306c41868f1c8ffb20c45a047098c3e2b9a37ec16d01321bf438484f50ffa428c49347fd89ea1314570470989ea131468c46fd841a132c04c85170a6a20b43b288230c7a17862c2831a899708340b68099160a507c0628d2a82db1184384851906f21ff40b688e70a6a208c41691690eca05bc08b8b0d28ee132c0cc8bd510522f12265c1990a62087c5ea416d8ffa1c24230852b113e178434d86fd099613dc23f87c5022e12ac68183d3018a05b237ec3790a3214d44118825105a45a4436876502de2c342db94770d2a045c448834f09a21bf42f48645172a2cf44258c42912331f44148c448bc31ff42f08890913f13d4448c4610e120de428c8535104645a40b78117105a1d94a0f80c50ffa1a5444886af072a227c1a78535105a1d9490c489f914e22cc5a148918a3214d44119169161a20b43b2941f018a066464247fd8fda1f7c230870906f2146427a8535104645a40b781170f8a1ff4445c4c518251ff623087090a3213d429a882d0eca16dca0f80c506f251dc4119169161a1ff44698b770a5622923fec70908c213d4a0f80c512411c2604c8adf01321c2455747ed8e6209c4193864a8e13118404c87090fd906761bb819c8fdb0ddc3f68b03033a2a823f6c63d09ea1ff458187ed23f6475a3fec37704f22c0c54c834f0fda2094416886d0eca134437e94770bd219144258abc8fdb1c5c29a470988c2026438484f515ce14546e0882d0eca16dc550470988c2026438487178a2a2b9a384c4f50a6a20b43b283770d2a51dc31e873104e20cc454c8abd061a198c6e3463d898a2c0231cc2110426108a0cfc3651b12067c01c4461841a2f7a005c1190015110e38f9295056d083604c8cad09ea083429a882322d22b44202c8611969083628a85191599067e0d8831681331fb41068099033e10145fb8bf511ce0dec28b8535098a20b45f9876528ee20645dd84a3179510161bb84051a0a340c44f851709ee09e413b8535098a2ce45c98825105a3404436876509a241e4a3b85e90c8a212c61f44058a2a1014221853509ee2e5c25b8d1a8887208c41688790eca35e42db8b98880b14541bb84050a6a208c412882d10f21d946bc869528ee346c59f8c47030606c46c48a6c880b060ca1c419f81321fb4106819f17ea239c5f685150a6a20b43b2881902c22f2a0cfc0990fda08340cf8cff0a2a110c27b834f0809110e28a83770a5a2e5c1a582770b6e242c8fe87e70d3622f42658807123510161bb91fd04ee2e520cfc0990fda08340c1871706ee0e6c379852d02aa50e40cf851514ca207c2628c3f1a0211fc34d88bd0cd212ac2d38619001e40f404386e4833f50e41bb8535105a1d947328d12833b09dc2f9820a813308343f68183092a101404c819d11b213d428a8dc1104a21b40cf8a391022285a0cfc4f50a2a3704412886d0f12208c4038879082e36648ae8b6b16d223ec080944d28464d3438484d10c2a18f414688e4833b06744978a7514ee) (ReplayFast.packedGroup 6 0x1d9425845df830e177c55044b189c651dc9648abc8873002c31e432186d6083c05988ee863f083c38241378f8a237424381368173002c05c87170d7508e65758a9d0be64b2439d8ab88173081c4168765104a21b4411800b100e054c27a808701721bc4288823906962b9c1d293cf0a2a105c18f8321160a1f7429588ff08f613c431288c10846024448342398d962a8205cc4b10722054c1b5820f01661c148c88859017208e2103c00b040e2b4214ec21704d504260878109041b034406a80248017201c1038519001608342f084c5030e48141bf91690fce32d4a3b829d2592312a14ec519240a45a43f3881906fe0a746a4420d80161464403882322d248140c3400b8a32201c0a984f5010e14c41c8800b06f208342f085350986197c3e0949f173a200c23f84390cc205fc217834b0de20dbc26c8c4b111203fc5a09477035210342bf87e907d61f3c14182a0900734a45ce92c90be61cec62547c18d96211a106c00b06f214640438823105a45a43b2915b02e251dc08b80c110b208343518df508de2dcc970827b1641083604388070a32002c1bc882322d205c4060885922b6045c1c88153040e14c4106836f0f820a3c16980890e9a1abc45847c180160de4416876528ee110e2628c6087a73e7c483420d8a320de4411916902e2030442c882510da14c43a787c303562022005c519040e2054043880707a61b2c103844311a60dbc27a824d041a002a217c307013701ec9da400b904a200c411916923f217a4945842f196e2df44ba809b265e002c79344438a321f0422140898a224c6c20680888f83021c41181ab06de1444378839102a611fc66588ff0b7618944608423012220e41a246cb8722054c1078859075202e605c80d101aa217a1e9c519100e081c04386cb0f82205441186a30a3213d41068cb5108e203c668852b1d5e184c1e9484786d6083c059919111de181c2ee93de8f83146410380870f8220562f08cb48f831f0441146cb900e081c04385310e9e1f0c32f8823104a21b436580870f831f0428c820d1992203e3f98b80901313146a7881117691b2e1c8815319a21b2c4088b85041e2c5c15d8704900f081c93f446f860211ba2f7c7090d750d661a685ef26e106d61cc852b266218941ac872b0d4a189c107836d065e215c0da93e2865f0db41cc820f065e137401385e922c21c4413581bb0cb60692197c399041e23848b081bb1185081e0c6832f040e021c40394051605201e1c08807280a3532403c807280a2a2a403d4050a320e2c362916927b6481419c829919311b1627a87871b96366463184ad17610cbe31e832f08b71314544432f840e021c362832f100e1fb426285190932116a403c7ed28ea16d62628d4a865f021c4038809098a13d44078dcb065e04748ac85b4865f327c6118735065d203e28c878722d2481464b4809810e201c27a84c522b23c6464e4807841e0d7c1c584f50fd61fb4a3a885901aa0ec41d48283052a017c12081a7270a31923f6c4c51a911b1628c838b09ea197c411882522d221e49ed8789240a4cbc6b6820f1b96366408b867516e63c145bb465f8a32110e2f08920840f110c043820714160e0428c86c50cbe45a4902843b060a4e8c546465f90d6197a362c3810716083c546851927b6208c2f08a70840f166c1038aa1040e0e04384835f2332209410386bb8bc22b9a103c35b0b360e041c585190d762ecc00693db040e0ce45bb8299860a0a62006c35b09ea003235dc51907020d7c8cc93a1104a17846954443810e1314221465f90222882221c44309ea0d7c1d591590a6a20948cc8a8888872a242cd8bae873b094c7b7432f8a560e3c39586ab0d4a0e7426e88490886215c109832e88b7327c22d8bb48c2f041408b92b288b74d7c90240878c2e116c043865f0d2f0e0468a465f88b61f7a30bc45b17e2116c043861708b6428c67f461783122b7a22dc45b08ce2ff422d8467010e185c1c08d2b0c2e116c2338697010e34a40c4846715ce197c25a86ba8cbf0e1428b8795227e05bc64181171011185e362845b8c2e116c3f680868c2f021c30b838108b6062432f47098a2a145c576465f89ea2c141c287091bed12c658188111541116e32f880f09ea146429a8825104645a422d920517a5116e04383810f120e24182818d08b62f049a88a3688b70a3c14c8c1687a7201c8b48151082e116c1e984ab096211ec08b87dd064205ba407c4f50a3214d44119169010e0e0c430816f022e197c9028c8310131a8c18282f68cbf05a432f47fd898a2ba23f6c189155d1f1e2618aa48f1f130c56d461d8c3a1e3c7fd82551fe91e7e078806b00bd1c962618ad68dfb0b0c2f4802704711a5e04394050d2e1b1623389208d7706345384697810e501430bc6170cbf131427a865e8d2329c451b861f1519197e1d58535104645a45808d2710c2304a320c5150bc1187688490e504a6402230bc189010d049e1bf81268b1b0da42c645818dda2232011c581004517be27c88468bc313d46e045bd87721aea2d5c35311c50aee15d88088b271cc432f455f8e7a157a2c7c5a50e49138e1bc88da89b31a5c40a4471872211c2132c39104c911f61ad847c866f0d3419b44a586f21902236c3350d8911861bb8379156110861bb837b06f22ad214ec5191d0a0d2421c8c6081330ddc1bc8aae8117)) (q (ReplayFast.packedGroup 6 0x112a064c00309721f6c68f849f0bc100e601c80c902da063425c81890519142e3208d1e851b0034001813703471cd4387413783462bc2064c039000604dc25c844b030613d4064828c84bb1cc444241378072000c25c818d03121f6c09b41a38a32068a01cc03902d90766108828f0cde0b24089810b03b2033c3b5412d8de60d947158211072a0a3c0aa8fa3037606e40be81d9116100e625c812d05fa0034001818d1c2206242858003104a0d9453d80391a6904b609687c104b9112e25c84f5089604d63c481351965127e41287890d1904b6006800304ba063425c8bdb025a146424f880110450976006800304ba12e40c48cb884bb12e412e850b8fb6127e2f086eb19660d7c6ed425d89ea20943c4844b06be376c262825c8897293c6e58c2884bb227453e400d801a0972132c28f072605541d4821106ca3e8c13242d9a6a22a32006c4b905b2003428b8003089624d45d1446f86024b0a16cc46f001a000c16c84b910b6145c24f844b88961fba24fcc89212229ea16cc49f08de003400184b910b60b6225ac69518090b661cf8531096a1fa428587890e9a0b6485e8a7a896b3f3c53d449f88de003400184b910b6145c27a849f0fd21fbc3f285351a6a12d453d450b8fce21e4a2c867507ae0c0444744d983062c1a24fc37b1f9e0e941a78a7e88df003400184b918a6145c9ec87ef0972112e3f2832f8bc2347a0d4c34904f606a49ae832305410b6633186d285335014630428d959e3c64636400d801a05b6001816c801b0634006427390222e8a006c00d04b9099618086631f364d1c09281d9217109760018201897234da006c003001a05b625c8cb8801b12e453d81890a2e003409bcaf102da068a006c189001a062428b8af107ae05b409b400d8712053c28b86ef15e230141c383d702da34d4006835b22d221e414c8f27264e0a0c12e41a3991248148b48d35001a29ea0b6d40507ad04de18293a3001a1b12096c183159d043e3f980c988ce32ca043c49f0fb9002e3f383bf25c1000e00580c9010e060c0018eaf0c4a043c34d852b0de6054c2858136821f1a6c757852b08fe142c3e281a3092612ac46e810f0e4248d41e386e505ca0b62001c201010e03240c1800b02da000c132827317320d2c0964273800603240b6800b040209cc964832e84e7000c064816d010e060c100800b0a9e0996132836f072211fc0bf91f909b210342bf860b06821774084827284cb34540c18adf021a0a340e9c1ad27b104b60968ae318fe1464742412d86f60de4571410d8d460e440a9836706020994147865708de23a41698029025a074c969810d004a0b0c10a82ba851b060c6228ab7035619ca100c0870192060c005820110a63abc31283208403021c064816d0006112c36582010692000c064800b2592310a100c201074a1f9c8b4828d0a9f061c9908ade8897083c059836b048e17a442382011bd6344a197c34b06922dc2146cc7f161a2b8a100c37506f22afa0e8c3791d0903260018a67010e0cbc1cb80d725524a7c296816d0016000c27c820103a2214c63f8375103e311c07580c883a3177c1a684f901ae4a7c6898b951a2a022c1468eaf0cae51a46f58cff034a08bc28a91fd078e0742146cc430116207a100c16d069a0cbc043839701ae4aa494f800b0006145c10080c90a2e13e41a6908b0a6a0dec24a89ad1a262e5463d88190fce1fa40b293171bd621e408085d70be233fca2c861b08961a0c2a7828d2699121e0ab811482db000c0b68cac8873022c1d24201840246ca197c16d24fd09f639f8e1682db0624001800b0d2e06340018adf0016145c043800314ce05b43c3935118860d74256830b0cd250145ca8d1324b60efc07f8145029241747b9881725320b120b6c38b22d24f6c9028339053231ea005c7df0007000c13e800b010e035c94f81890306119c27a8a71190605b41a683752222207c6c887e918962e7425a832f1a51000e13e800b09ea021c06b929f0306000c2f788cd0bbe289421c837522221fa43f7886d0fca14d428a8b9d1b22121a21ccb77087214543f98c988bdf000c0058087030617bc32f84c51a4e14542f088250f123664544465f81ae060c94f84c5173e288c5bc8515123e1782001c65f0016062413e84f5000632d232fc00b0312245a31ec47b0fb9181e0999048853b230414e842284fb002c043839701ae4a7c95481830c0e18f42ef865f0116032413e8d911e3e37ac545427d94422ec413e8b768cbf021c005863d0bbe181c0c1839701ae4aa432f86bb01931bc4296815508fe142433084f1094e0324a3e46bb97662a342cd8d4c8cbf13d4a268613080118f6005818902da002c0c48ccb010e002c2ef8183031213d428b8535104a1e2431e8d9914a518f60c48b808c0f002c04380d70306062494f89170bde022c30384c51b222a22303c4c5175d17be043800b0bbf0e5c258c0d72445121e4088a74887332142cd8a46879301ec0784135904a1902083c37528d10296288836f02a60e6429586f30d5e23fc8c68625042a121c4588135014a041a11cc30926f1081e1dc93a281730e4491e400b900e13d4043800b0172081c21c85ef079214d428a87fd1d5e214c560862506420dd411c4439840e02e40058807010e20b43b2843909623abc42986250bbe0c861b580b323220c8430344b1905a) (q (ReplayFast.packedGroup 6 0x34b42158d3f07822d3c13d92e10fd21ee43e7866104662d3c2908bab06961be462d9409020a0a840d482a7050e15bc3268851262e210430a85f482232be46eb811103f2350c1bd8c5b28ee07e46a181ad030907e60c28bab0696022468481d71a7e10ec647848515f2035c0c1876b1502045c1d08c5b03f207321d0c34b22221f9c3f487d30f9e11d20aec37506960e840ae87e8890b349429181d088770224684818503ae34fc242843b15f112165d581851a4a148c1a58ef306f234b43579371094a1f9c08b916912121a320c2c1851a4a350c60684b7175506160c28c8f1756303432f837706960224684850d0de2121457c8155030614bc54085b70fd2057462d83690f924c8c4098d3f0bf212fc69691cf056e107c266c7d5079a02fa0c2cbab181a061469284b71a8506160c28af9276e34fc0b081cc890b3b9c2db41859756303432f8377030a3b8c60644758b561b0c8c4415d829e05721e4c475079111be1e68eaa8783035c483941108020c3e10b91a2846b12f425f8cea84670a3c237415d820a0a140ae42318ba2429a111c449079a107c01241f983f217e42ff88d5056e196c24241f98a1a516c71681f90cda189c187415d8f9e1e240af815d05420a942668231044608ca0f2c51f0b8d075e1cc8731277e08d40eb8329078206940f2802887831cc432991ec846b1564313872882db17e42ff817c81132eac1a5816d150236643c487e901124444647408981122eac0b68a81099e08d46a1837b1b2a2d3c217860719d212f469642359b321e243f4878d0f761e1c3e9809d06961cc49db83c1120a323c0458d2d0cea048416f882f1b2a316c5a78663061a08d2267cbab150236643c487e90f0e45a457c8379141a34b41e08d43227e4cbc64781170d4637d46ca8b4e8783214c2db8c0c82db05b4104c18315f105b65d5834b011205b46a182092642323a104c08902da082209ec13d1a4908266a1836f0a222eac267866328fa0a3c18083c10bd20b0c60681a70cbe08242db8d7526b9133e6a1852506f22eac1a58c5b17f651dc98b84a51a5a1f9c30981170d4645a479380c1232a0d2c33943c1851e198c18083c1258511363f384cf284d02262268c8f06ea2eac0448af90306364454040b9955a02e455d444d81120e7c5d58d3f15f2060c54085f10877035c94f81cd897e34b2044c08906f22eac647834b0f5e3492052c16917a2170c6404089839a0de41cf8425014a1d345d58d251a86316c25b8369051e36446068a810722054c1698088814b07341bc84251756349462d834b074a3bcc6c887e71a5a2a048b480a510c230320e6c39f02d211340e6834906f20e943f3916908763bfc692440d990e3bfc68e41cd8cfa0e441cf84250d061d340e6931b1b521964206857d00660d042ee826a8d0719f434186af06f20d241d287e722d2349429184a502e2045c060868d87220f4a341cbfb1a5919f61a48673981a19960b485c31a49197e13b8baa8b970d242e1c5c30b950c8e54390a314dd08d6141832306d208d438545698ad20e9232bc37b2819190657c8593981a428c69244d58e620e6434c84d526621cac31285928c47083c1cc836d10b2037c06a822d11de1ed40d28b488c37133c0b7460b90761c3c62d45cba6e20e941bb8aac896b426425a85ca8be330343078cc0839f0da40e745ef8a36105c2328dcc8bc314940a886ef0c7a366a2c5c50109250e8e1bb8279074515161ad85448b031d942c0449f8f3a16021f2c49f07c916162c287e68aef45f4153454f82fa1cba28ac28f0591142e13b813c89eb13f4a2544d18cfa206a25ac36d0c0215dc38844b189fa059224fc3db07f5119e8c080e91d211066107839111450fee2d3826c86d7004406d432f88320ce448743218c920cda18fc1170d5e176a168c69b07f509ce08b85da84bb09e49ac86cc82cf142433792c2801b12e400680031a0d032610a802480870c04311403986920e82006c0c90306000c00680c905a200e425c8167104a21b4139816d1a6900e6064818301920b4401c800d0006097402141678fb60cba021c4b901660dac27a87db065e208c412916910da059c6028321232218942f484d1063e1bcc1ca869d10b2035402141678fb60cbc411916902cd112e550827b15310c7e3328af485a3000c1eb428d980a059e3aa8af08087479c26a820f06d602cc18f80d102ce010c0ab8024819303240018137897229ea064c0c9000612e45d18d990f1204da09ac39b04d10326001800d019212e412e84c51a65032601c800d000612e4064410f86ee51da064c0c9021e0e6c2588134826f209428541359a3e14542f08825105a1e244368765096a34d427a82d109a21a344188b468193043c1cd84b1021e032427a81350a2a1baa09ac535104a20b43b281351cca131469c413590da0ddc38a8a331812162c0968d88821f29ec1ac8af08193119c68f40398072000c09b80c909722dfc0c18a4f026a3662064c137001a043c064828d25ce245a088c28f0222394477882ff0b190a3609b927e821f04dc01c800309722b3c5bf810f197904de0c484b9026d068e39c8d9c826f032401c800d03460034001818d06ba04dc3ed832f104a1e244368ddb051a36644088a7e851b13145d240c9897203220b6c36f0c95032600180c9031a32e2087c519021d032600180c90312) (ReplayFast.packedGroup 6 0x294059805504ca042433181830e621424075812d191e124c2418157033606b205ec0bd202a051c7a241ada04e05140a4905124163da20abcb2914262d4c0ab8b44825b0224059818302ba029402a826502121cc407580ff025a1cc405981831982455c3f387e910f21e240d68d5f1a5906b654381f11a1d066e11981c91e122f746018157869a195a075c52d01d504b66378a4918f212c464a4055814a0154387411182aa0ea40888211017d044607e80cf0301027e0578e7080ab0294337815d021204b418b874d016614bc9a180890306433c28484b521e6027c1f780a52646044414988570522066c14d86f921f2055c0dc823f055a3ee4067902b0ad600bc7fc808100aa06b4309826103ce39642d490f0835b0c5c08490f715024a3c08090fb0eb618dc42a865082af0574059874d025a042418b90cf0a5e4d0c0448183014a0db4378889905863b1444381571dd61c1c02f8095096a034c7498ff91652284c58e8b3b04be18ea096c08906da02943a680b3025a1bc40ec8e2a82bb0224052836d0de206c40ae8663061a1f84762945702ae06d20aec0a50e1e022405280b302aa0db43a693430a5e4c8c0d6823b1d12057423341ada64619bc0d8836d23020ce416481130216033c9228e791d2223b4078415da132215a059c0a50e1e02cc0ae873f0e6a2be464781ad1a8506d6387889700be01cc981415d8112029414780b305fa0e24088c36d0cde1bf499141099982303413c8b4e81730c8c51a40b3832a029442d8088814b02940c49405014a0224059836d0172042460f8c5d15762c6462f8735036a314433f928705060eb427287928213042405c80a501660e2c044820f031a04440e6815d03ca342c57d84fd1b0a4e4a0f2c7e315f1073605280b307160224107818d1a8a343c64a84bf09fa0a140e68d3082bb31e456284fd27b64e4a088ca4904ea2a1a084c0b901660224052818d0e6a06d40ae82070222342c64881091a5d04460f282a11076151c3618110854312fc643415d95062924504883b14f102e605280b307160224107824d06da1bc442c862301aa0ec40ae80b92412317a0aec089014a063405986230716083c42c80d507620ea4141836d0832017c12081a705424824504815d15b90a865438d0f02bb13f49c240b3814a5014059410989fa0dfca4240b398b60424052818d01660624150815d054a34fa0aec15d15590a96647835305ba1f8c3c3941715b902ce08480b3014a06346088a871a1e325486984fd03120a14543835315fe372c08e878722d2186c16d42a184ea2922059c0a5093202ca103cafb097e2bba084c0a5031219040848d4283a7004408a41cd9b961e2c3e8810506a602241b686f1270a0a940d3864504821424057848722d9042605294750167073469f40a5998202cc05281950bbe0222059c0a5021202240c186cb03a6316c04480b3041e1c140d3816301fe0d2414282a10f9e4e520e9c4d5183e2b140e98c9482130224052820f0e0a069c0c186cb1d3602cc0b180ff054e0424450864506c6081c55d4109811202cc0b1820f0732042413442a782a60db460f8349074a0d8c3f486450f9e228415082830f2502960528cc0841313c42a185e4814b316c05282a7062902961e082a7011202cc0b180ff03060d2474694770fd21f3c05283710c8a36a439882090cca1032052c0a515891036608932117a10f0615383c1062b3a3418a43c18412022415380b302c603fc1a48e8d28ee1f9c3f487d30f9e02941b887b30d8634fa1d0c3790b0a51da1b1c3490aee0e92153ccc106c60a9c1bd820906290d8e2c982a6862b342462d86b515010a9e153808906da192c6a142a7998234246068c5b06ee0a9c35a820915010a9e6608d3f054e0de418a8363146a1ad45df436398b60de40b483490b861ad453742a7897e34b42888153054e14ac47f86af08fe4d5c1a8c62d0b4e12aa18ac16919fa31042e58bee854f317c60883490cc90a1e068934a84eb28243f18a8284630d443e791bf0ee1081e62e8b1918bd070689f937d06e104f6056822281130a1c6a1808919820704103813d0112330414782fd02cd081e1438d430112330418a81c1991e062457c9405035b2c6469f413d81123304153813d191e316c1438d4301120e84660413d811233041c483c128122d3c62d8bab050e350c1b1818d03122a0457c8105070e149425f8d2d0a12070409e8c0d040e1c3499486450afa196499287cd22d205bc0b881170182241c41f81ad0681081e35f83b9040e1e1c6cc8d090786027c118413d84ea04f21e0c0891982316c1438d43062a323c1d0c7e303122be218ac08919820a1c6a1818915f24ecc2c942878112330414382a7a80a34fa143c08919821cd438786bf050e02246608e11062a51d40e64287811233041c7873506c64ef47678189191e34fc57c860b093234b2119cc11192a07245a942218cc207e623f84a6835b1ac417d4185820a40e20aecbd1177e1f8c6074111881a321c3ca87cf0b5502260448d09175607e4088818515f2060c5408155191e350c1cf815d18b60da484887e710f21c3c6af874d1a5a14b43ac415d991e060c5408d43050a05740a7837b0dde0d2c7e785610fce08842a441858222323c0fc8bab116e350a088c1f91a860dec0c280891a1214345d5811101ae060c692929f1502))))) (q (q (q (ReplayFast.packedGroup 6 0xc34180829b02e20b2406b839702aa0da438793230c96073436e8293258a0f340648023026a01ac0778075037a12e467084691a3d06f60f084c3037904d69058447026906f625c8b2c826b10f407840d9853605c414882c901ae19a41cb8531079a06f40e1876b026a39f412480d90f623acc0d282311fe24cf48e940d9879a03640e6802481b34cf406c8231034a1c7c9d44249853605c41348db11d89070e1cb866901ae0f340de81c3059206243a58249258a0e5c33480d7079a094408592c10589094606b82ad267a0942156c39702aa0b4c16282c305760854012807306c506f606b828f025206f4128c25100490926156878106720cac12441c3872e19a406b83cd02aa1bc41b493230c96204c0e692c503860d1410a802500e603641a891ba85930f3416e42499d820b2412486e086c7036431483518b7e080a191c4d725790c561a0826a85e3035c1cb840104d2167c10b862883db07b448a8f6683db443c0f68f7e85bb035c1cb92a9026204ac3df8251815a094216dc8951f150b26a218ec0855b415437141c383863b1413440c9819209a2153c35709f2057a152c5c10b8a00a2149c29304d90a86040880c826b0ce409a419d88fe0554283819d0b7508e61ae82388523003414881e4852709a48cf919d0b4e0d02148c29b02e2035c1cb8003255204c409580ad04a20f343df4265841e0d9452e417b80d205ea128c215240d04b624f812c849315542a886bc82e312e40b841e790b606520b8c17103ce0032100ca8d214629c20b8c25102e209920c2c16f240a045c4278c9882e306140c681710522092400183830a32130c100829302de48141e18117109e31ca100c4c30f2a13dc23f85070a8a0802124c4f70006428c4308a8d0f2a11fc124429180060a4426183c319e50a46001823b0786517c851892082e3063414880030702141c23f8171018a0a4e26284c30786336a0b8c4f7070614640b887950a8a116a148c0030a560ebc1c087ec84fb2b9c30f8b0484cb09440c2812f04fa000c11d8b03031a000c1328a0a84fb04bc001827596020f0c2608ad684cb2b9c27c847f0a0e09942a28b0510fa35e2132c52b0d361f141e1847f0336237425591b923820f7212fc86114e1096656b846915cd092628385448417010c1244185978204bc4458251001a37c4557820b0986003411d818d182a0994261800d06160d7412f8185051e0964124426587862faa12fc4c3071a1e54283847d078628b212ccd65146d0946097800d1b1e49fa11dc50d04f908d62ad938a80a707f402981c682f705ec7f78e588467130c1e18ca0819f033c3b54231836e19c2110c61f1969086e6bc8a7084030f0c52c412f825e00340c481ad89860f0c651415b89da086a097c12f17821314006812f02b6058e25c8c5282b7056c29786f3025e055423f91cf083a0f0c0b1869b06a222f20b1c4c31875056e0ad812f030629020adc00d025e056c6258231097231620adc15b025e058c100834d189a06b463342018a5a1bc40aa91cf083a143411088d082c704bc27c850708fe058c1188c6726b60802118c34d0359080623f8c69184a151429941638786130c619412f898a058a069c0d3025d058e00681630402060c51b420182c60804105c4b909860f0c5f2420182c608042518c12840308048ae80ff03360f0c48942018f121fa448c41d981fe066a0b1c4c503b2058a0f3c3c30401076600681d9001a079c103c3c3097208062618ce083cf0554379852f0d3622f48e783c311ba1c8496341d983b20792094c1290ff507961e1943483b314bc3798155036b473c20f819d883a0f2c15b84cc82c7058c0ce839f0a6206d43a6881d001906d6454800c833b07640da800d06ee0e7c2988bb304ee0bc407f870f0e9a12e40bf819c83b307640c18a21096e29c20ecc00d069a21fc26183c30d6506d60c18a8c82c700340da8163073e14c43a5862f0ff208046a5852d0cd2234423f83c3115e1b7c09891c109550736334848302164bba0dac1b5030600340e4c4c30786297a0dac00d02c60d3405b862f0ff207240da887e83930d340d68d270336234408581131159033e3fd80ce836b12e441541ad8c3e21fa0b1c183035a00340da8163151906d626183c3143106b6512800d035a2ecc43f861f173906b60b181ad1a95058e25b81631a5106b625c837704ee0bc407f819b033b0f0c2618ce682c706740b1419b8cd24a920b1c3770b6e09dc3f387ef04b2082c43c87e502c506161e18bc882c715bc27b85171af2516429a86370986193c3be885082bb054408e856302d6094c128931c82af0de4740412d8706469a088c2850dde44fc118879481d747741e5862a817701948ea804881733e4c1fb8f8c814b01141e8408980260daa03cc07900ea009202ac08900aa181499180a50312022402a80a5103a0ee40448055014a0db405b8605232238bc915862f031a02ec075818501722822075c0890e82015205dcc49177e2aec8518c5e814b022402a860506da47e40448055014a1d3440e40b3a07205247c440a5811201543029323014a022402a80b70c0a03d412240a58112015405287410112015430280bb0a5e0e6c40e87310112015406183390f4e12241e18111046a150469740a58112015405b87a7032a12440b14055811202cc2ef80b303120294387815d0112) (ReplayFast.packedGroup 6 0x4d626183c314c504be05b91aa81170034035808b09860b4a045c08b001a060c09a408b81160d2428c81d1030e022c1a493710fce21e428c812f261619d498b861306f2020c9b680c1094a045c8ca412f81160d2428c837926da0304252811703a22fec00b8083025e037464d83910d460f4a097c0170b6902d61e1945e811706340d6800c810704dc045812f02c2020c9ec87e90f124d4405a87e710f20612041c08317bd058605a8083011604bc00b84b917c2302c51d84f9103e2f5c262813318361a8ca05408381160624041808b025e02d40b0821b11061d949ec8a5282c70f0c5264161870a13e49a8881f0f0e088430441378312022a06ec0171a6d020e0458189002e022c09780b50106043c3f4878905b102d60c1808b801a022c05a83c30f8d02d60458171157a04dc05a83850116005c13e84e910fa0374505413782e2022c55e80b50a2e022c00b8137031a2b4209bc34904fa4c5a05ac08b002e2c12049c01718c9022e00683c3002e130c0e140839996005e0358083012602d4631834f001a005c55e81831482141c09b80830116005c55e80d7253e058a00bc083001a024c1ac84b9098a2904629801718c104de61084b92222076462940b58116020c00681d70885024e041828d1855022e041812f02e22af40b8800d0106022c1ac8093148212e400b8c528127020c0b884428117020c14681711855020e006813709f212e49a8879110ee020c1ac881f1d2e0c749c281a7011637bc2f4822b016a024ca458aa1033a2e8a05ac083026e13e440f837726a21e243f48e0f06b212e45578c0502c22f4a045c083026e13e440f837726a21e243f48e0f06b212e4006808b016a075c69a8b031d1e326205acaaf180a233460a4083826e041425c800d0106022c14d828d016a075c6648f0d0c8a141c65c847f094e1f1205ac4b9001a022c14680b5039a32e205ac13726a21e1c8b4828d016904de0068083036a081c0498137033b06740064207836a0034041808b026e073629781550de61a6c45e91cf083a2d8c96341b5862a020e006808b040e005e34d852b02a61bcc23f91cf0956107420f88dd002e020c2d394331acd02d60e68ad08117131405a821f151213e41ac84b9103e2c040458d32816b003426281b503060dbc05a8d6710260eac10f834904ea2ebc5808d2717f6074425283ed1a66061c08b8c13072a1abc17d829711a909d61a480ff0c0a1e9c3c1864508c20914a3b81a70aed087e26283508117058404541b5836a060c2628345036a0a3429883d706a209d41bc8375043e2b2213ac00d016a0d5427b850f074a1cec3f785e90fca0eac29a84630892139c13a852b094a045c25786ab0d4a03aa1a8c28d198d0d160da84c509b20a342628ccd069214c428c8bfb03a20d1469c4291801a0f0c14841b587ae0c540aa852b001a1bcc0da4345843e327218ac28d24fd0b261c782f10c4e3d3a146c2c9001a0ebc295828d03ae0f5a164c00d05920e0410342d3878630e2164c2c900d6110a164c00d031a0b24169845a85e3083c1af91ab28e623aa146c28d05e200340b883af0a56058a178c28d280a0bc41469405051a003425c93510e460ebc3c3852b22d21314393428d82e20a34221838102c50a360c684b9051a0c541c08a7a862b0a34178c18d08b50a360c482f107024d443c3916909720a32178c2c9001a0b4e9ce82ad89860ab2164c4b90fda0e0469a42ad878633c2096c15102590a9e03081388547038c0664293816e18141b6919084fb09f4557426584ca32d2148cd2908d233ca132c4691945098e6328c2b09a23082111c507044504f6283813c84a30e4499b420b860e082a124c349054508ee057826482e30a6c0b842398de2150a118c3330d51000624e8000845b1924151420b8732484a0f3c3870dde13e40a78df70a6a2314411882508ae18f42a241e58f0e1e24a30916910f21a220ecc47d0fd107362028bde838733d466c90a317cd068e405815e830b086c51b408788aa021a0b3c2630085056e277815a821717a401382e281b3146438440a98de60e647888365016e02a4a398792815302dc049826501b20092035c531053605c403580a9001a079c1b2820f071619dc05b9473120502a60068d8f00d614c4054819481a31a7423840a9840e0a6c0b880a9021603441e184c319e9034603580a901a204d41c38167039201ac09a81850a0e0f0c23e8795071a130c63a418586ba082a0b3c51915162ec40c287950f120764153413587861c92085c38b034503460068d8f015208ec035927e81530034054806b053605c42988d8f032a08e41e185d1285e36c403a40c981aa08b2054c53100d6363c0ca829b02e207941dc838b06ba042c1e580c881270854068841f0152024a06cc0d52589032606c8135286e0322085c6b90e8a4c8c33785e90bf2009c0e18167268e0b141a2810b042a009406a80732555070e99185e9004e0ce496280d101aa11ba0ded0ef256104d61cc871f0d4a0c5206cc6270d56440a064c1a5220501d647a80751c7101ae14d81710bbe01aa03ac58911e901ae006829b02e20a4403a80d9031214c403592590c4a03241e5817681930a6c0b8807501b20624298806b24b250dc1e581a480eb0a6c0b882f1053605c414880d906020b24298818900d61d2c33486df20aa1002035c29101b2)) (q (ReplayFast.packedGroup 6 0xeea065c2d3028604bc084908517620c2c5d1811f14421d0c28f8169256603fc40b866902760b1c37480cb0159050e0c782d28263062c169412f9442041414d8501025e2e8c23f813117660e1c292814325662ec40bac3bd0abd050e08b811d0bb61a8c5bb413188fe149c28087370d360b4413887c50686169c19a84a726ae078a097c501144204bc5d983f30b2e2ddc1bf9485097a13f45c68473172904be5108387290a13f45ca83c3097a2e32095c5230a8d041e08e831b089a44ca05fc55104dd02b67a98149202d023608f8121158d00f619e803d0581022e2649230809f01540c6812f03ca0dc42f484ff009e12b4432836a809f083c1af80b70482069c0c6837100aa07941ad812f0bd20da46f788710fa2013c3a280a905920dac116836e809f083c1af80b7048251cc097805507160eec154818d06e20dac0f2939d06d100b602a8189092a1d3c482802d062e013c0ba84a92002448c86f859d01163e2c07780e921fa44947e28253089e0fc4150408b8b3a0fe446387ff261a526a027c39b2552035c00190fc805b01540c4874f120a1a943d885a507361bcc0aa80bf005a4aa406b80df01ce023430c80eb0e9e0f6483d912f1f3a0c4c95b8143207d00b605f805503121d3c4828495030612a401680ad07b21834045912f22823e7487584c70626052491f903f0ffe0ad43b7804f219902b6016805503121d3c482812b02ea04c405f87b10736055405685a50792233c189827f0aa6178c2e482af03fd00b602a81890e9e241425480bf0d4a1ec424a81a5005a0f3c16e402d80aa1d3c1ec860d225e444c8a08f9d06260fe40db90cd005a110487540bf80aa06241cd852d0306038c074807700f6060405f8107042a09a2083c74f120a1ec40839207043209fa083c74f07b218340839113201e43ac12983d2820f041c3f48789036a366411041b58116131c0da410784ea088427e859b013a0d64083838c84430eb414882210ec60a3213ac3af072e20641a8408b87560c5413a808b0559098e1d8820703bf04249ce81e6824f0d8c103838503f2049c1a241af843e218411941a387f200b40ef804f0ae6379c14487690ece471431881af1b7e21bc7f3419d872a0694135410985f604240c58abc8213020c08481a281070bec0848c2b033a2904280808318a6053423f847908ee03b46218c4b0a46098c63287c3184248143ca87891b3207c45b980ff28e6124c2dd85830c720cb4121426385f6020c629814d189611dc621841701ce11e4084819d14821c4c2008b73035a318c13190a31781098e0ce8a41076a21641318c60880306745208c4309fa0bec2938d990bc21e1a041c2fb0a020674520810918560de450691690fce020c7e78c6481070424615837905f628343cc87610a5214fc23c84771872310c62585ef0106184c1588bc08213064c17d40038006042202ac00300a90f76001940887b3000c98f43d7800635721eac00323610f4e0018b648783000c4ef43b1800635021d7c0031a190eb60018a848757000c6854397800631e21c6c00319250e260018cde870b000c6964371800628221b7c00315890dae0018aba86d3000c57d436380062be21acc00319890d460018caa868b000c66043158006330a17dc00318b50b660018c5e85a7000c5d542ad80062eb214cc00316210a5e0018b508523000c50f428d8006294213ac003150509ce0018a1284cb000c59d425980062d3a119c0031a4908860018a34843f000c606421b80063422103c003150107e60018c8e83cf000c69f41e580062bf20ecc00319d9075e0018d42839b000c6a341c9800633a20e1c00319dd06d60018cd2835b0e1c292832510fa1e546b6816f0cea09ca0d1c00318b6063c0018c2b18b629041a68ef326e2314c3f387e90a4e11fc6cd832518ca1ccc631419d8006063c62d405186f601420c3c6ab20450616282873d0a7d05fe37a86f7005105c6072939b20f1058e1a781d0826f1cdc09b81618732403209bc693266504d646785d081bb0c9c7f140d9908608ac1178fac816b19841ec93b8812713fc04e88110be6105c43988050865022e2cd860f1831020e28f8861082e0f5423280c508b901ae0358db7224d01ae32286c31b6e44a200bc51d261500361108bde800701ac0498189002e022c049800d0006020c61585070972314c747847d18421fa4848408b8106024c06b8397001a000c0458c63098a143463086610972314c0fc92a88127000c55e80930a2e005c0068003016a141c1e18c4b187211a40f340b5816a000c63184c50531024e0018092816b000c55e801700060d64615401781162904001c00301ba13e40068083002e12e42619351020a1e2478688250c8a141c1e18ce108fe124c02282dd01b214d412c80b503ca336205ac01719e9000e06e800309f24d443c48825016a145c1488534816b005c6a640038006501400684c50559000e05a800306f6102c06ec00d01160722001c00d016a145c045800309f20d4c48b84b901ba05fc1e180ff04ca068a06ec2330019000e25c8a4f0006130c0b140b5802e003405a80dd09f20d4c9a884c30f1205843f4881f0872138a06ec08b002e04d205ac00d01060a4c09b84f90972130c0b083591d2e02d40b88e8f01b905c600b878f085e112a05ac0170169058600b83c3194904de0458017001a) (q (ReplayFast.packedGroup 6 0x75c3a5856921fa0e8410f40cf821206241a2822104324e5c2ba878903ae1fa43b5810f01ae087a001c1ab03de0d1406781d70432000c0f38301021215d4110400383de033c02a874b043206ac1a281d70306081c2ba842b09fe04241c2816505fe04cc94f8e8f01fe038c00141ab83de086406780550e9606ac1b140cf819e0d140f7c305037b079c094c0550379033e10c834f019e0d8c09481eb822e077e25281cd8a4608ca094c0cf06c6086402a80d3869e0e7c779823d0709033e10c805501a607340c1876b040e035c06f80e7043e0ddc14085710bd204240948223019e0f620e6c219069e01541cf811705da2414163874f02120c1c12c8183040e13fc9cb85711d2e04149cf878b063a07a49bf419d837a0d141d886bf0e9e06ac1b18183040e13fc0e681d70f8606720e6c183040e10ac0b2838501fe04cc94f80e305b506ae1a2834f1de64dc41c287e70f86075c8b481ab035d000e001923a837b06fc0de8108837f06240c68363040e039417e828f06ba0ec46b28795035d06f61d8939d01b104d67b683db1e7503de1fd92ea81cb064c01e404f84d20c3c136403d831a06f401e81890432081c0eb93a106c500f609a8259007a04d40e68305009e039407b90fd225607bc0f58f8b037e42b207bc03d009e04d40e680e50d4636c407b41cd807a015413141bd809e1a7435781e7033b12fc1c240f78b7a03bc07b4135860606f409a819c837b0c0c01e838b077620dc195890701c606f20cec30300aa013c01e81cd0e8a1b446cf81fc826b013c1c586a70f5a1ab409a93bd0bee1c7c071826b040607ec2bd8340826b1a9c1958907033a1db407185c502690736027838b06be083c36091a101be16948d588ef05e2499a027c19300aa013c1d8413d8a0a0152027c13d009e0c1401e81de809f00f4084819300aa0624027803d027a0734235839107620f741b184ff272e4e143c38283063a45a417a8a0d022e0e14997910303ad07360c9805524ae0d7c06f91910bd2041425983b0827b064c06cc18d040d013e1c8804f2181032606c92f4809f05e406483b7009d044e0c28b130be62d5a064c39124c1013e0bc80c9002a013c089819300aa00f41c8818d02f209a4071813d037b367c0fd413d8c1a04f47c2822707b23e1a09ec297053209cc2cd82648227241c0648015009e064c02a80e7234a04f2027c19300aa06243098391031a00f4107805f232223bc91185e9049e499c060804f203a081c16c81cc81930e440648339052a083413440f787ba0a8a064c39105e500f641a803d032601542d882fd051e0d741c8924b01ee032438f811310661f6416182690bc61d142c3812482271c7c02a86a30e89032614782fd031200f408985a50d624c0492e403d83120bf41ae87eb072220d401e85a504da038c2d081bc807b0d74147883505fa0b1431f92d3007a0e441f58341019209a20dec28f0d62492c10181bc82270a3c17e930106ba0e44196828f05fa4c040c48391050e497408988ba865b00f422882c525a64dbc32e83ea86370c6c0a481451e690c6e7d081471e650c561e88045290d0bee83481471f010b762ff855c83730d9416e8244813f0d9404f81b905bb0cbc12040cf813e033a16cc87b05b10b461b9854d08410b2683581471f05016e5a0805b153102e605c83ff07fa0fc47c742c78e9e1edc3a540b98172100c1fc913485832c7c5a0861f16b100360068cca82fb0e540be88b109a50abe1b28514855b10d489042a1872a153a146d0ef24f10a2656784bf15a505ce5688cb519960e0c29180c502e6187c8f942758b06155a10dc33f0ebd08565298a8904ea29ea0c2c21b016a064c6564175a10a141423f8174816b086c156821b051234540c28479051a341c29380b51a220abc15040b58436061429e82891a2a086c0c28479051a341c23f8501016a063c68981ad14cd061667f82891a2a086c0c58adf042a063c53382af1a22061468981ad11963c0c68342af88563f3c1678d06842b086c280837b09be149c683811f28ca1e543cb879b0f721f3c3eb8881237a34444658d130e7a4d0410a88850cc24ee48428329172a136c24985e90212142c07f93cd03522fc463d93f516790ab60c58ade8513086c144847905590a2610d82890a0214a40c5853f15be0f540c7819914ce0c943f442ad84360a241488d11098e3352148c5010a520b4434d859711ba173c1a1428985220a22150c18f14cd0a46683821b0a02165c23c828d897a3352144cd07045a0d341448ef315bd0a260c5821a84ff14a4199820f042622fc806417182e21ba213ac6bf045909be1a68ef2845b08b4137805506c62a5c1d8426f831e12fc544422d831608860c18206843301541d842158e7a048a0f2c37b1fd5078e3f383bf0635022e1a78199094a022c3f441b78a0a13aa0dac669290d060631b85d50d1d059e22f87e882871cdc3d8413186020a3c3f381670fd101c60388d5e825f041408440cb810a04c4550408597460b4c0a8851f028628840658b81069a0de408f9465025e1e543cd81090f1221b4440908517621bb427f92b31042140433480ff092611ec3e5808503a22dda042c08505a642145d883790a3e24441f9828f06022ecc7f287190e361fc46f78b670d021a1c2ec856f084e428c20d40cb85a61d0c0a1812f02120d7418580cb06e6) (ReplayFast.packedGroup 6 0xae0688cf300560722068c34f016a2b5c06c80b515ae07240c781ad14bd02d60c581c8805f33841928cf280570e7c842810919461cf49a0802b02ea034452f8123068e0ca497e8661210a0dec67080cb03162b5ca42802f02ae1b2427e8b3104ee31d405a8be708ee136c9fa402f81ae0394080802f069e3bcc67140d78206035c02a818f0e7a421452f834d28c63bcc3f48c350f721f3c9dc92fd020a17a40d48b8a820714941a7819903a23bcc63a8389031e297c2ba81311869035e67281d901ae3bca080c0e5005e33da072c055031e297c1a680d99de63382068cce701a2297c06c8ca5038609bc1fa40d98326070a068c18f038500be06c8ce5071226440728ad501a20d3c1bd83a50fce21e4993852522d238c425287e910da1e2492d8def0fe220842b78647005e038408d8119010219e42eb87f681cb062c1c440d98a3a19ec06c81d9069e079206cc67b0a3a079406bc18f14c1034e09d90ef00c20c1c03e408387e631d439b837700562984069827704f233cc56b8b31171a1bb40ae8283050a020c18686691b8d034e39b802b01a6298452f83f306ee14a41d387e90f124bfc14880ef0276061425d80bc81a7140c23b85968057297c3ba80d325fa11dc01583f318ea0df484280d716de179c61840d78a0a0fcc63a86610e1a0c9c80682710cea3384065827709e500ae0158ca281a71dd40738be707324b042d740d1831e296a067d2d107a102a6293800280e30f1c03840a387324c4204bc18b0005021e2c18047091a10741e840718e3e50dc0d2403d84761bcc1cc8f11041a488a016c1450949005e124917d1c1d003e8d485aa8007000c0fc802d06c604741bf8017001e08cc10c852309960362016c189002f00b410c800303f2005c1a2402d801e0d141a4800303f20d8c08e81de802f0dd406b800f8212003c1ae8219000607e4016830b03120d8c1bf818d040e0d6c00b8795227e28340eb8381070900b6069803d070a079c016821906b60362016c00303f22c640eb8219031a081c26381c9078606142cd82d3005a1e54043402d8432063410384ff08fe0e3c1ae878910da005c2a28d8910421bfc01684dd0b220e3c1ae94731f4606ec1dc890c805b17a404a800303f20dfc0a882190dda0a0c7228771044a0b4a00bc21909fe21b437f87891042000c0fc837f02a21bb46b282830ee2089422f82d2801f0424007802d070a005c01ec4bf03cd005e084805504320d14007802d070a000c0fc83750d7e01c41038017066e0a0432285e910960f641e184bd039100b610c8345000607e440c800303f21f9c3f49169005a021c1b1402d807a000c0fc834506ea08640c18207066e191404b845f0059025e23f852b0d361f1437284ab080e47fa01ec219068a0d3c00181f900aa075c3a5932110320d8c3f387e9030621e4436820704661fc427f8f210c8a05c40f3400f821208641a2834f000607e41ba8055007a0e1400781d7264220641b187e70fd2060c43c878910da081c119925b1bde3c842908d7901fe079c38d821f0336184c84483d8801f08641a2800303f20dd404b820709fe003c186828128d217a404a903d005a0652007c219012e081c27f852b0de6000c0fc834506ea015418b869b01460d8c0aa92590736206414094690fd217a404a847f08fa237425585070e420f7c00783d8814716e404bc3450306028c04b87e681470864001881903f1025e00181f906c645a4043c1cd240900f61a2803d00e308641a78ef3010d00f625f810903ce0c3400bc259000607e4090810904320d141a7820709fe005c379849506ea0f0440c8281066e51a409387e70fd215bc3e9878924b6040c080803d0d0a1a2c327884d10a21d4c3bb85ed0bd6028c1698185010202a40c8821e807b042410c834f000607e41ba83c105c2097416f81cb043e0a0c145883d0c9e0b4c42680970ea1005e00181f9068a01c40eb4003802e042401e83450692000c1b181eb019d00f6001836301a2075c292803d043e0e0c00b818d040e08640848617019d034610c8017031a081c27f803d043e000c1b181090252079c1c08da70709000e0688003255e06f2001c003043e005c084834506ee086406bc5710441000e00180d1002e0424072834500aa08640c180d7019e06741038839022e079c2b884ff04164e7c18e8e97270a07a412c40d183ae005c0c48183068a08640848575040d005e00b8207021a021e0c18362802f005c0868362802f086427f814f021e0d14376828f000605540d581e722a60e1400b821f01ae0684169813306f6075c414869d01a20964119817b04f6146c87881e31ff2021c87d4133821e0d1410c81550356079c147800322a60e1400b821f03420b4c27f829b059a04cc0a9871310521a74068825902f609ec8789183082a43ec2cc856f0301054e147800322a60e141c9834503ae1474985867523b1005e0878345051e000c1bb813302a619d434e801703ad054e1c9800323b104ce10c887d10f204ca086c10f02d2065408783450356079c10c834f021a3bcc1c2410d8006054c0eb810d043e428c11941ab80aa000c0ce415386ce054c8c686af02f104ce6b2800b06ca0b4a087c055037d034e0c48362819f086408480cf06c6034c0c680e5040e4e5c3c39169035d034e0678363043204241aa8055068a034c1a283790006)))) (q (q (ReplayFast.packedGroup 6 0x34074818b032601b4091818f00761c3c18c81c50482083c3178215030a042427e810524421e2c3c2814b0042048402e812721ee016c08f82791809011602a836d02060114273848311f201e2022c13d06da1bc4249821b0e06091a01fc0ad006705140a38f46804f04c40a281491ead008613e811f1055007600f801b01b5003600e813300aa04f41b686f10eea062c01080f1012a02dc0578103006614e401385572646122432c849104364dac01f800d04d209b419a9356801b04cc02a818f0c5e02cc00682d102121584348403f854a080a013c01d0266008402a80330a7203c41b680af016e040c1e38095027a062c3ba818f0de217a42fd82f9004e13c4247847f0906120402f802907c6011405c4033803a04cc01080f106da015405780b702060f1c04a813d03161dd40c791af0e1a05342fd823f0cb21244019803f008a02e415c8f8504da0b0405940458b3e09b4059800d030a20ac13e94650f2a1e2427a8690807f0a941024021807e4c8c2f4802700aa00742e6866f0e1e03040c581230a7201142b6948702760082022c6f10916123c0478238807f00fc06f836d00aa062c07a8045003a0304091818f048a09043028601212e083c10880db0092006c0338115017202b4480805c808b02bc044403f80aa062c1b6803f015e053a01fc0df00aa04f40c5801d024600fc30282930786188401588f70092020a01fc01d00aa0db408183c7007e196446485c1040500fe1b68055018204f40c5801d02461c443868539008a124ca4384830fb2008602e80ac803b048c09e805506da007401f870d031600840788539018201a418c8129029f06cc044d1cb011104a600e87a7027a0db4388870d00aa008429c8123031603c40608069008a124c24194870fb200fc399818f041a18bc05e8129105609f47798bfb0d3d04a602a818b0246029c02e8149203502f65ef812102e5029e7a681451eb101162f4802700aa063c02281150916007c11c4069827a0db438885e9004e1e9c3788069056a090431c848e80d3015401f85b3062e521c09e836d0e2217a401380550e1a1ccc01f86f122ee0abc154837300d201540c7821500ba0d3408d87e722d205ac13e8ae70f7a2c12034c00d051240746654021803a04f41b687110bd2009c30085fb0e1a015401f87a702461bc405382f90c6a037c29c8239091e120c240805f00520f8c05c82a50f3e0c6418b82e50b1900762c18645003a02dc057849107a2122433786590266048c18c8313017a02e4094805f00d20f840104129a4ca0a5417481288267064c02a4129817a02e40ff8069046e4dbc1d440bd86da07d415285fb216d008604a80550246063c0c980df06320c4c932879f26c6069c084821506a60414449401d80aa062c091836d01e2064c09482410186091c121801d036212442fd870307de07d41898033029a02e42d3806727be036c00f8139004205240a28f5a804302f407880c100aa064c0c58123063601747a090130042406a098d019028e3d2a094c055032603c409e818b0246083c10882130112036c03380b902521c0c12281f5003904a61b691af103a425c3378659054a0c62091d2fd00a90406080903480bb01540c782150242049c08e811f191201740918d3722d22172093c05515e22c0404680d100ba2c12091c11f1e4e34da090cad1023e32e208dc2d110c504660c2821503e2331c25f8cb8821b07dc2e84103a12e09d41e84101a0663f4c1eb903681cb1b1c0728faf04563f22072c229045e42ca06ccf6104523ce2058c0b10489003e0078f1b0ac9035e8e381ec80df01bc01540b9882602e401540b582ce475a041c2fb07e20b22015c02b194600be0c980028057020c015802f0392043429487330e1e02d4231847717ce062c0848ad7030a33641a48157020e1eac0818ce0816b0724041810d0e660462041c02b005e33cc5f380b515ae22d466c402b805e072406c802b19e22f9c679837704ee09e41a78b8d1662063c06b8a5e8057020c01581c90b5a33d206cc083005607243ba8cf4810700bc01581c908c611dc5f38cf5030a336413b82790a522e3459880830e661534282836d00ba0e6c8d78c7515ae18042fd87ab056e05dc6708cf10e1e20ec08440838392063c52f834d005e2f9c1bb8cf3010633c406bc10101b206c43fa8c74810707240158cf5031e00bc5f380d7039205a4041402f8392063c66c8a5f01ca046c04e81c9005e11dc0c2411b839200bc23b8a5f023613f40c2411b94be0394a35878d100a072401784770236118c08683990a5233cc0c28733082e10c4396872b0bd216943128826823700bc23181c901ca13fc23b818519b217cc6cc809d0acd040e3578c74805f07240c78a5f021a040c072834b02361ccc017411b839204663d4810c805f33cc54b802f26e1043e3c487e928c504360158cf4820702d456b410199e60c8461c40e5805633d40e4818f0732072429480b514be0d3407287330a9a073c396872b15362e245b785a50c4a0de4291882703a21ad463a816d170d039607287e9016a2b5ca318a5e81cb297c1a680b5039203945c78ad9007a30f466e852303a22fec63a84a5063e3392072c789171a00f49cb8c3881b30bfc1b0402f805e1fa2015c1c91ade07240158cf101a233842938fcf0fce11fc6cd80d783162b5a068c42b0459) (ReplayFast.packedGroup 6 0x6345b68147031e06240a18fbb02ca01e40c6802f01e6003a0a3c18d229e03bc0af818d16da062c0a391c703f5051e0c6818b012e039c0a385790db6070a0a3c57903ae0c1c09d807f03b2029c0798147023230120ecc0f31055075e05283d121de00fa0afc0e704d900d61b2803500fa42d401240e58fb2009a00cc01902be470200cc3e7000a11fc0548191017a13c400c83d1014a004407241d3812e0a32072c19101ca02f400982d682b305d40ac918e806f02a45b68157006d073e0e48595035d053e0a780b3019244da0a7d13b01864512001c14f0005073612d8002839742ec001411b8236000a0a0c1410005041e0838002819f033c00141c9a91a000a0e2c7490005039607280028247048c00141298252000a0dac1b50005070e18a8002837f4bfc00141438286000a0d6c1ad000506f67f68002836f0c9400141b38b2e000a0d7c5db000506ae1588002829b053400141a987e6000a0d0c3430005067621f8002832b1dd40014193a90e000a0c8c5010005063e2948002831b11e4001418b88ee000a0c4c7370005061e29f8002830714f400141818a76000a0bdc539000505de29b800282eb140c00141738a4a148c69140a38146000a0b8c5a7057d05b60018527029a1b4402d416ba296030c8a141698eba000a0b3c30d06121d1a0b2c18f0005058e8208c37215d04ae095800282c341ac059906c82bf0044422415d81d203aa0abc5790ba502f60ab8ef7017a35f20abc02b016636020aac0c31f8d002e9d1800a82a715e419d4131882e04c20a7c5030c4100e65808039192d052e567811d18d9015633780548293123c00cc551027a00641f4411b90da204408d41418e7a4ee209ec5530796108a09bc34d06962882099c395243d00b61a6802c826313f424b412b817214f409580db1f2202f489e412f864e4b02096c12d200e030c802412d81660324801412b9f3203247c84129a90e05042c54127824e3ddc06d90fe824f030c0158f748247149c8e7411b864a288208cc1190236095c129905682373f5c12a8fdc8233414483182611fb1044e5c08bb3174610ac5d74111878a126c1564023851e0d94a39820f04761dfc1c88023048104362bc920e820f162c2d28046820744140619100819f00ec06740e58a02491a000c00101860392080c20d085903d688090e103ba42c2015c3ff005503ce25e802a81b70fe401540c987ee00aa061c3f1005502f6201802a81670ff401540af8a4604b202ac1b700a902b62958186813b421402a408989fe1512042c08f053900b629284ff005a059203fc5790149006e00d81d2801f2bc403c8a7b1912003c65c40798522000a02dd28308fe23ca007c0030a521cdc08e837f059a05a403f805b2672058409b813b0cea15e40078109210a00f404292ff01da11dc0c2860d1b2a02740898fa6801f04741bf800e80b701fc1a680030a521cdc02d80ad163e01e497f800d01122d5c9cb8108815b000c2948737015a4bfc23c8291005612f460240ad800614a439b807904f2041c97f80890211016e08e837f02d21e1c3c491690fd248140b5852300b60e8c5fe408980061cdc13f836508ee11e407691c7048101fe00185290e6e022497f846308ee03b41488185015a0424842830d0cd223c403f40ad89fa000c294811d06fe1594a428675180a1eac68f408980061cdc08e837f02c204dc33a857901120424007c00f0992151a044c30d0cce1ba203fc079182a058c2918bfc80f3000c03c82770522032a03cc34d020e4eac0ab81090fce1fa48b48789240a2184264815f01fe000c0da8d1e8073331c01c8d49069e07442918d268073331c01c8079001a2eba03cc34b00f21c3a01cccc702120d2403c80391a9601fc6098107001a52a203fc00302c219d40958d2680730424663800306fe054489f91690fce00e4006818f175e2a24082811080f3000c39993211a9501de39e805480e708746cf80c880d701dc039802480bf1b6c4cd405d841a09b2006c055001a04f41b687a300aa003429b848900aa003423c8477027a0db4378821b0485011600a801b00f9007e208810c801b01540068123031e007c30287a72916011425085cd0eae038c0c9807f092208540978100808b0034074801f0c0a0c8c02a805d0a7201ac255877502461e9c07180c3007603742c1948b0eae01149e385a10316017c03091b90526063c0348101020a1734084406b801a038c02a805d0a72007c06180e90c0a0c8c01d80dd0f4e160ca458757008a062c02f806123721dd4149818f08123f4401585cd021201a4082903507fa40da034ca370402282a02fc29f095d011619c88df05ea4f9c118401f80aa00341b6805f003e017402a8539001a03a4a39818b027a0db4378806308fe086c01d8247048201f438193a50812521c896834305760bbc8dc401f803e01540c581930246063c10a8cc7160209bc699401f801a011407f80690cde03a402e80550a72007c3ba80e30316064c091818f06da085403c821104820ad46d2811900d61e2407987e904da046c05e407980f2020e263802a808b015402e8539001a038c074804480d30034074805d00aa14e400f80e3031e4e3c022c03b0089007ea39813d06da1bc400f84830411017602a800d06da207402e805f80ee01ec081405d80aa04f429f852706da46bc300881d0eea)) (q (ReplayFast.packedGroup 6 0x20ac017816b00ee1b4436e82f7022230245e78c0b17b6226c555401981c6002200bc00901c6093400480111b4a05d40d980970016005485280a1002e1b7401340158012369400a84e102ea004484180091b4a005426f92ef00be006400e818f001602840088447003e009e079803e804303cc0418c06803f1b5c91687030ba202fc47e8234803b0024071826c8033167c0048da5002a063c2708175002246ec84140158af200246d2801101d200542408323003224940d28866803300246d281cd0022005400e800b012e120c15380e3014209b400c861d0232030c0a29032803300246d281cd0032007636e899a803300246d281cd002a15e41d9800b012e120c15380a10222301200bc009012e002c05080110c3a04640618021223d00560048da5000a042c0048da525de073436b801f001236940e692ef0dae03a4008800b0142000412285d10012369497780150ab2073436b810d000a056404b8579001601ac00b82a102a604ec9f0401782ca2884017800b022500560048da5245a0732005c009015200546d2809700c611fc02c80050246002c02d945d083a007200ac019001200ec054806300fa07f423f8015019e0734002805905c6009c04b81590796073c45d80fb022e05d4278841d032619140178165002e00d40cd865d057a1d1c01480ad02b60dcc0158083198d00ae0158a0b01162a2a015c33717622c0c69483ed1829005e0048019007602a4031807d03fa11fc00a80cf039a001402c82e3004e069c0ac81cf1176064c32280e901c600bc04b816500ae4cec0b480dd02e203dc97c8069021204147868cc9002e3262013c00d2646367a00cc0a90012006403190ca803302a40048015019e073400280e90076038c017809702ea0594031847f03260f2c03e805909e2056436c81cf05c6107445d80fb048a0c4c99182b3003205a407b815b06e6009c0418d271826331c1f68b00804f28845b38aa1173a2e045c18db280330adc0b3401581520594004803b08fe018c04b807d000a002c8e381fd00960714004803b015211fc0318097000a002c1e880590291002e0548063007605640e788bb237100260798011001203c431a8027028206440d98015012a059404b802f001632fc6648a4f159e14941c388210f0e45a4090816e801700540088009012e03c40c8802703661dec0b280410032211405b8137005e18d40a0947b006e00ac36e8af102e607440658a7b1a6e34d40058c88806f347c5788cb9174630142858d368033004400480f10322009c0d98015012e00bc05c801907ca02dc41580cb180a347c5788d931971009e00a8011001203c404b802f004e02e400c83e5016e03cc68f8af119722e8c1f68c04804f0054a3d806e802b004400480f1015211fc00a816d006d0056002812b017a111400c4009802200bc04b80df002a019c004801923820f6c0ba80a9030e00141e691cf014a11fc21b808f0496012424988bb010600e40cd86d904063e140588073162500762d08046802b037c00880b9012e021400a809102ca00bc0c8801d004e0134079807f028e06cc36e803e809b0074017809702ca037c00880b9010a00540488027079a083402680f900ca0aac3fd80f3010601fc69985bf06210196008802f02ca037c05c8579012e021400a83cd041a024400e80270ff6035402680f90922395c241846d02fe0d04075860305ba09ac17181c7027e0e44289817b01e601940a58af103a23222032d04f20ea416c7ad8e411c7a068c83e404d890603f4198833904d5009e0c880650276497409c80bb0906124c051825127be1b6c07980831a762e9453e8af319760d5c380401d8322037c00880b9012e021400a80910b420074032813b24ba04e405d8391090609ac2498217008d007604b8027003a19d406f80110172025c0428015012215e406080f301060ecc0d5807f0daa34ec6e78af2804f009c0088097010a00541e680b90af2059408a83b3039a063c026807f8592030c17d404da4fa1b5443a403f905605aa015c03f0056036c89c403f9f22030c7cb402781be004405c8097010a00540488579024e0304013803f0056030c175927d014e03640ed8135009a2dd200ac0b90af20f4403f801521de039401580c31e9205147aa4085802202e42bc80df012e02a40c881a1039211fc2d0806502fe0024278808f0092021c00a83cd217e0212043c0a9032211fc278808f00ca22ec043824b025102462cf81750af200445b680910366112420e8628814b0b2c0d740918022167c2ee88670052063c0c48195039a0b52037c157028d004e09b83a48023039c0bb806f01da062c0c680910b060f44009801123de00245ad848c812305940c1818b031a471c06b806f030a03b423181cb0122029403c919d0385029612280cb01e6347c53d81311a690246077818b031a01bc9c1809103260f9c0954091831a00140c080e702ee01bc0c580a50916467476f8399012213c419f8268812301bc0c6818b014a3b7c8ce839901ce04f4048826881af01bc6fe818b00de00342bf926680df01bc0c5818d238e060c07780e701ae09b40ff81d5163d01be0c681430b4616840c1817701de039c0de806f0b7e051e04180f3034234ca037c26d028e03cc037805b168d01be079826d00de057c79e839d1ef5057e02d882a828f03cc0d08c048287) (q (ReplayFast.packedGroup 6 0x2a41679476800f0594000802f14a6000c0848349000e0012001c00102ca00bc5298005013a2a2c1a78003000f3bcc53d4003803a00040b2802f14a602745458005030a054403c8003151a11ec29281990b02006a001c00102ca00bc529809d1516001405480790d422a32000c00502a2007401780030002047c28f8007030a32d466584fd082e1bbc1c38f03290a1e543cd81090f121f2c4408d9908f62e040068cc9237a4acc66380ff03222c6a003c01d000a000408f8003005e00440c28cb5032206cc0ca8cc719924e742cd8109170200f45ef8861015e1e5423d8088800300bc000800b0022000c65c8195199201e46638cb5000a064423f808901264e743ca8b810212218401e8bde8003002c0c78003000a007401780010022329c654852300f206546578cc9273a309c00381b70f2a21849028bd918d601c447f400b801605ec0018005003a00bc0c28cb51972332c27e84170bc21e1c6cc8b81001a06b4664400b800600bc008814d1971001e00881be8007001c00e8185000a0de40178165012e1ad4084801703e203fc00a87e722d2519400181b51a6e06a40074003803a00141bc81850d6a042400380171b3200543f487e722d2519400c84f5012a07c407f800d037206c40178003033e0c5c6a68c9916ae00f42a58c148007001c00e800506f2061435a8109002e366400a87e90fce45a4a32801909ea02540f880ff001a06e40dd9473013e21b427e834d0022002c011801f1a6e34cc5a38d35000630140c78395243e41e413c9254803f00340178011003e1d1c0a6401f851e0d940178395081e3e8c10888bb02f9006600e818502ca2e8c5d9811b00aa2ec2005c0050002004403d82ff01e20304019800a802f043c0024007800e00140548654802b518c0024007800a0de41a692030e2600148b4887905ce005a002c165012e282c002800d003e025c00e80071f9e1fa43c481851b322a82003c011000a065404b8b04800b025c00c801f003a06145818b050b3615d45508109000a005454c871d00a217a42148095000e1dfc557400786ca025c008869504f21fa405a81b70086358c003905e800b025c582801f032200bc0088747160200140688af08033007c1a68097032200740178011031e06cc0c28b031602166c9ce8aa1021200f404c8aaf074a0cdc31d82810fd2191404a85e9085236240cf903d0376006454c82792215007e04b802f15a100761e18000802b0c3400a401b82ca29c200cc011036604ca00bd16910f21e84a0c8f03182d005604d800080174dc41bc8efa801300440c78189037d001e0468c89023a2bc2002c0a9030d000e27e834d28c63bcc32187e91a6a21b489840018016002400180f302ca00440c880971156471c919802f01d200041228a2116fe2a7c01581b302822ea40168ba68007001400386750006063c0b2802f012e002c079808300522bcc53e80e11a75001600380090022038c00580e900063ea42bf84df000a07cc066817b002a48cc0968097084a034c3678017003205547e54019802a002400592330022040c040803104524e443b987790f4a006406190e101ea41cc12980c6803300440f09285228d005e00880c9016644e2003c0f30012004407480031f52001c00a817b0dbe19a43308645001615fc26f800503e617a40c78165005e025c03a8017060e00646648c2926ea293a00cc66b00320e943f4886d0df6315c6468d3d14fe2bd408281c0802f2d345938b4b14220dec19b40078016005a002c015000605ec003801b012e137c0c78011001203a47d4800502f21db40ce8015000605ec00386e7012e0072003c01b012e000c26f818f02f6004400480e91f5200142bf800b002a007c00392e30b4a0072003c015000605ec008800901d23ea42bf809709be063c002801b003e038c00592ef214a099c00e80070b1d007e37481250cd217f4029401b802a0044004800b2466038c096801b002200240059233002a053c00f80f31a3d006e00580090006063c0bd801101d23ea400a80210dce005a002c009007605940059233002a01b4008804500fa074c00d800500421b9c0b08111010605145798d3b1ffa322a010c1630d6d001600282f6803700240059233002a00ec008814f00ba0762002c5dd0b4a041c31986110035000e0018097000a007200fc45308b2447200ec00901c603cc13680110012002c9198015029e04b400f8453003a1874555401f8106348200ec0c5004100661a7834d14fd00160048011001648cc00a8003029e038c0ba81b304da0762001c1cd0022002400592330076038c0748165005e025c0ba8613003a01f402c80050646000c9ab8025004e00640d9862f0c5216940979411232204ec07981370ff6367c00f402b81e6020c5d240058012007402c803b00fa001407480e3002210dc171848300d602ac08091a5032a18ba014c0f3010632ea013c00b005e03cc65c401f80022e6c5bf87bd175100760048613039a038c04b81750016004400c81b30c5e007482a8391009d0076004806101c61a34079800b15e2002c00e811d191100760058fdf1a6d00660058869001248cc0a34017810603cc6994015801200542cf8da5002205d408681b32376467c0ae4015801200540ab800b0142051a00ac0091b4a025c0058015214a05d405080110366005c00c826d01e6) (ReplayFast.packedGroup 2 0x4002801d005e05940088a53030a000c5448215000e065454584fb0332065c3f387e9021245a408d803d04be28da003c003000205940178215151a02a4529800506f200440a6847f0e8e366c00687e70025000e002800102ca00bc5298379000604240048a8d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35936 : (runProg 6 (evenMask 217) (s35936,get4 s35936 0) p35936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R (R Z7127 u28 28) u64 64),(R u1 Z3 1)⟩,⟨(R Z1039 u83 83),Z4731,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1837,(R Z5565 u103 103),Z1837,Z1837⟩,⟨Z2778,(R Z6188 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R (R Z7490 u28 28) u83 83),(R u1 Z195 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5183 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5682 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3011,(R Z6426 u83 83),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z460 12),Z4322,(R Z7654 u88 88),(R u12 Z460 12)⟩,⟨Z1443,(R (R Z5307 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5793 u103 103),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3183,Z6616,Z3183,Z3183⟩⟩,⟨⟨Z776,(R (R Z4539 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1566 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3405,(R Z6830 u28 28),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7204 u28 28),(R u65 Z29 65)⟩,⟨Z1098,(R (R Z5098 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u109 Z1917 109),(R (R Z5594 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2809 u56 56),(R Z6244 u83 83),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4151,(R (R Z7511 u64 64) u88 88),(R Z269 u8 8)⟩,⟨(R Z1328 u28 28),(R (R Z5218 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨Z3034,(R Z6460 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z522 12),Z4374,(R Z7703 u28 28),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2396 45),(R Z5825 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3245,Z6684,Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5487 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3813,(R Z7307 u83 83),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1142 u88 88),(R (R Z5123 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z6291 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4202,Z7542,Z300⟩,⟨Z1354,(R Z5250 u103 103),Z1354,Z1354⟩,⟨(R u44 Z2259 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3054,(R Z6498 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z564,Z4435,(R Z7790 u64 64),Z564⟩,⟨(R u93 Z1497 93),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,Z6748,Z3306,Z3306⟩⟩,⟨⟨Z931,(R Z4627 u103 103),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,Z6088,Z2664,Z2664⟩,⟨Z3542,(R (R Z6981 u64 64) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R Z7337 u88 88),(R u65 Z116 65)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨Z2003,(R (R Z5647 u56 56) u120 120),Z2003,Z2003⟩,⟨(R u106 Z2984 106),Z6386,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u72 Z383 72),Z4254,(R Z7599 u83 83),(R u72 Z383 72)⟩,⟨(R Z1384 u28 28),Z5282,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2319 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3100,Z6572,Z3100,Z3100⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4498 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5423 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z5960,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z6797,Z3335,Z3335⟩⟩,⟨⟨Z993,(R (R Z4694 u56 56) u120 120),Z993,Z993⟩,⟨Z1800,Z5541,Z1800,Z1800⟩,⟨(R u113 Z2719 113),Z6136,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3595,(R Z7083 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7148,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z5068,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1848 98),Z5575,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2782 u120 120),Z6200,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3963,(R Z7496 u83 83),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),(R (R Z5187 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z5694 u56 56) u120 120),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3018,(R Z6434 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z492 106),(R Z4338 u103 103),(R Z7663 u88 88),(R u106 Z492 106)⟩,⟨Z1450,Z5313,Z1450,Z1450⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5807 u56 56) u120 120),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3205,Z6654,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4547,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1580 93),(R Z5465 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z6014,Z2575,Z2575⟩,⟨Z3452,(R Z6835 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7216 u28 28) u83 83),(R u1 Z36 1)⟩,⟨Z1107,Z5102,Z1107,Z1107⟩,⟨Z1940,Z5602,Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6252 u28 28),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4167,(R Z7517 u28 28),(R u72 Z277 72)⟩,⟨Z1335,(R Z5227 u103 103),Z1335,Z1335⟩,⟨Z2235,Z5719,Z2235,Z2235⟩,⟨Z3041,(R Z6472 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z550,Z4399,(R Z7721 u28 28),Z550⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3259,Z6696,Z3259,Z3259⟩⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5498,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z6054 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,(R Z6946 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z7312,Z88⟩,⟨Z1146,Z5133,Z1146,Z1146⟩,⟨Z1974,(R Z5627 u103 103),Z1974,Z1974⟩,⟨Z2959,(R Z6354 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R Z322 u8 8),Z4215,(R Z7556 u64 64),(R Z322 u8 8)⟩,⟨Z1358,Z5255,Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R (R Z5748 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6512 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4454 u56 56) u120 120),Z7810,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1501 29),Z5405,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3313,Z6755,Z3313,Z3313⟩⟩,⟨⟨Z941,(R Z4642 u103 103),Z941,Z941⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5522,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2675 u120 120),(R Z6100 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3550,Z7004,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7344 u28 28),(R u65 Z129 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5162,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2035,Z5652,Z2035,Z2035⟩,⟨(R u106 Z2988 106),Z6396,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4274,(R Z7625 u83 83),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1392,(R Z5289 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3104 u108 108),Z6584,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5429,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z5974,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R Z6806 u83 83) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z1001,Z4706,Z1001,Z1001⟩,⟨(R (R Z1814 u97 97) u103 103),Z5548,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2734,Z6148,Z2734,Z2734⟩,⟨Z3615,Z7089,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7169 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5082,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1860 98),Z5580,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2786 u120 120),Z6214,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4134,(R (R Z7500 u64 64) u83 83),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),Z5192,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5699,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3023,(R Z6442 u83 83),Z3023,Z3023⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4353 u56 56) u120 120),(R Z7680 u88 88),(R u106 Z504 106)⟩,⟨(R Z1460 u76 76),Z5322,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2365 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,Z6666,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z819 80),Z4565,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1590 93),Z5472,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z6022,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R Z6855 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R (R Z7237 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1114,(R Z5107 u103 103),Z1114,Z1114⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨(R (R Z2838 u103 103) u120 120),Z6270,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4178,Z7533,(R u72 Z286 72)⟩,⟨Z1345,Z5232,Z1345,Z1345⟩,⟨(R Z2239 u108 108),Z5723,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3045,(R Z6480 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z556,Z4410,(R Z7730 u28 28),Z556⟩,⟨(R u93 Z1489 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨Z3291,(R Z6712 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z920,(R (R Z4607 u56 56) u120 120),Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z5504 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2649 u56 56),Z6066,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3506,Z6951,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R (R Z7320 u83 83) u88 88),(R u1 Z92 1)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨Z1986,Z5638,Z1986,Z1986⟩,⟨(R Z2971 u42 42),Z6366,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u72 Z329 72),Z4234,(R (R Z7570 u83 83) u88 88),(R u72 Z329 72)⟩,⟨Z1375,(R (R Z5264 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2305 45),Z5752,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3083,(R Z6522 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4463,Z7846,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5410,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z5906 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z6767 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z957,(R (R Z4679 u56 56) u120 120),Z957,Z957⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5527,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2679 u120 120),Z6116,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3566,Z7039,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3876,(R (R Z7352 u28 28) u64 64),(R Z164 u8 8)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R (R Z5168 u56 56) u103 103) u120 120),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5659 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u106 Z2992 106),(R (R Z6402 u83 83) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4294,(R (R Z7634 u28 28) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1407 u83 83),(R (R Z5299 u56 56) u120 120),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2328 109),(R (R Z5783 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6594,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4518,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1552,Z5434,Z1552,Z1552⟩,⟨(R u49 Z2529 49),(R Z5982 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3366,(R Z6815 u83 83),Z3366,Z3366⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z4715 u56 56) u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u44 Z1823 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2752,Z6156,Z2752,Z2752⟩,⟨Z3619,Z7093,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7180,(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z5092,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1886 45),Z5584,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2803,(R Z6232 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z256,Z4143,(R Z7506 u88 88),Z256⟩,⟨Z1304,(R (R Z5204 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2197 44),(R (R Z5703 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3030,(R (R Z6448 u64 64) u83 83),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z513 12),Z4366,(R (R Z7686 u64 64) u88 88),(R u12 Z513 12)⟩,⟨(R Z1465 u76 76),(R Z5332 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2386 45),Z5815,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z6680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4575 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5480,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),Z6030,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3464,(R Z6873 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R Z7244 u28 28),(R u65 Z64 65)⟩,⟨Z1128,Z5113,Z1128,Z1128⟩,⟨(R u98 Z1957 98),(R (R Z5613 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2901 49),Z6280,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z290,Z4187,Z7537,Z290⟩,⟨Z1349,(R Z5239 u103 103),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5739 u56 56) u120 120),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3049,(R Z6488 u88 88),Z3049,Z3049⟩⟩,⟨⟨(R Z560 u76 76),Z4422,(R Z7775 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5382 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),Z5860,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,Z6722,Z3297,Z3297⟩⟩,⟨⟨Z926,Z4615,Z926,Z926⟩,⟨(R u80 Z1651 80),Z5509,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2653 u56 56),Z6080,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3528,(R (R Z6971 u28 28) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,(R Z7330 u83 83),(R u1 Z102 1)⟩,⟨Z1160,(R Z5149 u103 103),Z1160,Z1160⟩,⟨Z1996,Z5642,Z1996,Z1996⟩,⟨(R u106 Z2978 106),Z6378,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z343,Z4243,(R (R (R Z7577 u64 64) u83 83) u88 88),Z343⟩,⟨Z1380,Z5275,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3091,(R Z6528 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4479,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5414 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z5946,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,Z6775,Z3321,Z3321⟩⟩,⟨⟨Z962,Z4687,Z962,Z962⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u49 Z2693 49),(R Z6124 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3589,(R Z7056 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3880,Z7390,(R u72 Z180 72)⟩,⟨Z1206,Z5178,Z1206,Z1206⟩,⟨(R u72 Z2074 72),Z5675,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3004,(R Z6414 u83 83),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z440 65),Z4310,(R (R Z7640 u28 28) u88 88),(R u65 Z440 65)⟩,⟨(R Z1411 u83 83),(R (R Z5303 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2333 45),Z5787,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),Z4530,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),Z5451,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5994,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3378,(R Z6823 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1035,Z4723,Z1035,Z1035⟩,⟨(R u44 Z1827 44),(R Z5560 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2768,Z6180,Z2768,Z2768⟩,⟨Z3645,(R (R Z7107 u28 28) u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z7137,(R u1 Z4 1)⟩,⟨(R (R Z1040 u83 83) u88 88),Z5057,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u44 Z1838 44),Z5572,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2779,(R Z6190 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7492 u83 83),(R u1 Z200 1)⟩,⟨Z1254,Z5184,Z1254,Z1254⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3012,(R Z6428 u83 83),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z470 12),Z4326,(R Z7655 u88 88),(R u12 Z470 12)⟩,⟨Z1444,(R (R Z5308 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2357 109),(R Z5794 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3195,Z6620,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4542,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1567 29),Z5462,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6008,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3433,(R Z6831 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7206,(R u65 Z31 65)⟩,⟨Z1101,Z5099,Z1101,Z1101⟩,⟨(R (R Z1920 u97 97) u103 103),Z5595,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2810 u56 56),(R Z6246 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4154,(R Z7513 u28 28),(R Z270 u8 8)⟩,⟨(R Z1329 u28 28),Z5222,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2215,(R (R Z5713 u56 56) u120 120),Z2215,Z2215⟩,⟨Z3035,(R Z6462 u88 88),Z3035,Z3035⟩⟩,⟨⟨Z524,Z4378,(R (R Z7704 u28 28) u64 64),Z524⟩,⟨(R u29 Z1477 29),Z5357,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),(R Z5827 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3246,(R Z6688 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4587,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5495 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2604 113),Z6048,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z6918,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R Z7308 u88 88),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z5124,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1967 98),(R (R Z5621 u56 56) u120 120),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2942,(R Z6292 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z314,Z4206,Z7543,Z314⟩,⟨Z1355,Z5252,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5744,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6500 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u12 Z567 12),Z4446,(R Z7793 u64 64),(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),(R Z5395 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3309,(R Z6751 u83 83),Z3309,Z3309⟩⟩,⟨⟨Z932,(R Z4630 u103 103),Z932,Z932⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5518,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2669,Z6090,Z2669,Z2669⟩,⟨Z3545,(R Z6987 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z7339 u88 88),(R u65 Z118 65)⟩,⟨Z1169,Z5156,Z1169,Z1169⟩,⟨Z2030,(R (R Z5648 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2985,Z6388,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4258,(R Z7606 u83 83),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1385 u28 28),Z5284,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),Z5776,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3101 u108 108),Z6578,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4499 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5425,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z5962,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩,⟨⟨Z995,(R (R Z4695 u56 56) u120 120),Z995,Z995⟩,⟨Z1801,(R Z5543 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2720 113),Z6138,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3596,(R Z7084 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7150,(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z5576,Z1854,Z1854⟩,⟨(R Z2783 u120 120),Z6202,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4122,(R Z7497 u83 83),(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5695,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3019,(R Z6436 u83 83),Z3019,Z3019⟩⟩,⟨⟨(R u106 Z495 106),Z4346,(R Z7664 u88 88),(R u106 Z495 106)⟩,⟨Z1452,Z5317,Z1452,Z1452⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5808,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3206,Z6656,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4550,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1581 93),Z5467,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z6016,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R (R Z6838 u28 28) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7227 u28 28) u88 88),(R u1 Z37 1)⟩,⟨Z1108,Z5103,Z1108,Z1108⟩,⟨(R Z1945 u34 34),(R (R Z5604 u56 56) u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2835 u120 120),Z6258,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z283,Z4170,(R Z7520 u28 28),Z283⟩,⟨Z1336,Z5229,Z1336,Z1336⟩,⟨(R Z2236 u108 108),Z5720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,(R Z6474 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z551,Z4402,(R (R Z7722 u28 28) u64 64),Z551⟩,⟨(R u93 Z1486 93),(R Z5374 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,(R Z6700 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z900,Z4602,Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5499 u56 56) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2626 u83 83),(R Z6056 u88 88),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3501,(R Z6947 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7314,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R (R Z5134 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1980,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1980,Z1980⟩,⟨Z2964,(R Z6356 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R Z323 u8 8),(R Z4222 u103 103),Z7559,(R Z323 u8 8)⟩,⟨Z1359,Z5257,Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3079,(R Z6514 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4455 u56 56) u120 120),(R Z7814 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),Z5406,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3314 u120 120),Z6756,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z944,(R Z4643 u103 103),Z944,Z944⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5523,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2676 u120 120),Z6106,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3560,Z7010,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3873,(R Z7345 u28 28),(R Z139 u83 83)⟩,⟨(R (R Z1196 u83 83) u88 88),Z5163,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2041,Z5654,Z2041,Z2041⟩,⟨(R u106 Z2989 106),(R Z6397 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z392 72),Z4275,(R (R Z7626 u64 64) u83 83),(R u72 Z392 72)⟩,⟨Z1393,(R Z5290 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2324 109),Z5780,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z6586,Z3105,Z3105⟩⟩,⟨⟨(R Z745 u16 16),Z4510,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5430,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z5976,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z6807 u28 28) u83 83),Z3353,Z3353⟩⟩,⟨⟨Z1002,(R (R Z4710 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1815 u97 97),Z5550,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2742,Z6150,Z2742,Z2742⟩,⟨Z3616,Z7090,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7175 u83 83),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5083,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R (R Z5581 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,Z6216,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4138,(R (R Z7501 u28 28) u88 88),Z244⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5700,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3026,(R Z6444 u83 83),Z3026,Z3026⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4354 u56 56) u120 120),(R (R Z7681 u64 64) u88 88),(R u106 Z505 106)⟩,⟨(R Z1462 u76 76),(R (R Z5323 u56 56) u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2382,(R (R Z5812 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4566,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1591 93),(R Z5473 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z6024,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3460,Z6857,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R Z7239 u28 28),(R u1 Z43 1)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨(R Z1949 u34 34),(R Z5609 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2839 u103 103),Z6272,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),Z4179,Z7534,(R u72 Z287 72)⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨(R Z2240 u108 108),(R Z5726 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3046,(R Z6482 u88 88),Z3046,Z3046⟩⟩,⟨⟨Z557,Z4414,(R (R Z7731 u28 28) u64 64),Z557⟩,⟨(R u93 Z1490 93),Z5379,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2440 44),(R (R Z5857 u56 56) u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3293,Z6714,Z3293,Z3293⟩⟩,⟨⟨Z921,Z4610,Z921,Z921⟩,⟨(R u80 Z1644 80),(R (R Z5505 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2650 u56 56),Z6070,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3512,Z6956,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R (R Z7321 u28 28) u83 83),(R u1 Z99 1)⟩,⟨Z1154,(R (R Z5144 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1987,(R (R Z5639 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2973,Z6368,Z2973,Z2973⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4238 u56 56) u120 120),(R (R Z7572 u83 83) u88 88),(R u72 Z331 72)⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨(R u45 Z2312 45),Z5756,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3085,(R Z6524 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,(R Z7848 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5411,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z5935,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z6768 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z958,Z4682,Z958,Z958⟩,⟨Z1765,(R (R Z5528 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2680 u120 120),(R Z6118 u83 83),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3572,(R Z7042 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3877,Z7364,(R u72 Z173 72)⟩,⟨(R Z1200 u83 83),(R Z5169 u103 103),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2067,(R Z5664 u103 103),Z2067,Z2067⟩,⟨Z2994,(R (R Z6404 u83 83) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z406,(R (R Z4298 u56 56) u120 120),(R (R Z7637 u28 28) u88 88),Z406⟩,⟨(R Z1408 u83 83),Z5300,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2329,(R (R Z5784 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6598 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,Z4519,Z750,Z750⟩,⟨Z1553,(R (R Z5439 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R Z5984 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R (R Z6818 u28 28) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z1029,(R (R Z4718 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1824,Z5556,Z1824,Z1824⟩,⟨Z2754,(R Z6168 u64 64),Z2754,Z2754⟩,⟨Z3620,(R Z7094 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7184,(R u65 Z25 65)⟩,⟨Z1091,Z5093,Z1091,Z1091⟩,⟨Z1894,Z5585,Z1894,Z1894⟩,⟨Z2804,Z6238,Z2804,Z2804⟩⟩,⟨⟨Z266,Z4146,(R Z7508 u88 88),Z266⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨(R u44 Z2198 44),(R (R Z5704 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3031,(R (R Z6450 u28 28) u88 88),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z517 12),Z4367,(R (R Z7687 u64 64) u88 88),(R u12 Z517 12)⟩,⟨(R u29 Z1468 29),Z5334,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2393 45),Z5816,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3235 u64 64),Z6681,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4578,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5482 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2590 49),Z6034,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3465,Z6876,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3795,(R (R Z7247 u28 28) u64 64),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1131,Z5114,Z1131,Z1131⟩,⟨Z1960,Z5614,Z1960,Z1960⟩,⟨(R u49 Z2902 49),Z6286,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z292,Z4190,(R Z7538 u64 64),Z292⟩,⟨Z1350,Z5242,Z1350,Z1350⟩,⟨(R u44 Z2250 44),Z5740,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3050,(R (R Z6489 u64 64) u88 88),Z3050,Z3050⟩⟩,⟨⟨(R Z561 u76 76),Z4426,Z7783,(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5385,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),Z5861,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3300,(R Z6735 u83 83),Z3300,Z3300⟩⟩,⟨⟨Z927,Z4618,Z927,Z927⟩,⟨(R Z1654 u88 88),Z5512,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2654 u56 56),Z6082,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3531,(R Z6973 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R (R Z7331 u64 64) u83 83),(R u1 Z103 1)⟩,⟨Z1161,Z5151,Z1161,Z1161⟩,⟨Z1998,(R (R Z5643 u56 56) u120 120),Z1998,Z1998⟩,⟨Z2979,Z6380,Z2979,Z2979⟩⟩,⟨⟨(R Z352 u103 103),Z4246,(R (R Z7582 u28 28) u83 83),(R Z352 u103 103)⟩,⟨(R Z1381 u28 28),Z5276,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2316 109),(R Z5765 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,(R (R Z6530 u28 28) u64 64),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨(R u29 Z1510 29),Z5417,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z5950 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z6778 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z989,Z4690,Z989,Z989⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨(R u49 Z2694 49),(R Z6126 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3591,(R Z7057 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3881,(R Z7391 u64 64),(R u72 Z186 72)⟩,⟨Z1212,(R (R Z5179 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2083,(R (R Z5676 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3005,(R Z6416 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4313,(R (R Z7641 u28 28) u88 88),(R u65 Z446 65)⟩,⟨(R Z1412 u83 83),Z5304,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2337 45),Z5788,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3180 u64 64),Z6610,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4531,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1557 29),Z5453,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,(R Z6825 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4726,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1828,(R Z5561 u103 103),Z1828,Z1828⟩,⟨Z2769,(R Z6184 u83 83),Z2769,Z2769⟩,⟨Z3647,(R Z7110 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7139,(R u1 Z6 1)⟩,⟨(R Z1041 u88 88),Z5059,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1845 98),(R (R Z5573 u56 56) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2780,(R Z6191 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z201 1),Z3927,(R Z7493 u83 83),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),Z5185,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z5685 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3015,(R Z6430 u83 83),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z471 12),Z4330,(R Z7661 u88 88),(R u12 Z471 12)⟩,⟨Z1446,(R (R Z5309 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u109 Z2358 109),(R Z5795 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3197,Z6624,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z806 80),Z4543,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,(R Z6833 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3759,Z7207,(R (R u65 Z34 65) u97 97)⟩,⟨Z1105,Z5100,Z1105,Z1105⟩,⟨Z1924,Z5597,Z1924,Z1924⟩,⟨Z2828,(R Z6248 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z275 72),(R Z4159 u103 103),(R Z7514 u28 28),(R u72 Z275 72)⟩,⟨(R Z1330 u28 28),Z5225,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2230,Z5716,Z2230,Z2230⟩,⟨Z3037,(R Z6464 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z528,(R Z4390 u103 103),(R (R Z7711 u28 28) u64 64),Z528⟩,⟨(R u29 Z1483 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3254,Z6692,Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4589 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5496,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6050 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,(R Z6921 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,(R Z7309 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1144 u88 88),Z5126,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1968 98),Z5623,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2946,(R Z6350 u83 83),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4210,Z7544,Z320⟩,⟨Z1356,Z5253,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5745,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u44 Z3060 44),(R Z6502 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4447,Z7804,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1499 93),Z5403,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z5867,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3311 u120 120),(R Z6752 u88 88),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z933,(R (R (R Z4634 u56 56) u103 103) u120 120),Z933,Z933⟩,⟨(R u98 Z1751 98),Z5519,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2670,Z6092,Z2670,Z2670⟩,⟨Z3546,(R (R Z6991 u28 28) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z7341 u88 88),(R u65 Z125 65)⟩,⟨Z1172,(R Z5157 u103 103),Z1172,Z1172⟩,⟨Z2031,(R (R Z5649 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u106 Z2986 106),Z6390,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z386 72),Z4262,(R Z7608 u83 83),(R u72 Z386 72)⟩,⟨Z1389,(R Z5286 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2321 109),Z5777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3102 u108 108),Z6580,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z709 80),Z4502,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5966,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3339,Z6803,Z3339,Z3339⟩⟩,⟨⟨Z996,Z4698,Z996,Z996⟩,⟨(R (R Z1812 u97 97) u103 103),Z5545,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2726 113),Z6140,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3613,Z7086,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7165,(R u1 Z14 1)⟩,⟨Z1065,Z5074,Z1065,Z1065⟩,⟨(R u98 Z1856 98),(R (R Z5577 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2784 u120 120),Z6210,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4126,(R Z7498 u83 83),(R u65 Z232 65)⟩,⟨Z1278,(R (R Z5189 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5696,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3020,(R Z6438 u83 83),Z3020,Z3020⟩⟩,⟨⟨Z502,Z4347,(R Z7675 u88 88),Z502⟩,⟨Z1454,(R Z5319 u103 103),Z1454,Z1454⟩,⟨(R u109 Z2363 109),Z5809,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,Z6658,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4551,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z6018,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,Z6848,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7232 u88 88),(R u1 Z38 1)⟩,⟨Z1109,Z5105,Z1109,Z1109⟩,⟨(R Z1946 u34 34),Z5606,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6262,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4174 u56 56) u120 120),(R (R Z7521 u28 28) u64 64),(R u72 Z284 72)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R (R Z5721 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,(R Z6476 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z554,(R (R Z4406 u56 56) u120 120),(R Z7725 u28 28),Z554⟩,⟨(R u93 Z1487 93),Z5376,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,Z6704,Z3261,Z3261⟩⟩,⟨⟨Z906,(R (R Z4605 u56 56) u120 120),Z906,Z906⟩,⟨(R u80 Z1638 80),Z5500,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2628,(R Z6058 u28 28),Z2628,Z2628⟩,⟨Z3503,(R Z6948 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,Z7318,(R u1 Z90 1)⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨Z1983,(R Z5629 u103 103),Z1983,Z1983⟩,⟨(R Z2967 u42 42),(R Z6358 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4223 u103 103),(R Z7560 u64 64),(R Z325 u8 8)⟩,⟨Z1360,(R Z5260 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z5750,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3080,(R Z6516 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4458,Z7835,Z618⟩,⟨(R u29 Z1503 29),Z5407,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3315 u120 120),Z6760,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z953,(R Z4647 u103 103),Z953,Z953⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5524 u103 103),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2677 u120 120),Z6108,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3563,Z7011,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7347 u28 28),Z141⟩,⟨(R (R Z1197 u83 83) u88 88),Z5164,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5657,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2990,(R Z6398 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4278,(R (R Z7629 u64 64) u83 83),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1396,(R Z5291 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z5781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6588,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4511,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5432,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),(R Z5978 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z6809 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z1005,(R (R Z4711 u56 56) u120 120),Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5551 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2743,Z6152,Z2743,Z2743⟩,⟨Z3617,Z7091,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5087,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z5582 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2801,Z6218,Z2801,Z2801⟩⟩,⟨⟨Z247,Z4139,(R Z7503 u88 88),Z247⟩,⟨(R u93 Z1292 93),Z5198,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨Z3028,(R (R Z6445 u64 64) u83 83),Z3028,Z3028⟩⟩,⟨⟨(R Z506 u76 76),Z4358,(R (R Z7684 u64 64) u88 88),(R Z506 u76 76)⟩,⟨(R Z1463 u76 76),Z5330,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2384 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3232 u64 64),(R Z6672 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4567,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),(R Z6026 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3462,Z6859,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R Z7240 u28 28),(R u65 Z62 65)⟩,⟨Z1120,Z5110,Z1120,Z1120⟩,⟨(R Z1950 u34 34),Z5611,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2893,Z6274,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z288 72),Z4182,Z7535,(R u72 Z288 72)⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨Z2241,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2241,Z2241⟩,⟨Z3047,(R Z6484 u88 88),Z3047,Z3047⟩⟩,⟨⟨Z558,Z4418,Z7770,Z558⟩,⟨(R u93 Z1491 93),Z5380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5858 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,Z6715,Z3294,Z3294⟩⟩,⟨⟨Z922,Z4611,Z922,Z922⟩,⟨Z1645,Z5507,Z1645,Z1645⟩,⟨(R Z2651 u56 56),Z6072,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3522,(R Z6958 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R Z7323 u83 83),(R u1 Z100 1)⟩,⟨Z1155,Z5146,Z1155,Z1155⟩,⟨Z1990,Z5640,Z1990,Z1990⟩,⟨(R u106 Z2975 106),Z6370,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4239 u56 56) u120 120),(R (R Z7575 u83 83) u88 88),(R u72 Z332 72)⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨(R u109 Z2313 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,(R Z6525 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4467,Z7849,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5412 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z5938,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨Z959,Z4683,Z959,Z959⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨Z2681,(R Z6120 u83 83),Z2681,Z2681⟩,⟨Z3574,Z7054,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3878,(R Z7369 u64 64),(R u72 Z174 72)⟩,⟨Z1202,(R Z5170 u103 103),Z1202,Z1202⟩,⟨(R u72 Z2069 72),(R (R Z5668 u56 56) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2999,(R (R Z6406 u28 28) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z429,Z4302,(R (R Z7638 u28 28) u88 88),Z429⟩,⟨Z1409,Z5301,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6600 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4521 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z5986 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R Z6820 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z1030,(R (R Z4719 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1825,Z5557,Z1825,Z1825⟩,⟨(R Z2755 u56 56),Z6170,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3642,(R Z7099 u83 83),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7202 u83 83),(R u65 Z26 65)⟩,⟨Z1095,(R Z5094 u103 103),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,Z6240,Z2805,Z2805⟩⟩,⟨⟨Z267,Z4147,(R Z7509 u88 88),Z267⟩,⟨Z1316,(R Z5214 u103 103),Z1316,Z1316⟩,⟨(R u44 Z2199 44),Z5705,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3032,(R (R Z6452 u28 28) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z518 12),Z4369,(R Z7697 u28 28),(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),Z5335,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z5823 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z6682,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4582,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z6036,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,(R Z6877 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7285,(R u65 Z66 65)⟩,⟨Z1139,Z5118,Z1139,Z1139⟩,⟨(R u98 Z1962 98),Z5615,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2907 49),(R Z6289 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z293,Z4194,Z7540,Z293⟩,⟨Z1351,(R (R Z5243 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5741,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3051,(R (R Z6490 u64 64) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z562 u76 76),Z4430,(R Z7786 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2481 80),Z5862,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3302,Z6744,Z3302,Z3302⟩⟩,⟨⟨Z929,Z4619,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5515,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,Z6084,Z2662,Z2662⟩,⟨Z3536,(R Z6974 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,(R (R Z7332 u28 28) u88 88),(R u1 Z104 1)⟩,⟨Z1164,Z5152,Z1164,Z1164⟩,⟨Z1999,Z5644,Z1999,Z1999⟩,⟨(R u106 Z2982 106),Z6382,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4250,(R (R Z7586 u28 28) u83 83),(R u72 Z380 72)⟩,⟨(R Z1382 u28 28),Z5280,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2317 109),(R Z5766 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3096,(R (R Z6532 u28 28) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z692 u16 16),Z4491,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z5419,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z5954,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z6794 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z990,Z4691,Z990,Z990⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨(R u113 Z2708 113),(R Z6128 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3593,Z7064,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3882,(R Z7396 u64 64),(R Z191 u76 76)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5180,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2107 u42 42),Z5678,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3006,(R Z6418 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z455,Z4314,(R (R (R Z7642 u28 28) u64 64) u88 88),Z455⟩,⟨Z1440,Z5305,Z1440,Z1440⟩,⟨(R u45 Z2338 45),(R Z5791 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),Z6612,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z768,Z4534,Z768,Z768⟩,⟨(R u29 Z1564 29),(R Z5456 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z5998,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3384,(R Z6826 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4727,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u44 Z1835 44),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2770,(R Z6186 u88 88),Z2770,Z2770⟩,⟨Z3649,(R Z7113 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7146,(R u1 Z7 1)⟩,⟨Z1042,(R Z5065 u103 103),Z1042,Z1042⟩,⟨(R u98 Z1847 98),Z5574,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2781 u120 120),(R Z6192 u28 28),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z218,Z3935,(R Z7495 u83 83),Z218⟩,⟨(R u29 Z1261 29),Z5186,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),Z5693,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,(R Z6432 u83 83),Z3016,Z3016⟩⟩,⟨⟨Z491,Z4334,(R Z7662 u88 88),Z491⟩,⟨Z1448,Z5310,Z1448,Z1448⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5803 u56 56) u120 120),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3198,(R Z6628 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z807 80),Z4546,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),Z5464,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6012,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3451,(R Z6834 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R (R Z7215 u83 83) u88 88),Z35⟩,⟨Z1106,Z5101,Z1106,Z1106⟩,⟨Z1934,Z5599,Z1934,Z1934⟩,⟨Z2831,(R Z6250 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z276 72),Z4166,(R Z7516 u28 28),(R u72 Z276 72)⟩,⟨(R Z1333 u28 28),Z5226,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2233,(R Z5717 u103 103),Z2233,Z2233⟩,⟨Z3038,(R Z6470 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z531,Z4398,(R Z7720 u28 28),Z531⟩,⟨(R u93 Z1484 93),Z5367,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,Z6694,Z3258,Z3258⟩⟩,⟨⟨Z883,Z4598,Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),Z5497,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6052 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,Z6927,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3824,Z7311,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1145 u88 88),(R Z5130 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1969 98),Z5624,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2947,(R Z6352 u83 83),Z2947,Z2947⟩⟩,⟨⟨(R Z321 u8 8),Z4214,(R Z7545 u64 64),(R Z321 u8 8)⟩,⟨Z1357,(R (R Z5254 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5747 u56 56) u120 120),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3066 44),(R Z6504 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4450,Z7805,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1500,(R (R Z5404 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z5868,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3312 u120 120),(R Z6753 u28 28),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z934,(R (R (R Z4635 u56 56) u103 103) u120 120),Z934,Z934⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5520,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2674,Z6094,Z2674,Z2674⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R (R Z7342 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1190,(R (R Z5161 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2032,Z5651,Z2032,Z2032⟩,⟨Z2987,Z6394,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4266,(R (R Z7622 u64 64) u83 83),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1390,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1390,Z1390⟩,⟨(R u109 Z2322 109),Z5778,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3103 u108 108),Z6582,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z722,Z4506,Z722,Z722⟩,⟨(R u93 Z1532 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z5968,Z2522,Z2522⟩,⟨Z3351,(R Z6805 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z999,Z4702,Z999,Z999⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5547 u56 56) u120 120),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2731,Z6146,Z2731,Z2731⟩,⟨Z3614,Z7087,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7166 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z5080 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1857 98),Z5578,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2785,Z6212,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4130,(R Z7499 u83 83),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5191,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z5698 u56 56) u120 120),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3021,(R Z6440 u83 83),Z3021,Z3021⟩⟩,⟨⟨(R u106 Z503 106),Z4350,(R (R Z7677 u64 64) u88 88),(R u106 Z503 106)⟩,⟨Z1457,Z5321,Z1457,Z1457⟩,⟨(R u109 Z2364 109),Z5810,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3208,Z6660,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4555,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1583 93),Z5471,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3456,Z6850,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7235 u88 88),(R u1 Z40 1)⟩,⟨Z1111,Z5106,Z1111,Z1111⟩,⟨(R Z1947 u34 34),Z5607,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6264,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4175 u56 56) u120 120),Z7531,(R u72 Z285 72)⟩,⟨Z1344,(R (R Z5231 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z5722,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R Z6478 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z555,(R (R Z4407 u56 56) u120 120),(R (R Z7726 u28 28) u64 64),Z555⟩,⟨(R u93 Z1488 93),Z5377,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z5854,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,(R Z6706 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z907,(R (R Z4606 u56 56) u120 120),Z907,Z907⟩,⟨Z1639,(R (R Z5503 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2648,(R Z6060 u28 28),Z2648,Z2648⟩,⟨Z3505,Z6950,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R Z7319 u64 64),(R u1 Z91 1)⟩,⟨Z1149,Z5142,Z1149,Z1149⟩,⟨Z1984,(R Z5630 u103 103),Z1984,Z1984⟩,⟨(R Z2970 u42 42),(R Z6360 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z328 72),Z4231,(R (R (R Z7567 u28 28) u83 83) u88 88),(R u72 Z328 72)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R u45 Z2304 45),Z5751,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3082,(R Z6520 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,Z7844,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z5872,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u120 120),(R Z6766 u83 83),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z954,(R (R Z4678 u56 56) u120 120),Z954,Z954⟩,⟨(R u98 Z1757 98),Z5526,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2678,Z6114,Z2678,Z2678⟩,⟨Z3564,Z7029,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3875,(R Z7351 u28 28),(R u12 Z161 12)⟩,⟨(R Z1198 u88 88),(R Z5167 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5658,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u106 Z2991 106),(R Z6400 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4290,(R Z7630 u83 83),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1405,Z5298,Z1405,Z1405⟩,⟨(R u109 Z2326 109),Z5782,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6592,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5433,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),(R Z5980 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z6814 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z1008,(R (R Z4714 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨Z2751,Z6154,Z2751,Z2751⟩,⟨Z3618,Z7092,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7177 u28 28),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R (R Z5583 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2802,Z6220,Z2802,Z2802⟩⟩,⟨⟨Z255,Z4142,(R Z7504 u88 88),Z255⟩,⟨(R u93 Z1293 93),Z5199,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2191 44),(R (R Z5702 u56 56) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3029,(R (R Z6446 u64 64) u83 83),Z3029,Z3029⟩⟩,⟨⟨Z512,Z4362,(R Z7685 u88 88),Z512⟩,⟨(R Z1464 u76 76),Z5331,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2385 45),Z5814,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3233 u64 64),Z6676,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z830,(R (R Z4574 u56 56) u120 120),Z830,Z830⟩,⟨(R u93 Z1593 93),Z5479,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R Z6028 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,(R Z6862 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7242 u28 28),(R u65 Z63 65)⟩,⟨Z1127,(R (R Z5111 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u98 Z1956 98),Z5612,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2895 49),Z6278,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4186,Z7536,(R u72 Z289 72)⟩,⟨Z1348,Z5238,Z1348,Z1348⟩,⟨(R u44 Z2247 44),(R Z5731 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3048,(R Z6486 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R Z559 u76 76),Z4419,Z7772,(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),Z5381,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),(R (R Z5859 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3296,(R Z6719 u88 88),Z3296,Z3296⟩⟩,⟨⟨Z924,Z4614,Z924,Z924⟩,⟨(R u80 Z1648 80),Z5508,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2652,Z6078,Z2652,Z2652⟩,⟨Z3524,(R (R Z6959 u83 83) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R Z7328 u83 83),(R u1 Z101 1)⟩,⟨Z1158,Z5147,Z1158,Z1158⟩,⟨Z1993,Z5641,Z1993,Z1993⟩,⟨Z2976,Z6372,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z334 72),Z4242,(R (R Z7576 u83 83) u88 88),(R u72 Z334 72)⟩,⟨Z1378,(R (R Z5273 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u109 Z2314 109),(R Z5762 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3089,(R Z6526 u28 28),Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5413 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z5942,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z6771,Z3320,Z3320⟩⟩,⟨⟨Z960,Z4686,Z960,Z960⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨(R u49 Z2682 49),(R Z6122 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3575,(R Z7055 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3879,Z7373,(R u72 Z179 72)⟩,⟨Z1203,(R Z5171 u103 103),Z1203,Z1203⟩,⟨(R u72 Z2071 72),(R Z5672 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3003,(R (R Z6408 u28 28) u83 83),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R (R Z7639 u28 28) u88 88),(R u65 Z434 65)⟩,⟨(R Z1410 u83 83),Z5302,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2332 45),Z5786,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6606,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4522 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z5988 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,(R Z6821 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z1031,Z4722,Z1031,Z1031⟩,⟨(R u44 Z1826 44),Z5558,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2757 u56 56),Z6178,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3644,(R (R Z7106 u64 64) u83 83),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7203 u88 88),(R u65 Z28 65)⟩,⟨Z1096,Z5097,Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2807,(R Z6242 u83 83),Z2807,Z2807⟩⟩,⟨⟨(R Z268 u8 8),Z4150,(R Z7510 u88 88),(R Z268 u8 8)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2203,Z5706,Z2203,Z2203⟩,⟨Z3033,(R Z6458 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z519 12),Z4370,(R Z7701 u28 28),(R u12 Z519 12)⟩,⟨(R u29 Z1475 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,Z6683,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5485 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6038,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,Z6887,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R Z7286 u64 64),(R u65 Z67 65)⟩,⟨Z1140,(R Z5119 u103 103),Z1140,Z1140⟩,⟨(R u98 Z1963 98),(R Z5617 u103 103),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2921 113),(R Z6290 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z298,Z4198,Z7541,Z298⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5742,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3052,(R (R Z6492 u64 64) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z563 u76 76),Z4434,Z7789,(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5389,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u108 108),(R (R Z5863 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3303,Z6746,Z3303,Z3303⟩⟩,⟨⟨Z930,(R Z4626 u103 103),Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2663,Z6086,Z2663,Z2663⟩,⟨Z3540,(R Z6979 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R Z7335 u88 88),(R u65 Z115 65)⟩,⟨Z1165,(R (R Z5153 u56 56) u120 120),Z1165,Z1165⟩,⟨Z2001,Z5646,Z2001,Z2001⟩,⟨Z2983,Z6384,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4251,(R (R (R Z7587 u28 28) u64 64) u83 83),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1383 u28 28),(R (R Z5281 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2318 109),Z5774,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u108 108),Z6570,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4494,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z5958,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R Z6795 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z992,(R (R Z4693 u56 56) u120 120),Z992,Z992⟩,⟨Z1799,(R (R Z5538 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2713 113),Z6134,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3594,(R Z7082 u83 83),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3883,(R (R Z7489 u83 83) u88 88),Z194⟩,⟨(R (R Z1226 u8 8) u56 56),Z5181,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5679,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3009,(R Z6420 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z459,Z4318,(R Z7652 u88 88),Z459⟩,⟨Z1441,Z5306,Z1441,Z1441⟩,⟨(R u45 Z2339 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),Z6614,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z769,(R (R Z4538 u56 56) u120 120),Z769,Z769⟩,⟨(R u29 Z1565 29),Z5458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6000,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3385,(R (R Z6828 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4730,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u44 Z1836 44),(R Z5564 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2777,(R Z6187 u88 88),Z2777,Z2777⟩,⟨Z3651,(R (R Z7117 u64 64) u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35936 ok35936)
